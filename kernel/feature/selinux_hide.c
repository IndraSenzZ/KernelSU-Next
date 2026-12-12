#include <linux/fs.h>
#include <linux/mutex.h>
#include <linux/slab.h>
#include <linux/namei.h>
#include <linux/uaccess.h>
#include <linux/cred.h>
#include <linux/version.h>
#include <linux/vmalloc.h>
#include <linux/mm.h>
#include <linux/ptrace.h>
#include <linux/rcupdate.h>
#include <linux/sched.h>
#include <linux/proc_fs.h>
#include <linux/kthread.h>
#include <linux/delay.h>
#include <linux/string.h>

#include "policy/feature.h"
#include "ksu.h"
#include "uapi/feature.h"
#include "selinux/selinux.h"
#include "feature/selinux_hide.h"
#include "compat/kernel_compat.h"

/* Needed to replicate the same avc_has_perm() permission check that
 * sel_write_context()/sel_write_access() do before touching the
 * context string (see security/selinux/selinuxfs.c in this kernel).
 * selinux/selinux.h does not pull these in on its own. If either
 * header is missing in this tree, the SECINITSID_SECURITY /
 * SECCLASS_SECURITY / SECURITY__CHECK_CONTEXT / SECURITY__COMPUTE_AV
 * symbols below will fail to resolve -- check security/selinux/
 * for the exact header names in that case. */
#include "flask.h"
#include "avc_ss.h"

#ifndef __nocfi
#define __nocfi
#endif

#ifdef KSU_COMPAT_USE_SELINUX_STATE
extern struct selinux_state selinux_state;
#define KSU_HAS_SELINUX_STATE 1
#else
#define KSU_HAS_SELINUX_STATE 0
#endif

#ifndef SIMPLE_TRANSACTION_LIMIT
#define SIMPLE_TRANSACTION_LIMIT (PAGE_SIZE - 1)
#endif

#define KSU_SEL_CONTEXT_INO 5
#define KSU_SEL_ACCESS_INO  6

static bool ksu_selinux_hide_enabled __read_mostly = true;
static DEFINE_MUTEX(ksu_hook_mutex);

struct ksu_dirty_rule {
    const char *scon;
    const char *tcon;
};

static const struct ksu_dirty_rule ksu_dirty_rules[] = {
    { "u:r:shell:s0",         "u:r:su:s0"                   },
    { "u:r:adbd:s0",          "u:r:adbroot:s0"              },
    { "u:r:zygote:s0",        "u:object_r:adb_data_file:s0" },
    { "u:r:magisk:s0",        "u:r:droidspacesd:s0"         },
    { "u:r:su:s0",            "u:r:droidspacesd:s0"         },
    { "u:r:system_server:s0", "u:r:droidspacesd:s0"         },
    { "u:r:system_server:s0", "u:r:system_server:s0"        },
    { "u:r:kernel:s0",        "u:object_r:adb_data_file:s0" },
    { "u:r:zygote:s0",        "u:object_r:system_lib_file:s0" },
};

/*
 * Replicates the avc_has_perm() permission gate that
 * sel_write_context()/sel_write_access() run before doing anything
 * else. Must be called with the exact same arguments sel_write_*
 * would use, so a caller that genuinely lacks this permission still
 * gets the same outcome (and roughly the same cost) it always would,
 * whether or not the string happens to be on our blacklist.
 */
static bool ksu_has_security_perm(u32 requested)
{
#if KSU_HAS_SELINUX_STATE
    return avc_has_perm(&selinux_state, current_sid(), SECINITSID_SECURITY,
                         SECCLASS_SECURITY, requested, NULL) == 0;
#else
    return avc_has_perm(current_sid(), SECINITSID_SECURITY,
                         SECCLASS_SECURITY, requested, NULL) == 0;
#endif
}

static bool ksu_is_dirty_access_query(const char *scon, const char *tcon)
{
    int i;
    for (i = 0; i < ARRAY_SIZE(ksu_dirty_rules); i++) {
        const struct ksu_dirty_rule *r = &ksu_dirty_rules[i];
        if (strstr(scon, r->scon) && strstr(tcon, r->tcon)) return true;
    }
    return false;
}

static void ksu_fix_access_response(void *private_data, bool deny)
{
    struct simple_transaction_argresp *ar = private_data;
    unsigned int allowed, ff, auditallow, auditdeny, flags, seqno;
    char buf[64];
    int len;

    if (!ar) return;
    if (sscanf(ar->data, "%x %x %x %x %u %x", &allowed, &ff, &auditallow, &auditdeny, &seqno, &flags) != 6) return;

    if (deny) {
        allowed = 0; auditallow = 0; auditdeny = 0xffffffff; flags = 0;
    }
    seqno = 1;

    len = scnprintf(buf, sizeof(buf), "%x %x %x %x %u %x", allowed, 0xffffffff, auditallow, auditdeny, seqno, flags);
    if (len > 0 && len < (int)SIMPLE_TRANSACTION_LIMIT) {
        memcpy(ar->data, buf, len);
        ar->data[len] = '\0';
        ar->size = len;
    }
}

static int ksu_patch_fops_slot(void **slot, void *new_fn)
{
    unsigned long addr   = (unsigned long)slot;
    unsigned long base   = addr & PAGE_MASK;
    unsigned long offset = addr & ~PAGE_MASK;
    struct page *page    = phys_to_page(__pa(base));
    void *w;

    if (!page) return -EFAULT;
    w = vmap(&page, 1, VM_MAP, PAGE_KERNEL);
    if (!w) return -ENOMEM;

    WRITE_ONCE(*(void **)((unsigned long)w + offset), new_fn);
    smp_mb();
    vunmap(w);
    return 0;
}

static struct file_operations *ksu_resolve_fops(const char *path_str)
{
    struct path path;
    struct file_operations *fops = NULL;

    if (kern_path(path_str, LOOKUP_FOLLOW, &path)) return NULL;
    if (path.dentry && d_inode(path.dentry)) fops = (struct file_operations *)d_inode(path.dentry)->i_fop;
    path_put(&path);
    return fops;
}

typedef ssize_t (*write_op_fn)(struct file *, char *, size_t);
static write_op_fn *g_write_op __read_mostly;
static write_op_fn orig_context_write __read_mostly;
static write_op_fn orig_access_write __read_mostly;

static __nocfi ssize_t ksu_write_context(struct file *file, char *buf, size_t size)
{
    bool should_hide;

    if (unlikely(!ksu_selinux_hide_enabled)) return orig_context_write(file, buf, size);
    if (current_uid().val < 10000 && !is_ksu_domain()) return orig_context_write(file, buf, size);

    should_hide = strstr(buf, "ksu") || strstr(buf, "adbroot") || strstr(buf, "zygisk");

    if (should_hide) {
        struct simple_transaction_argresp *ar;

        /* A caller without SECURITY__CHECK_CONTEXT would always get
         * -EACCES here, blacklisted string or not. Let orig produce
         * that failure itself instead of guessing at it, so the
         * error code and cost match what this caller always sees. */
        if (!ksu_has_security_perm(SECURITY__CHECK_CONTEXT))
            return orig_context_write(file, buf, size);

        /* Permission is granted, so the real call would have fully
         * resolved the context. Pay that same resolve cost against a
         * known-valid dummy context (discarding the result) before
         * faking failure, so "context doesn't exist" and "context
         * exists but is hidden" don't have two different timings. */
        {
            char dummy[] = KERNEL_SU_CONTEXT;
            orig_context_write(file, dummy, sizeof(dummy) - 1);
        }

        ar = file->private_data;
        if (ar) { ar->size = 0; ar->data[0] = '\0'; }
        return -EINVAL;
    }

    return orig_context_write(file, buf, size);
}

static __nocfi ssize_t ksu_write_access(struct file *file, char *buf, size_t size)
{
    ssize_t ret;
    bool deny = false;
    bool block = false;
    char scon[128], tcon[128];
    unsigned int tclass_num;
    bool has_query;
    bool hide_active;
    struct simple_transaction_argresp *ar;

    has_query = (sscanf(buf, "%127s %127s %u", scon, tcon, &tclass_num) == 3);

    hide_active = ksu_selinux_hide_enabled &&
                  !(current_uid().val < 10000 && !is_ksu_domain());

    if (has_query && hide_active) {
        if (strstr(scon, "ksu") || strstr(tcon, "ksu") ||
            strstr(scon, "adbroot") || strstr(tcon, "adbroot") ||
            strstr(scon, "zygisk") || strstr(tcon, "zygisk")) {
            block = true;
        } else if (ksu_is_dirty_access_query(scon, tcon)) {
            deny = true;
        }
    }

    if (block) {
        /* Same reasoning as ksu_write_context(): a caller without
         * SECURITY__COMPUTE_AV always gets -EACCES regardless of the
         * query, so let orig produce that on its own rather than
         * guessing. */
        if (!ksu_has_security_perm(SECURITY__COMPUTE_AV))
            return orig_access_write(file, buf, size);

        /* Permission granted -- pay the real resolve cost (two
         * context lookups + an AV computation) against a known-valid
         * dummy query before faking failure, so a hidden-but-real
         * query doesn't take visibly longer or shorter than a
         * genuinely nonexistent one. */
        {
            char dummy[64];
            int n = scnprintf(dummy, sizeof(dummy), "%s %s %u",
                               KERNEL_SU_CONTEXT, KERNEL_SU_CONTEXT, 1u);
            orig_access_write(file, dummy, n);
        }

        ar = file->private_data;
        if (ar) { ar->size = 0; ar->data[0] = '\0'; }
        return -EINVAL;
    }

    ret = orig_access_write(file, buf, size);
    if (ret <= 0) return ret;
    if (!hide_active) return ret;

    ar = file->private_data;
    if (!ar) return ret;

    if (deny)
        ksu_fix_access_response(ar, deny);

    /* NOTE: ar->size here is not forced to `size` -- it doesn't need
     * to be. The real syscall-facing wrapper (selinux_transaction_write
     * in security/selinux/selinuxfs.c, which this file does NOT hook)
     * overwrites the write() return value to `size` itself whenever
     * this function returns a positive number. Returning ar->size vs
     * size makes no difference to what userspace sees. Verify this
     * matches your own selinuxfs.c before relying on it. */
    return ar->size;
}

static void ksu_hook_transaction_write(void)
{
    extern ssize_t (*const write_op[])(struct file *, char *, size_t);

    mutex_lock(&ksu_hook_mutex);
    if (g_write_op) { mutex_unlock(&ksu_hook_mutex); return; }

    g_write_op = (write_op_fn *)&write_op;
    if (!g_write_op) { mutex_unlock(&ksu_hook_mutex); return; }

    orig_context_write = g_write_op[KSU_SEL_CONTEXT_INO];
    orig_access_write  = g_write_op[KSU_SEL_ACCESS_INO];

    if (ksu_patch_fops_slot((void **)&g_write_op[KSU_SEL_CONTEXT_INO], ksu_write_context)) {
        g_write_op = NULL;
    } else if (ksu_patch_fops_slot((void **)&g_write_op[KSU_SEL_ACCESS_INO], ksu_write_access)) {
        ksu_patch_fops_slot((void **)&g_write_op[KSU_SEL_CONTEXT_INO], orig_context_write);
        g_write_op = NULL;
    }
    mutex_unlock(&ksu_hook_mutex);
}

static ssize_t (*orig_proc_pid_attr_write)(struct file *, const char __user *, size_t, loff_t *) __read_mostly;
static struct file_operations *g_proc_attr_fops;

static __nocfi ssize_t ksu_proc_pid_attr_write(struct file *file, const char __user *ubuf, size_t size, loff_t *pos)
{
    char kbuf[128];
    size_t len;
    const char *attr_name;

    if (unlikely(!ksu_selinux_hide_enabled)) goto passthrough;
    if (current_uid().val < 10000) goto passthrough;

    attr_name = file->f_path.dentry->d_name.name;
    if (!attr_name || strcmp(attr_name, "current")) goto passthrough;

    len = size < sizeof(kbuf) - 1 ? size : sizeof(kbuf) - 1;
    if (copy_from_user(kbuf, ubuf, len)) goto passthrough;
    kbuf[len] = '\0';

    /* Validate BEFORE performing the real transition. Calling
     * orig_proc_pid_attr_write() first and only lying about the
     * result afterward is useless: the domain switch already
     * happened inside the kernel by that point, so a detector
     * reading /proc/self/attr/current right after still sees the
     * forbidden context even though write() reported -EINVAL. */
    if (strstr(kbuf, "ksu") || strstr(kbuf, "adbroot") || strstr(kbuf, "zygisk")) {
        return -EINVAL;
    }

passthrough:
    return orig_proc_pid_attr_write(file, ubuf, size, pos);
}

static void ksu_hook_proc_attr_write(void)
{
    struct file_operations *fops;
    int ret;

    mutex_lock(&ksu_hook_mutex);
    if (orig_proc_pid_attr_write) { mutex_unlock(&ksu_hook_mutex); return; }

    fops = ksu_resolve_fops("/proc/self/attr/current");
    if (!fops || !fops->write) { mutex_unlock(&ksu_hook_mutex); return; }

    g_proc_attr_fops = fops;
    orig_proc_pid_attr_write = fops->write;
    ret = ksu_patch_fops_slot((void **)&fops->write, ksu_proc_pid_attr_write);
    if (ret) { orig_proc_pid_attr_write = NULL; g_proc_attr_fops = NULL; }
    mutex_unlock(&ksu_hook_mutex);
}

static struct page *ksu_fake_status_page __read_mostly = NULL;
static int (*orig_status_open)(struct inode *, struct file *) = NULL;
static struct file_operations *g_status_fops;

static struct page *ksu_get_real_status_page(void)
{
#if KSU_HAS_SELINUX_STATE
    return selinux_kernel_status_page(&selinux_state);
#else
    return selinux_kernel_status_page();
#endif
}

static int ksu_prepare_fake_status_page(void)
{
    struct page *real, *fake;
    struct selinux_kernel_status *rs, *fs;

    mutex_lock(&ksu_hook_mutex);
    if (READ_ONCE(ksu_fake_status_page)) { mutex_unlock(&ksu_hook_mutex); return 0; }

    real = ksu_get_real_status_page();
    if (!real) { mutex_unlock(&ksu_hook_mutex); return -ENOENT; }

    fake = alloc_page(GFP_KERNEL | __GFP_ZERO);
    if (!fake) { mutex_unlock(&ksu_hook_mutex); return -ENOMEM; }

    rs = page_address(real);
    fs = page_address(fake);
    memcpy(fs, rs, sizeof(*fs));

    fs->enforcing = 1;
#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 12, 0)
    fs->sequence = 4; fs->policyload = 1;
#else
    fs->sequence = 0; fs->policyload = 0;
#endif

    smp_store_release(&ksu_fake_status_page, fake);
    mutex_unlock(&ksu_hook_mutex);
    return 0;
}

static __nocfi int ksu_status_open(struct inode *inode, struct file *filp)
{
    if (likely(ksu_selinux_hide_enabled && current_uid().val >= 10000)) {
        struct page *fp = smp_load_acquire(&ksu_fake_status_page);
        if (fp) { filp->private_data = fp; return 0; }
    }
    return orig_status_open(inode, filp);
}

static void ksu_hook_status_open(void)
{
    struct file_operations *fops;
    int ret;

    mutex_lock(&ksu_hook_mutex);
    if (orig_status_open) { mutex_unlock(&ksu_hook_mutex); return; }

    fops = ksu_resolve_fops("/sys/fs/selinux/status");
    if (!fops || !fops->open) { mutex_unlock(&ksu_hook_mutex); return; }

    g_status_fops = fops;
    orig_status_open = fops->open;
    ret = ksu_patch_fops_slot((void **)&fops->open, ksu_status_open);
    if (ret) { orig_status_open = NULL; g_status_fops = NULL; }
    mutex_unlock(&ksu_hook_mutex);
}

static int selinux_hide_get(u64 *v) { *v = ksu_selinux_hide_enabled ? 1 : 0; return 0; }
static int selinux_hide_set(u64 v) { ksu_selinux_hide_enabled = !!v; return 0; }

static const struct ksu_feature_handler selinux_hide_handler = {
    .feature_id = KSU_FEATURE_SELINUX_HIDE,
    .name = "selinux_hide",
    .get_handler = selinux_hide_get,
    .set_handler = selinux_hide_set,
};

static int ksu_selinux_hide_init_thread(void *data)
{
    int tries = 0;
    set_user_nice(current, 19);

try_again:
    if (ksu_prepare_fake_status_page()) {
        if (++tries > 10) goto skip_status;
        msleep(1000);
        goto try_again;
    }
    ksu_hook_status_open();

skip_status:
    ksu_hook_transaction_write();
    ksu_hook_proc_attr_write();
    return 0;
}

void ksu_selinux_hide_handle_second_stage(void)
{
    if (!READ_ONCE(ksu_fake_status_page)) ksu_prepare_fake_status_page();
    ksu_hook_status_open(); 
    ksu_hook_transaction_write(); 
    ksu_hook_proc_attr_write();
}

void ksu_selinux_hide_handle_post_fs_data(void)
{
    if (!READ_ONCE(ksu_fake_status_page)) ksu_prepare_fake_status_page();
    ksu_hook_status_open(); 
    ksu_hook_transaction_write(); 
    ksu_hook_proc_attr_write();
}

void __init ksu_selinux_hide_init(void)
{
    if (ksu_register_feature_handler(&selinux_hide_handler))
        pr_err("selinux_hide: register feature failed\n");
    kthread_run(ksu_selinux_hide_init_thread, NULL, "ksu_selinux_hide");
}

void __exit ksu_selinux_hide_exit(void)
{
    ksu_unregister_feature_handler(KSU_FEATURE_SELINUX_HIDE);
    mutex_lock(&ksu_hook_mutex);
    
    if (g_write_op && orig_context_write) ksu_patch_fops_slot((void **)&g_write_op[KSU_SEL_CONTEXT_INO], orig_context_write);
    if (g_write_op && orig_access_write) ksu_patch_fops_slot((void **)&g_write_op[KSU_SEL_ACCESS_INO], orig_access_write);
    g_write_op = NULL; orig_context_write = NULL; orig_access_write = NULL;

    if (g_status_fops && orig_status_open) ksu_patch_fops_slot((void **)&g_status_fops->open, orig_status_open);
    g_status_fops = NULL; orig_status_open = NULL;

    if (g_proc_attr_fops && orig_proc_pid_attr_write) {
        ksu_patch_fops_slot((void **)&g_proc_attr_fops->write, orig_proc_pid_attr_write);
        g_proc_attr_fops = NULL; orig_proc_pid_attr_write = NULL;
    }

    if (ksu_fake_status_page) { __free_page(ksu_fake_status_page); ksu_fake_status_page = NULL; }
    mutex_unlock(&ksu_hook_mutex);
}