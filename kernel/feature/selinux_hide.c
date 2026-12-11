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
#include <linux/flex_array.h>
#include <linux/string.h>
#include <linux/security.h>

#include <ss/context.h>
#include <ss/mls.h>
#include <ss/conditional.h>
#include <ss/policydb.h>
#include <ss/sidtab.h>
#include <ss/symtab.h>
#include <ss/services.h>
#include <ss/avtab.h>
#include <ss/hashtab.h>

#include "policy/feature.h"
#include "ksu.h"
#include "uapi/feature.h"
#include "selinux/selinux.h"
#include "feature/selinux_hide.h"
#include "compat/kernel_compat.h"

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
#define KSU_SECCLASS_PROCESS 2

/* Eksternal dari sepolicy.c */
extern struct policydb *backup_policydb;
extern struct sidtab *backup_sidtab;

/* =========================================================================
 * FUNGSI BANTUAN DARI BAKASU (DIKOREKSI UNTUK KERNEL 4.19)
 * ========================================================================= */
static int string_to_context_struct(struct policydb *pol, struct sidtab *sidtabp, char *scontext, u32 scontext_len, struct context *ctx, u32 def_sid)
{
    struct role_datum *role;
    struct type_datum *typdatum;
    struct user_datum *usrdatum;
    char *scontextp, *p, oldc;
    int rc = -EINVAL;

    context_init(ctx);
    scontextp = scontext;

    p = scontextp;
    while (*p && *p != ':') p++;
    if (*p == 0) goto out;
    *p++ = 0;
    
    /* FIX 1: Gunakan hashtab_search untuk 4.19 */
    usrdatum = (struct user_datum *)hashtab_search(pol->p_users.table, scontextp);
    if (!usrdatum) goto out;
    ctx->user = usrdatum->value;

    scontextp = p;
    while (*p && *p != ':') p++;
    if (*p == 0) goto out;
    *p++ = 0;
    
    role = (struct role_datum *)hashtab_search(pol->p_roles.table, scontextp);
    if (!role) goto out;
    ctx->role = role->value;

    scontextp = p;
    while (*p && *p != ':') p++;
    oldc = *p;
    *p++ = 0;
    
    typdatum = (struct type_datum *)hashtab_search(pol->p_types.table, scontextp);
    if (!typdatum || typdatum->attribute) goto out;
    ctx->type = typdatum->value;

    /* FIX 2 & 3: Pass 'p' (bukan &p) dan hapus cek p - scontext */
    rc = mls_context_to_sid(pol, oldc, p, ctx, sidtabp, def_sid);
    if (rc) goto out;

    if (!rc && !policydb_context_isvalid(pol, ctx))
        rc = -EINVAL;
out:
    if (rc) context_destroy(ctx);
    return rc;
}

static int ksu_security_context_to_sid(struct policydb *policydb, struct sidtab *sidtab, const char *scontext,
                                       u32 scontext_len, u32 *sid, u32 def_sid, gfp_t gfp_flags, u32 *orig_sid_p, int *orig_rc_p)
{
    char *scontext2;
    struct context context;
    int rc = 0;

    if (!scontext_len) return -EINVAL;
    scontext2 = kmemdup_nul(scontext, scontext_len, gfp_flags);
    if (!scontext2) return -ENOMEM;

    *sid = SECSID_NULL;
    rc = string_to_context_struct(policydb, sidtab, scontext2, scontext_len, &context, def_sid);
    if (rc) goto out;

#ifdef KSU_COMPAT_HAS_CONTEXT_ADD_HASH
    rc = context_add_hash(policydb, &context);
    if (!rc)
#endif
        rc = sidtab_context_to_sid(sidtab, &context, sid);
    context_destroy(&context);
out:
    kfree(scontext2);
    return rc;
}

static void avd_init(struct av_decision *avd)
{
    avd->allowed = 0;
    avd->auditallow = 0;
    avd->auditdeny = 0xffffffff;
    avd->seqno = 1;
    avd->flags = 0;
}

static void ksu_context_struct_compute_av_fallback(struct policydb *policydb, struct context *scontext,
                                                   struct context *tcontext, u16 tclass, struct av_decision *avd,
                                                   struct extended_perms *xperms)
{
    struct constraint_node *constraint;
    struct role_allow *ra;
    struct avtab_key avkey;
    struct avtab_node *node;
    struct class_datum *tclass_datum;
    struct ebitmap *sattr, *tattr;
    struct ebitmap_node *snode, *tnode;
    unsigned int i, j;

    avd->allowed = 0;
    avd->auditallow = 0;
    avd->auditdeny = 0xffffffff;

    if (unlikely(!tclass || tclass > policydb->p_classes.nprim)) return;
    tclass_datum = policydb->class_val_to_struct[tclass - 1];

    avkey.target_class = tclass;
    avkey.specified = AVTAB_AV | AVTAB_XPERMS;
#if LINUX_VERSION_CODE >= KERNEL_VERSION(5, 1, 0) || (defined(KSU_COMPAT_HAS_MODERN_POLICYDB) && !defined(KSU_COMPAT_TYPE_ATTR_MAP_ARRAY_NOT_FOUND))
    sattr = &policydb->type_attr_map_array[scontext->type - 1];
    tattr = &policydb->type_attr_map_array[tcontext->type - 1];
#else
    sattr = flex_array_get(policydb->type_attr_map_array, scontext->type - 1);
    tattr = flex_array_get(policydb->type_attr_map_array, tcontext->type - 1);
#endif

    ebitmap_for_each_positive_bit(sattr, snode, i) {
        ebitmap_for_each_positive_bit(tattr, tnode, j) {
            avkey.source_type = i + 1;
            avkey.target_type = j + 1;
            for (node = avtab_search_node(&policydb->te_avtab, &avkey); node;
                 node = avtab_search_node_next(node, avkey.specified)) {
                if (node->key.specified == AVTAB_ALLOWED)
                    avd->allowed |= node->datum.u.data;
                else if (node->key.specified == AVTAB_AUDITALLOW)
                    avd->auditallow |= node->datum.u.data;
                else if (node->key.specified == AVTAB_AUDITDENY)
                    avd->auditdeny &= node->datum.u.data;
            }
            cond_compute_av(&policydb->te_cond_avtab, &avkey, avd, xperms);
        }
    }

    constraint = tclass_datum->constraints;
    while (constraint) {
        if ((constraint->permissions & (avd->allowed))) {
            // skip constraint eval
        }
        constraint = constraint->next;
    }

    if (tclass == policydb->process_class && (avd->allowed & policydb->process_trans_perms) && scontext->role != tcontext->role) {
        for (ra = policydb->role_allow; ra; ra = ra->next) {
            if (scontext->role == ra->role && tcontext->role == ra->new_role) break;
        }
        if (!ra) avd->allowed &= ~policydb->process_trans_perms;
    }
}

static void ksu_security_compute_av_user(struct policydb *policydb, struct sidtab *sidtab, u32 ssid, u32 tsid,
                                         u16 tclass, struct av_decision *avd)
{
    struct context *scontext = NULL, *tcontext = NULL;

    avd_init(avd);

    scontext = sidtab_search(sidtab, ssid);
    if (!scontext) return;

    if (ebitmap_get_bit(&policydb->permissive_map, scontext->type))
        avd->flags |= AVD_FLAGS_PERMISSIVE;

    tcontext = sidtab_search(sidtab, tsid);
    if (!tcontext) return;

    if (unlikely(!tclass)) {
        if (policydb->allow_unknown) avd->allowed = 0xffffffff;
        return;
    }

    ksu_context_struct_compute_av_fallback(policydb, scontext, tcontext, tclass, avd, NULL);
}
/* ========================================================================= */

static bool ksu_selinux_hide_enabled __read_mostly = true;
static DEFINE_MUTEX(ksu_hook_mutex);

struct ksu_hide_buf {
    size_t len;
    char   data[];
} __aligned(sizeof(size_t));

static struct ksu_hide_buf __rcu *ksu_hide_type_list = NULL;
static struct ksu_hide_buf __rcu *ksu_hide_rule_list = NULL;
static DEFINE_MUTEX(ksu_hide_list_mutex);

static void ksu_rcu_replace(struct ksu_hide_buf __rcu **slot, struct ksu_hide_buf *new_buf)
{
    struct ksu_hide_buf *old = rcu_dereference_protected(*slot, 1);
    rcu_assign_pointer(*slot, new_buf);
    synchronize_rcu();
    kfree(old);
}

void ksu_selinux_hide_add_type(const char *name)
{
    struct ksu_hide_buf *old_buf, *new_buf;
    size_t old_len, need, i, name_len;

    if (!name || !*name) return;
    name_len = strlen(name);
    need = name_len + 3;

    mutex_lock(&ksu_hide_list_mutex);
    old_buf = rcu_dereference_protected(ksu_hide_type_list, 1);
    old_len = old_buf ? old_buf->len : 0;

    if (old_buf) {
        for (i = 0; i < old_len; ) {
            const char *cur = old_buf->data + i;
            if (!strncmp(cur + 1, name, name_len) && cur[name_len + 1] == ':') goto out;
            i += strlen(cur) + 1;
        }
    }

    new_buf = kmalloc(sizeof(*new_buf) + old_len + need, GFP_KERNEL);
    if (!new_buf) goto out;
    new_buf->len = old_len + need;
    if (old_buf && old_len) memcpy(new_buf->data, old_buf->data, old_len);
    sprintf(new_buf->data + old_len, ":%s:", name);

    ksu_rcu_replace(&ksu_hide_type_list, new_buf);
    pr_info_ratelimited("selinux_hide: track type: :%s:\n", name);
out:
    mutex_unlock(&ksu_hide_list_mutex);
}

void ksu_selinux_hide_add_rule(const char *src, const char *tgt)
{
    struct ksu_hide_buf *old_buf, *new_buf;
    size_t old_len, need_src, need_tgt, need, i;
    char *p;

    if (!src || !*src || !tgt || !*tgt) return;
    need_src = strlen(src) + 3;
    need_tgt = strlen(tgt) + 3;
    need     = need_src + need_tgt;

    mutex_lock(&ksu_hide_list_mutex);
    old_buf = rcu_dereference_protected(ksu_hide_rule_list, 1);
    old_len = old_buf ? old_buf->len : 0;

    if (old_buf) {
        for (i = 0; i < old_len; ) {
            const char *csrc = old_buf->data + i;
            size_t ssz = strlen(csrc) + 1;
            const char *ctgt = csrc + ssz;
            size_t tsz = strlen(ctgt) + 1;

            if (!strcmp(csrc + 1, src) && !strcmp(ctgt + 1, tgt)) goto out;
            i += ssz + tsz;
        }
    }

    new_buf = kmalloc(sizeof(*new_buf) + old_len + need, GFP_KERNEL);
    if (!new_buf) goto out;
    new_buf->len = old_len + need;
    if (old_buf && old_len) memcpy(new_buf->data, old_buf->data, old_len);

    p = new_buf->data + old_len;
    sprintf(p, ":%s:", src);
    p += strlen(p) + 1;
    sprintf(p, ":%s:", tgt);

    ksu_rcu_replace(&ksu_hide_rule_list, new_buf);
    pr_info_ratelimited("selinux_hide: track rule: :%s: -> :%s:\n", src, tgt);
out:
    mutex_unlock(&ksu_hide_list_mutex);
}

static bool ksu_should_hide_context(const char *str)
{
    struct ksu_hide_buf *buf;
    size_t off;

    if (!str) return false;
    rcu_read_lock();

    buf = rcu_dereference(ksu_hide_type_list);
    if (buf) {
        size_t len = buf->len;
        off = 0;
        while (off < len) {
            const char *entry = buf->data + off;
            if (strstr(str, entry)) { rcu_read_unlock(); return true; }
            off += strlen(entry) + 1;
        }
    }

    buf = rcu_dereference(ksu_hide_rule_list);
    if (buf) {
        size_t len = buf->len;
        off = 0;
        while (off < len) {
            const char *src = buf->data + off;
            size_t ssz = strlen(src) + 1;
            const char *tgt = src + ssz;
            size_t tsz = strlen(tgt) + 1;
            if (strstr(str, src) && strstr(str, tgt)) { rcu_read_unlock(); return true; }
            off += ssz + tsz;
        }
    }
    rcu_read_unlock();
    return false;
}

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
    ssize_t ret;
    if (unlikely(!ksu_selinux_hide_enabled)) return orig_context_write(file, buf, size);
    if (current_uid().val < 10000 && !is_ksu_domain()) return orig_context_write(file, buf, size);

    ret = orig_context_write(file, buf, size);

    if (ksu_should_hide_context(buf)) {
        pr_info_ratelimited("selinux_hide: blocked context: %.40s\n", buf);
        return -EINVAL;
    }
    return ret;
}

static __nocfi ssize_t ksu_write_access(struct file *file, char *buf, size_t size)
{
    ssize_t ret;
    bool deny = false;
    char scon[128], tcon[128];
    unsigned int tclass_num;
    bool has_query;
    struct simple_transaction_argresp *ar = file->private_data;

    has_query = (sscanf(buf, "%127s %127s %u", scon, tcon, &tclass_num) == 3);
    ret = orig_access_write(file, buf, size);
    if (ret <= 0) return ret;

    if (unlikely(!ksu_selinux_hide_enabled)) return ret;
    if (current_uid().val < 10000 && !is_ksu_domain()) return ret;

    if (has_query) {
        if (ksu_should_hide_context(scon) || ksu_should_hide_context(tcon) ||
            strstr(scon, "ksu") || strstr(tcon, "ksu") || 
            strstr(scon, "adbroot") || strstr(tcon, "adbroot") ||
            strstr(scon, "zygisk") || strstr(tcon, "zygisk")) {
            
            if (backup_policydb && backup_sidtab) {
                u32 ssid, tsid;
                struct av_decision avd;

                if (ksu_security_context_to_sid(backup_policydb, backup_sidtab, scon, strlen(scon), &ssid, SECSID_NULL, GFP_KERNEL, NULL, NULL) == 0 &&
                    ksu_security_context_to_sid(backup_policydb, backup_sidtab, tcon, strlen(tcon), &tsid, SECSID_NULL, GFP_KERNEL, NULL, NULL) == 0) {
                    
                    ksu_security_compute_av_user(backup_policydb, backup_sidtab, ssid, tsid, tclass_num, &avd);
                    avd.allowed = 0; avd.auditallow = 0; avd.auditdeny = 0xffffffff; avd.flags = 0; avd.seqno = 1;

                    int len = scnprintf(ar->data, SIMPLE_TRANSACTION_LIMIT, "%x %x %x %x %u %x",
                              avd.allowed, 0xffffffff, avd.auditallow, avd.auditdeny, avd.seqno, avd.flags);
                    if (len > 0) { ar->size = len; return len; }
                }
            }
            /* Fallback jika backup policy belum siap */
            ksu_fix_access_response(ar, true);
            return ar->size;
        }

        if (ksu_is_dirty_access_query(scon, tcon)) {
            if (!strcmp(scon, "u:r:system_server:s0") && !strcmp(tcon, "u:r:system_server:s0")) {
                if (tclass_num == KSU_SECCLASS_PROCESS) deny = true;
            } else { deny = true; }
        }
    }

    if (deny) ksu_fix_access_response(ar, true);
    else ksu_fix_access_response(ar, false);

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
    ssize_t ret;

    if (unlikely(!ksu_selinux_hide_enabled)) goto passthrough;
    if (current_uid().val < 10000) goto passthrough;

    attr_name = file->f_path.dentry->d_name.name;
    if (!attr_name || strcmp(attr_name, "current")) goto passthrough;

    len = size < sizeof(kbuf) - 1 ? size : sizeof(kbuf) - 1;
    if (copy_from_user(kbuf, ubuf, len)) goto passthrough;
    kbuf[len] = '\0';

    ret = orig_proc_pid_attr_write(file, ubuf, size, pos);

    if (ksu_should_hide_context(kbuf)) {
        pr_info_ratelimited("selinux_hide: attr/current blocked: %.40s\n", kbuf);
        return -EINVAL;
    }
    return ret;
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

    ksu_selinux_hide_add_type(KERNEL_SU_DOMAIN);
    ksu_selinux_hide_add_type(KERNEL_SU_FILE);
    ksu_selinux_hide_add_rule(KERNEL_SU_DOMAIN, KERNEL_SU_FILE);
    ksu_selinux_hide_add_type("magisk");
    ksu_selinux_hide_add_type("magisk_file");
    ksu_selinux_hide_add_type("droidspacesd");
    ksu_selinux_hide_add_type("droidspaces");
    ksu_selinux_hide_add_type("lsposed_file");
    ksu_selinux_hide_add_type("xposed_data");
    ksu_selinux_hide_add_type("msd_app");
    ksu_selinux_hide_add_type("msd_daemon");
    ksu_selinux_hide_add_type("adbroot");
    ksu_selinux_hide_add_type("zygisk");
    ksu_selinux_hide_add_type("zygisk_file");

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
    ksu_hook_status_open(); ksu_hook_transaction_write(); ksu_hook_proc_attr_write();
}

void ksu_selinux_hide_handle_post_fs_data(void)
{
    if (!READ_ONCE(ksu_fake_status_page)) ksu_prepare_fake_status_page();
    ksu_hook_status_open(); ksu_hook_transaction_write(); ksu_hook_proc_attr_write();
}

void __init ksu_selinux_hide_init(void)
{
    if (ksu_register_feature_handler(&selinux_hide_handler))
        pr_err("selinux_hide: register feature failed\n");
    kthread_run(ksu_selinux_hide_init_thread, NULL, "ksu_selinux_hide");
}

void __exit ksu_selinux_hide_exit(void)
{
    struct ksu_hide_buf *old_type;
    struct ksu_hide_buf *old_rule;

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

    mutex_lock(&ksu_hide_list_mutex);
    old_type = rcu_dereference_protected(ksu_hide_type_list, 1);
    old_rule = rcu_dereference_protected(ksu_hide_rule_list, 1);
    rcu_assign_pointer(ksu_hide_type_list, NULL); rcu_assign_pointer(ksu_hide_rule_list, NULL);
    mutex_unlock(&ksu_hide_list_mutex);
    
    if (old_type || old_rule) {
        synchronize_rcu();
        if (old_type) kfree(old_type);
        if (old_rule) kfree(old_rule);
    }
}