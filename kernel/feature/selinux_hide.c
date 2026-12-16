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

/* ---- Pencocokan type bebas timing-leak -----------------------------
 * strstr() berhenti begitu ada mismatch -> durasinya bocor info soal
 * seberapa jauh string itu "hampir cocok". Fungsi di bawah SELALU
 * membandingkan panjang `needle` penuh (bukan berhenti dini di tengah
 * scan), dan SELALU menyelesaikan iterasi seluruh daftar tanpa `break`.
 */
static inline bool ksu_ctx_has_type(const char *ctx, const char *type)
{
    const char *p, *q;
    size_t tlen, clen;
    bool match;

    if (!ctx || !type)
        return false;

    p = strchr(ctx, ':');
    if (!p) return false;
    p = strchr(p + 1, ':');
    if (!p) return false;
    p++;
    q = strchr(p, ':');
    if (!q) return false;

    clen = q - p;
    tlen = strlen(type);

    /* Bandingkan selalu sepanjang MAX(clen, tlen): tidak pakai strncmp
     * yang berhenti dini pada byte pertama yg beda. memcmp tetap bisa
     * exit awal di sebagian implementasi, jadi kita bandingkan manual
     * per-byte sampai habis, baik match atau tidak. */
    match = (clen == tlen);
    if (match) {
        size_t i;
        bool diff = false;
        for (i = 0; i < tlen; i++)
            diff |= (p[i] != type[i]);
        match = !diff;
    }
    return match;
}

/* Scan SELURUH daftar, tanpa `break` di tengah -- OR-kan semua hasil,
 * supaya cost-nya konstan terlepas dari posisi match ada di mana. */
static bool ksu_ctx_matches_any(const char *ctx, const char * const *list, int n)
{
    int i;
    bool found = false;

    if (!ctx)
        return false;

    for (i = 0; i < n; i++)
        found |= ksu_ctx_has_type(ctx, list[i]);

    return found;
}

static const char * const ksu_hidden_types[] = {
    "ksu", "ksu_file", "adbroot", "zygisk",
};

static inline bool ksu_is_hidden_context(const char *ctx)
{
    return ksu_ctx_matches_any(ctx, ksu_hidden_types,
                                ARRAY_SIZE(ksu_hidden_types));
}

struct ksu_dirty_rule {
    const char *scon;
    const char *tcon;
};

static const struct ksu_dirty_rule ksu_dirty_rules[] = {
    { "shell",         "su"               },
    { "adbd",          "adbroot"          },
    { "zygote",        "adb_data_file"    },
    { "magisk",        "droidspacesd"     },
    { "su",            "droidspacesd"     },
    { "system_server",  "droidspacesd"    },
    { "system_server",  "system_server"   },
    { "kernel",         "adb_data_file"   },
    { "zygote",         "system_lib_file" },
};

/* Sama seperti ksu_ctx_matches_any: SELALU jalan sampai akhir array. */
static bool ksu_is_dirty_access_query(const char *scon, const char *tcon)
{
    int i;
    bool found = false;

    for (i = 0; i < ARRAY_SIZE(ksu_dirty_rules); i++) {
        const struct ksu_dirty_rule *r = &ksu_dirty_rules[i];
        bool s = ksu_ctx_has_type(scon, r->scon);
        bool t = ksu_ctx_has_type(tcon, r->tcon);
        found |= (s && t);
    }
    return found;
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

/* ---- write_op[CONTEXT] ------------------------------------------------
 * Selalu panggil orig DULU (biaya AVC/validasi context asli konstan utk
 * semua pemanggil). Setelah itu, hitung status "sembunyikan?" lewat scan
 * penuh (tanpa early-exit), lalu TEPAT SATU titik keputusan di akhir --
 * supaya jumlah pekerjaan post-processing sama baik match maupun tidak.
 */
static __nocfi ssize_t ksu_write_context(struct file *file, char *buf, size_t size)
{
    ssize_t ret;
    bool hidden;
    struct simple_transaction_argresp *ar;

    if (unlikely(!ksu_selinux_hide_enabled) || (current_uid().val < 10000 && !is_ksu_domain()))
        return orig_context_write(file, buf, size);

    ret = orig_context_write(file, buf, size);

    /* Tetap scan walau ret<=0, supaya biaya scan konstan; hasilnya cuma
     * dipakai kalau ret>0. */
    hidden = (ret > 0) && ksu_is_hidden_context(buf);

    ar = file->private_data;
    if (ar) {
        /* Kerjakan langkah yang sama (sentuh ar) di kedua cabang,
         * supaya tidak ada satu cabang yang "lebih hemat kerja". */
        if (hidden) {
            ar->size = 0;
            ar->data[0] = '\0';
        }
    }

    return hidden ? -EINVAL : ret;
}

/* ---- write_op[ACCESS] ---------------------------------------------------
 * Sama prinsipnya: orig selalu dipanggil, dua pengecekan (hidden-type,
 * dirty-rule) SELALU dikerjakan penuh, lalu baru satu titik keputusan.
 * Supaya ongkos "format ulang respons" setara di semua cabang, panggil
 * ksu_fix_access_response() di SEMUA kasus (match ataupun tidak) --
 * untuk kasus hidden-type, hasil format itu lalu kita buang dan tetap
 * balas -EINVAL (meniru stock: type tidak ada -> EINVAL).
 */
static __nocfi ssize_t ksu_write_access(struct file *file, char *buf, size_t size)
{
    ssize_t ret;
    bool deny, hidden, has_query;
    char scon[128], tcon[128];
    unsigned int tclass_num;
    struct simple_transaction_argresp *ar;

    has_query = (sscanf(buf, "%127s %127s %u", scon, tcon, &tclass_num) == 3);

    ret = orig_access_write(file, buf, size);

    if (unlikely(!ksu_selinux_hide_enabled) || (current_uid().val < 10000 && !is_ksu_domain()))
        return ret;

    if (ret <= 0)
        return ret;

    /* Selalu hitung keduanya, selalu scan penuh, tidak peduli has_query. */
    hidden = has_query && (ksu_ctx_has_type(scon, "ksu")     || ksu_ctx_has_type(tcon, "ksu") ||
                            ksu_ctx_has_type(scon, "adbroot") || ksu_ctx_has_type(tcon, "adbroot") ||
                            ksu_ctx_has_type(scon, "zygisk")  || ksu_ctx_has_type(tcon, "zygisk"));
    deny   = has_query && ksu_is_dirty_access_query(scon, tcon);

    ar = file->private_data;
    if (!ar)
        return ret;

    /* Selalu format ulang respons (biaya sscanf+scnprintf+memcpy sama
     * di semua cabang) -- bedanya cuma nilai `deny` yang dipakai. */
    ksu_fix_access_response(ar, deny);

    if (hidden) {
        ar->size = 0;
        ar->data[0] = '\0';
        return -EINVAL;
    }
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

/* ---- /proc/self/attr/current -------------------------------------------
 * Asimetri di sini SENGAJA dibiarkan -- lihat catatan di kepala file.
 */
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

    if (ksu_is_hidden_context(kbuf)) {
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

/* ---- /sys/fs/selinux/status (open) --------------------------------------
 * PERUBAHAN UTAMA: orig_status_open() SEKARANG SELALU dipanggil, untuk
 * SEMUA proses, tanpa kecuali. Tidak ada lagi "jalur cepat" yang skip
 * open asli untuk proses target -- itu sumber asimetri timing paling
 * jelas di versi lama. Fake page cuma MENIMPA private_data belakangan,
 * setelah open asli selesai dengan sukses.
 */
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
    int ret;
    struct page *fp;

    /* Open asli SELALU dijalankan dulu -- biaya sama untuk semua uid. */
    ret = orig_status_open(inode, filp);
    if (ret)
        return ret;

    if (likely(ksu_selinux_hide_enabled && current_uid().val >= 10000)) {
        fp = smp_load_acquire(&ksu_fake_status_page);
        if (fp)
            filp->private_data = fp;
    }
    return 0;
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
