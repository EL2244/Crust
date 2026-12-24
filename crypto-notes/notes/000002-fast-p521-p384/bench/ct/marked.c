/* marked.c: does ECDH make a prefetcher load an address that depends on the key?  macOS on AArch64; marked 3 (P-384) or marked 5 (P-521).
 *
 * Prefetchers such as GoFetch's treat a word in a line that is filled as an address if it has the form of one.  The program
 *   1. draws points of a peer until a watching thread finds, on the stack of the call, a word of that form which shows for some keys only;
 *   2. takes one key for which it shows (class 1) and one for which it does not (class 0), and maps the stack and a marked line to fit the word;
 *   3. calls ECDH with either key, with DIT clear (d0) or set (d1), while the lines that hold the word are pushed out of the core's cache,
 *      and then times a load of the marked line.  On the M4 a flush pushes them out (m=2).  On the M2 a flush leaves them in the second level,
 *      so threads on the slow cores take them by atomic accesses (m=3).
 * It tests ../../code/small (a second argument p takes its portable code), with the work area below the stack.  That code keeps the
 * peer's points at a scale drawn from a seed: the search and the runs i=0 foresee the seed, the runs i=2 get a fresh one for each call.
 * It touches and flushes only lines of its own, and recovers no key.
 *
 * Output: ctl, the share of fast loads (median ticks) for lines that were loaded (hit), not loaded (miss), named by a word that is no address (neg),
 * by an address (pos), by one with another top byte (top), in a line never loaded (nol) or only stored (st), loaded and flushed (near), in another
 * 4 GiB region (far); the backends; the search; the words; then for three runs of ECDH (i=0), one of a plain store and load (i=1) and three more of ECDH (i=2):
 * fast loads / calls for class 0 and class 1.
 */
#include <pthread.h>
#include <pthread/qos.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/sysctl.h>
#include <unistd.h>
#include "fastp.h"
typedef uint64_t u64;
#define INL static inline __attribute__((always_inline))
INL void flush(const volatile void *p) { __asm__ volatile("dc civac, %0" ::"r"(p) : "memory"); }
INL void fence(void) { __asm__ volatile("dsb sy\n\tisb" ::: "memory"); }
INL u64 cnt(void) {
    u64 t;
    __asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t)::"memory");
    return t;
}
INL void touch(const volatile void *p) {
    u64 x;
    __asm__ volatile("ldrb %w0, [%1]" : "=r"(x) : "r"(p) : "memory");
}
INL void dit(int on) {
    if (on)
        __asm__ volatile(".inst 0xd503415f\n\tdsb nsh\n\tisb" ::: "memory");
    else
        __asm__ volatile(".inst 0xd503405f\n\tdsb nsh\n\tisb" ::: "memory");
}
INL void spin(u64 n) { __asm__ volatile("1: subs %0, %0, #1\n\tb.hi 1b" : "+r"(n)::"cc", "memory"); }
/* time of one load of p; q on the same page is loaded first so that the translation is warm */
INL u64 reload(const volatile char *p, const volatile char *q) {
    touch(q);
    fence();
    u64 a = cnt();
    touch(p);
    fence();
    return cnt() - a;
}
static u64 rs = 0x9e3779b97f4a7c15;
static inline u64 rnd(void) {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs;
}
static int cmp(const void *a, const void *b) {
    u64 x = *(u64 *)a, y = *(u64 *)b;
    return x < y ? -1 : x > y;
}
static double hz;
/* ns for 20000 dependent steps: tells fast cores from slow */
static double pace(void) {
    u64 a = cnt();
    spin(20000);
    return (cnt() - a) * 1e9 / hz;
}
static void header(void) {
    char s[128];
    size_t n = sizeof s;
    size_t m;
    u64 f;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f));
    hz = f;
    sysctlbyname("machdep.cpu.brand_string", s, &n, 0, 0);
    printf("cpu %s", s);
    const char *k[] = {"hw.ncpu",         "hw.nperflevels", "hw.perflevel0.logicalcpu", "kern.hv_vmm_present", "hw.optional.arm.FEAT_DIT",
                       "hw.cachelinesize"};
    for (int i = 0; i < 6; i++) {
        u64 w = 0;
        m = 8;
        sysctlbyname(k[i], &w, &m, 0, 0);
        printf(" %s=%llu", k[i], w);
    }
    n = sizeof s;
    sysctlbyname("kern.osproductversion", s, &n, 0, 0);
    printf(" os=%s f=%llu\n", s, f);
}
static char *map(void *hint, size_t n) {
    char *p = mmap(hint, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (p == MAP_FAILED) exit(3);
    for (size_t i = 0; i < n; i += 16384) p[i] = 1;
    return p;
}
enum { K = 16, LINES = 12, HT = 1 << 14 };
enum { ALL = 10 << 14, DEEP = (44 << 10) + sizeof(fastp_work) + 120, RUNS = 7 };
typedef struct {
    u64 word;
    char *mark, *work, *top;
    uint8_t point[132], d[2][66];
    int lines;
    char *line[LINES];
    u64 seen;
} item;
static item it[K], sk;
static fastp_curve b[2] __attribute__((aligned(64)));
static struct { fastp_work w; char room[128]; } roomy __attribute__((aligned(64))); /* the crate's is larger */
#define aside_work roomy.w
static u64 seed[4];
static int size;
static char *pool, *arr, *slots, *far;
static double cut;
static struct {
    u64 v, m;
} ht[HT];
static volatile u64 bit_;
static volatile struct {
    int job, ack;
    item *t;
} __attribute__((aligned(128))) H;
/* bits 32 to 55 name a region that can be mapped */
static int shaped(u64 v) {
    u64 h = v << 8 >> 40;
    return h >= 0x200 && h < 0x5f00;
}
/* 1 looks for the word on the stack, 2 flushes the lines where it was seen, 3 collects words of the form */
static void *helper(void *a) {
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    dit(1);
    for (;;) {
        int job = H.job;
        item *t = H.t;
        H.ack = job;
        if (job == 1)
            while (H.job == 1) {
                for (volatile u64 *p = (u64 *)(t->top - DEEP), *e = (u64 *)t->top; p < e; p++)
                    if (*p == t->word) {
                        t->seen++;
                        char *l = (char *)((u64)p & ~127ull);
                        int i = 0;
                        while (i < t->lines && t->line[i] != l) i++;
                        if (i == t->lines && i < LINES) t->line[t->lines++] = l;
                    }
            }
        else if (job == 3)
            while (H.job == 3) {
                for (volatile u64 *p = (u64 *)(t->top - DEEP), *e = (u64 *)t->top; p < e; p++) {
                    u64 v = *p;
                    if (shaped(v)) {
                        unsigned i = v * 0x9e3779b97f4a7c15 >> 50, n = 0;
                        while (ht[i].v && ht[i].v != v && ++n < 64) i = (i + 1) % HT;
                        if (n < 64) ht[i].v = v, ht[i].m |= bit_;
                    }
                }
            }
        else if (job == 2) {
            char *l[LINES];
            int n = t->lines;
            memcpy(l, t->line, sizeof l);
            while (H.job == 2) {
                for (int i = 0; i < n; i++) flush(l[i]);
                __asm__ volatile("dsb sy" ::: "memory");
            }
        }
    }
    return a;
}
static void job(int j, item *t) {
    H.t = t;
    __sync_synchronize();
    H.job = j;
    while (H.ack != j) {
    }
}

/* On M2 dc civac leaves a line in L2. So each trial gets a line that this process wrote once, long before: a page of a
 * file of its own is mapped over the page of t. Returns another line of the page, which has been loaded. */
enum { FILE_PAGES = 16384, USE_PAGES = 14336 };
static int fd;
static unsigned __int128 used[USE_PAGES];

static int warm = 16256;
static char *fresh(char *t) {
    static int next;
    int l = (u64)t >> 7 & 127;
    unsigned __int128 m = (unsigned __int128)15 << l >> 1;
    for (int i = 0; used[next = (next + 1237) % USE_PAGES] & m; i++)
        if (i > USE_PAGES) exit(4);
    used[next] |= m;
    char *pg = (char *)((u64)t & ~16383ull);
    if (mmap(pg, 16384, PROT_READ, MAP_SHARED | MAP_FIXED, fd, (off_t)next << 14) != pg) exit(5);
    touch(pg + warm);
    fence();
    return pg + warm;
}
static void open_file(void) {
    char name[] = "/tmp/u.XXXXXX";
    static char b[1 << 14];
    fd = mkstemp(name);
    unlink(name);
    memset(b, 0x5a, sizeof b);
    for (int i = 0; i < FILE_PAGES; i++)
        if (write(fd, b, sizeof b) != sizeof b) exit(6);
    fsync(fd);
}
enum { MOVERS = 6 };
static volatile struct {
    u64 turn;
    item *t;
} __attribute__((aligned(128))) G;
static volatile struct {
    u64 ack, slow;
} __attribute__((aligned(128))) A[MOVERS];
static u64 quick;
static int movers;
static int slow(void) {
    u64 a = cnt();
    spin(6000);
    return (cnt() - a) * 4 > quick * 5;
}
/* Threads that find themselves on a slow core take the lines of the item. */
static void *mover(void *x) {
    long me = (long)x;
    dit(1);
    for (u64 turn = 0;;) {
        while (G.turn == turn) {
        }
        turn = G.turn;
        item *t = G.t;
        int s = turn & 1 && slow();
        A[me].slow = s;
        __sync_synchronize();
        A[me].ack = turn;
        while (s && G.turn == turn)
            for (int i = 0; i < t->lines; i++) {
                {
                    u64 o;
                    __asm__ volatile(".arch_extension lse\n\tldaddal xzr, %0, [%1]" : "=r"(o) : "r"(t->line[i]) : "memory");
                }
                spin(200);
            }
    }
}
static int move(item *t) { /* on with an item, off without; returns how many act */
    int n = 0;
    G.t = t;
    __sync_synchronize();
    G.turn++;
    for (int i = 0; i < movers; i++) {
        while (A[i].ack != G.turn) {
        }
        n += A[i].slow;
    }
    return n;
}
enum { HIT, MISS, NEG, POS, TOP, NOLOAD, STORE_, NEAR, FAR, M_ };
static __attribute__((noinline)) u64 control(int mode) {
    u64 r = rnd();
    char *t = (mode == FAR ? far : slots) + (r % 256 << 14) + 1024 + (r >> 16) % 104 * 128, *page = fresh(t);
    volatile u64 *a = (u64 *)(arr + (r >> 32) % 64 * 16384 + (r >> 40) % 32 * 512);
    u64 v = (u64)t;
    if (mode <= NEG || mode == NEAR) v ^= 0x0055aa0000000000;
    if (mode == TOP) v |= 0xe5ull << 56;
    if (mode != STORE_) {
        a[3] = v;
        fence();
        spin(4000);
    }
    flush(a);
    flush(t);
    flush(t + 128);
    fence();
    spin(300);
    if (mode == HIT || mode == NEAR) touch(t);
    if (mode == NEAR) {
        fence();
        flush(t);
    } /* what the flush alone does */
    if ((mode >= NEG && mode <= TOP) || mode == FAR) touch(a);
    if (mode == STORE_) a[3] = v;
    fence();
    spin(3000);
    u64 d = reload(t, page);
    a[3] = 0;
    return d;
}
/* many other addresses pass the prefetcher, so that it forgets the marked one */
static void scrub(void) {
    u64 *a = (u64 *)(arr + rnd() % 63 * 16384);
    for (int i = 0; i < 160; i++) a[16 * i] = (u64)(pool + (rnd() % 256 << 14) + rnd() % 120 * 128);
    fence();
    for (int i = 0; i < 160; i++) flush(a + 16 * i);
    fence();
    for (int i = 0; i < 160; i++) {
        touch(a + 16 * (i * 37 % 160));
        spin(60);
    }
    fence();
    for (int i = 0; i < 160; i++) a[16 * i] = 0;
}
static char *at(u64 a, size_t n) {
    char *p = mmap((void *)a, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (p == MAP_FAILED) return 0;
    if ((u64)p != a) {
        munmap(p, n);
        return 0;
    }
    memset(p, 0, n);
    return p;
}
/* Calls f(a[0], .., a[5]) on the stack that ends at top. */
int aside(void *top, void *f, u64 *a);
__asm__(
    ".text\n.p2align 2\n_aside: stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x29, sp\n mov x19, sp\n mov sp, x0\n mov x9, x1\n mov x10, x2\n"
    "ldp x0, x1, [x10]\n ldp x2, x3, [x10, #16]\n ldp x4, x5, [x10, #32]\n blr x9\n mov sp, x19\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n "
    "ret");

static uint8_t key[66], out[132];
static void draw(uint8_t *d) {
    for (int i = 0; i < size; i++) d[i] = rnd() >> 24;
    if (size == 66)
        d[0] &= 1;
    else
        d[0] %= 255;
}
/* impl 0 or 2 the call, 1 the control: a store, a pause and a load of the word or of another */
static __attribute__((noinline)) int op(int impl, int on, item *e, int cls) {
    if (impl != 1) {
        for (int i = 0; i < 4; i++) seed[i] = impl ? rnd() : 0x9e3779b97f4a7c15 * (i + 1);
        return fastp_ecdh(b + on, (fastp_work *)((u64)(e->top - DEEP + 63) & ~63ull), out, key, e->point, (uint8_t *)seed);
    }
    volatile u64 *p = (u64 *)e->line[0];
    dit(on);
    p[1] = e->word ^ (cls ? 0 : 0x0055aa0000000000);
    spin(20000);
    touch(p);
    fence();
    spin(3000);
    p[1] = 0;
    fence();
    dit(0);
    return 0;
}
static int go(int impl, int on, item *e, int cls) {
    static u64 a[6];
    a[0] = impl, a[1] = on, a[2] = (u64)e, a[3] = cls;
    return aside(e->top, op, a);
}
static int seen(item *e, const uint8_t *d, int n) { /* in how many of n calls */
    int c = 0;
    memcpy(key, d, 66);
    job(1, e);
    while (n--) {
        u64 s = e->seen;
        go(0, 1, e, 0);
        spin(3000);
        c += e->seen != s;
    }
    job(0, e);
    return c;
}
static int find(void) {
    item *t = &sk;
    uint8_t d[66];
    int got = 0, pts = 0, cand = 0, all = 0, in = 0, of = 0;
    u64 end = cnt() + 60 * hz;
    if (!t->work) t->work = map(0, ALL), t->top = t->work + ALL - 256;
    memset(it, 0, sizeof it);
    while (got < K && cnt() < end) {
        draw(d);
        pts++;
        if (fastp_public_key(b + 1, &aside_work, t->point, d)) continue;
        memset(ht, 0, sizeof ht);
        for (int j = 0; j < 8; j++) {
            draw(key);
            bit_ = 1 << j;
            job(3, t);
            for (int r = 0; r < 2; r++) go(0, 1, t, 0);
            job(0, t);
        }
        for (int i = 0; i < HT; i++) {
            u64 v = ht[i].v, a = v << 8 >> 8;
            if (__builtin_popcountll(ht[i].m) < 2 || (a & 16383) > 15000 || (a & 16383) < 1024) continue;
            cand++;
            t->word = v;
            t->lines = 0;
            item *e = &it[got];
            int have = 0, n = 0;
            for (; n < 48 && have != 3; n++) {
                draw(d);
                int c = seen(t, d, 4);
                if (c == 4 && !(have & 2)) memcpy(e->d[1], d, 66), have |= 2;
                if (c == 0 && !(have & 1) && !seen(t, d, 60)) memcpy(e->d[0], d, 66), have |= 1;
            }
            if (have != 3) {
                all += have == 2;
                continue;
            }
            char *pg = at(a & ~16383ull, 16384);
            if (!pg) continue;
            if (!(e->work = at((a ^ 0x80000000) & ~0xfffffull, ALL))) {
                munmap(pg, 16384);
                continue;
            }
            e->word = v, e->mark = (char *)(a & ~127ull), e->top = e->work + ALL - 256;
            memcpy(e->point, t->point, 132);
            for (int r = 0; r < 32; r++) draw(d), in += seen(t, d, 3) > 0, of++;
            got++;
            break;
        }
    }
    printf("pts %d cand %d all %d got %d share %d/%d\n", pts, cand, all, got, in, of);
    return got;
}
int main(int argc, char **argv) {
    alarm(200);
    setvbuf(stdout, 0, _IOLBF, 0);
    char br[128];
    size_t bn = 128;
    sysctlbyname("machdep.cpu.brand_string", br, &bn, 0, 0);
    int mode = strstr(br, "M2") ? 3 : 2;
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    header();
    pool = map(0, (512 + 67) << 14), arr = pool + (256 << 14), slots = arr + (66 << 14), far = map((void *)0x7000000000, 256 << 14);
    open_file();
    spin(300000000);
    static u64 lat[M_][1000];
    const char *cn[] = {"hit", "miss", "neg", "pos", "top", "nol", "st", "near", "far"};
    for (int on = 0; on < 2; on++) {
        dit(on);
        for (int i = 0; i < 300; i++)
            for (int k = 0, s = rnd() % M_; k < M_; k++) lat[(k + s) % M_][i] = control((k + s) % M_);
        dit(0);
        for (int m = 0; m < M_; m++) qsort(lat[m], 300, 8, cmp);
        if (!on) cut = (lat[HIT][150] + lat[MISS][150]) / 2.0;
        printf("ctl d=%d cut=%.1f pace=%.0f", on, cut, pace());
        for (int m = 0; m < M_; m++) {
            int f = 0;
            while (f < 300 && lat[m][f] < cut) f++;
            printf(" %s=%.3f(%llu)", cn[m], f / 300., lat[m][150]);
        }
        printf("\n");
    }
    quick = -1;
    for (int i = 0; i < 200; i++) {
        u64 a = cnt();
        spin(6000);
        a = cnt() - a;
        if (a < quick) quick = a;
    }
    pthread_t th;
    pthread_create(&th, 0, helper, 0);
    int ncpu = 0;
    size_t z = 4;
    sysctlbyname("hw.ncpu", &ncpu, &z, 0, 0);
    movers = ncpu - 2 < MOVERS ? ncpu - 2 : MOVERS;
    if (movers < 1) movers = 1;
    if (mode == 2) movers = 0;
    for (long i = 0; i < movers; i++) pthread_create(&th, 0, mover, (void *)i);
    unsigned cpu = fastp_cpu();
    int bits = argc > 1 && argv[1][0] == '5' ? 521 : 384;
    size = (bits + 7) / 8;
    for (int on = 0; on < 2; on++) {
        unsigned u = on ? cpu : cpu & ~FASTP_DIT;
        if (argc > 2) u &= FASTP_DIT | FASTP_SB;
        if (fastp_init(b + on, &aside_work, bits, u)) return 8;
        printf("%x %s\n", u, !(u & FASTP_A64) ? "portable" : bits == 384 && u & FASTP_PAIRS ? "words" : "neon");
    }
    if (!find()) return 9;
    int with[2] = {0}, lines = 0;
    for (int i = 0; i < K; i++) {
        item *e = &it[i];
        if (!e->word) continue;
        for (int cls = 0; cls < 2; cls++) with[cls] += seen(e, e->d[cls], 150) > 0;
        /* words of the point alone, from before the factor, show for either key */
        if (seen(e, e->d[0], 300)) e->lines = 0;
        lines += e->lines;
        printf("%016llx %d %ld\n", e->word, e->lines, e->lines ? (long)(e->top - e->line[0]) : 0);
    }
    for (int rep = 0; rep < RUNS; rep++) {
        int impl = rep < 3 ? 0 : rep == 3 ? 1 : 2;
        printf("n b=%d i=%d in=%d/%d lines=%d m=%d", bits, impl, with[0], with[1], lines, mode);
        int fast[2][2] = {0}, n[2][2] = {0};
        u64 end = cnt() + 10 * hz;
        for (int r = 0; r < 1200 && cnt() < end; r++) {
            u64 x = rnd();
            int cls = x >> 20 & 1, on = x >> 21 & 1, acting = 1, late = 0;
            item *e = &it[x % K];
            if (!e->lines) continue;
            memcpy(key, e->d[cls], 66);
            if (mode == 3) {
                if (slow()) {
                    usleep(300);
                    r--;
                    continue;
                }
                int any = move(e);
                move(0);
                if (!any) {
                    spin(30000);
                    r--;
                    continue;
                }
            }
            char *q = fresh(e->mark);
            scrub();
            if (mode == 3)
                acting = move(e), late = slow();
            else
                job(2, e);
            fence();
            spin(2000);
            flush(e->mark);
            flush(e->mark + 128);
            fence();
            spin(300);
            go(impl, on, e, cls);
            fence();
            spin(2000);
            u64 t = reload(e->mark, q);
            if (mode == 3)
                late |= slow(), move(0);
            else
                job(0, e);
            if (acting && !late) fast[on][cls] += t < cut, n[on][cls]++;
        }
        for (int on = 0; on < 2; on++) printf(" | d%d %d/%d %d/%d", on, fast[on][0], n[on][0], fast[on][1], n[on][1]);
        printf("\n");
    }
}
