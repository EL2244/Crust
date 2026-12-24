/* bench.c: times elliptic-curve operations of several libraries side by side.
 *
 * README.md describes the method.  In short: every library is loaded into one
 * process (adapter.h); results are compared before anything is timed; the
 * libraries then take turns, in random order, in short visits; two probes run
 * beside the timed calls, one for the core's clock and one for whether another
 * hardware thread shares the core.  Linux on x86-64 or aarch64.
 */
#define _GNU_SOURCE
#include <alloca.h>
#include <dlfcn.h>
#include <link.h>
#include <linux/perf_event.h>
#include <malloc.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <time.h>
#include <unistd.h>

#include "adapter.h"
#include "arch.h"

#ifndef SOURCE
#define SOURCE "unknown" /* the Makefile passes a hash */
#endif
#define POOL 256      /* input sets per curve; calls pick among them at random */
#define MAX_LIBS 128
#define MAX_ROWS 192   /* contenders for one operation */
#define MAX_SEGS 64
#define MAX_CALLS 4096 /* in one visit */
#define WARMUP_US warmup_us /* by default longer than the time Intel cores keep a lowered clock */
#define BLOCK_US 300.0   /* calls between two pairs of probes take about this long */
#define VISIT_US 4000.0
#define LONG_GAP_US 200.0 /* an interruption this long is not a timer tick: the round is dropped */
#define QUIET_CLOCK 0.03 /* a quiet block: both clock probes within 3% of the visit's median */
#define QUIET_WINDOW 0.08 /* and both window probes within 8% of the reading on an unshared core */

static double warmup_us = 3000;

static void die(const char *what, const char *arg)
{
    fprintf(stderr, "bench: %s %s\n", what, arg ? arg : "");
    exit(2);
}

/* ---- time and probes --------------------------------------------------- */

static double tsc_ghz, tsc_overhead, tsc_step, window_best, scalar_ghz;

static double ticks(double us) { return us * 1000 * tsc_ghz; }

/* The clock probe is a chain of 8000 one-cycle additions.  The window probe is
 * 16 independent slow chains, far apart in the instruction stream.  How many of
 * them overlap depends on the size of the reorder buffer, which is split
 * whenever the other hardware thread of the core is awake.  Both are repeated
 * "repeat" times where the counter ticks slowly. */
#define CHAIN_N 100
#define CHAIN_CYCLES 8000.0
#define WINDOW_N 16
static int repeat = 1;

struct probe { double chain, window; }; /* in ticks */

static struct probe probe(void)
{
    window(1), chain(CHAIN_N); /* restore the probes' own code and branch history */
    uint64_t a = now();
    chain(CHAIN_N * repeat);
    uint64_t b = now();
    window(WINDOW_N * repeat);
    uint64_t c = now();
    return (struct probe){(b - a - tsc_overhead) / repeat, (c - b - tsc_overhead) / repeat};
}

/* Counters, where we may read them: core cycles in user mode and, to tell the clock, the ticks
 * of a fixed rate in user mode (both through perf), and all core cycles (arch.h). */
typedef volatile struct perf_event_mmap_page *pmu;
static pmu user_pmu, ref_pmu;
static int have_all;
struct count { double user, ref, all; };
static struct count count_overhead, last_count;
static double ref_per_tick;

static pmu open_pmu(uint64_t event)
{
    struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE, .size = sizeof attr, .config = event,
                                   .config1 = PERF_CONFIG1, .exclude_kernel = 1, .exclude_hv = 1, .pinned = 1};
    int fd = syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
    void *page = fd < 0 ? MAP_FAILED : mmap(NULL, sysconf(_SC_PAGESIZE), PROT_READ, MAP_SHARED, fd, 0);
    return page != MAP_FAILED && ((pmu)page)->cap_user_rdpmc && pmc_readable(((pmu)page)->index) ? page : NULL;
}

static uint64_t read_pmu(pmu p)
{
    uint64_t value = 0;
    uint32_t lock;
    if (p)
        do {
            lock = p->lock;
            uint32_t index = p->index, shift = 64 - p->pmc_width;
            if (!pmc_readable(index))
                die("the cycle counter was taken away", NULL);
            value = p->offset + ((int64_t)(read_pmc(index - 1) << shift) >> shift);
        } while (lock != p->lock);
    return value;
}

struct mark { uint64_t user, ref, all; };
static struct mark mark(void)
{
    now(); /* as a fence */
    return (struct mark){read_pmu(user_pmu), read_pmu(ref_pmu), have_all ? all_cycles() : 0};
}
static struct count since(struct mark a)
{
    struct mark b = mark();
    return (struct count){b.user - a.user, b.ref - a.ref, b.all - a.all};
}
static struct count net(struct count c) /* less what the reading costs */
{
    return (struct count){c.user - count_overhead.user, c.user ? c.ref * (1 - count_overhead.user / c.user) : 0, c.all - count_overhead.all};
}
/* Cycles per tick by the counters; 0 if they cannot tell. */
static double counted_clock(struct count c, double t) { return have_all ? c.all / t : ref_pmu && c.ref ? c.user / c.ref * ref_per_tick : 0; }

static int cmp(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
/* Sorts v. */
static double quantile(double *v, size_t n, double q)
{
    qsort(v, n, sizeof *v, cmp);
    return n ? v[(size_t)(q * (n - 1) + 0.5)] : 0;
}
/* Sorts v.  The mean of the readings within a step of the quantile: some counters advance in coarse
 * steps (10 ns on AMD cores), and an interval then reads as one of two values. */
static double centre(double *v, size_t n, double q, double step)
{
    double middle = quantile(v, n, q), sum = 0, kept = 0;
    for (size_t i = 0; i < n; i++)
        if (v[i] > middle - 1.5 * step && v[i] < middle + 1.5 * step)
            sum += v[i], kept++;
    return kept ? sum / kept : middle;
}

static uint64_t seed;
static uint64_t rnd(void) /* splitmix64 */
{
    uint64_t z = seed += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}

static void calibrate(void)
{
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC_RAW, &a);
    uint64_t t0 = now();
    double ns;
    do {
        clock_gettime(CLOCK_MONOTONIC_RAW, &b);
        ns = (b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec);
    } while (ns < 50e6);
    tsc_ghz = (now() - t0) / ns;

    enum { N = 20000 };
    static double u[N], v[N], w[N];
    for (int i = 0; i < N; i++) { /* intervals of many lengths: the widest gap between their readings is the step */
        uint64_t t = now();
        for (int n = i % 499; n > 0; n--)
            __asm__ volatile("" : "+r"(n));
        u[i] = now() - t;
    }
    quantile(u, N, 0);
    tsc_step = 1;
    for (int i = N / 10; i < N * 6 / 10; i++)
        tsc_step = u[i + 1] - u[i] > tsc_step ? u[i + 1] - u[i] : tsc_step;
    for (int i = 0; i < N; i++) {
        for (int n = i * 37 % 101; n > 0; n--) /* out of step with the counter */
            __asm__ volatile("" : "+r"(n));
        uint64_t t = now();
        u[i] = now() - t;
    }
    tsc_overhead = tsc_step > 4 ? centre(u, N, 0.5, tsc_step) : quantile(u, N, 0.01);
    for (int i = 0; i < N; i++) {
        struct mark m = mark();
        now(), now();
        struct count c = since(m);
        u[i] = c.user, v[i] = c.all;
    }
    count_overhead = (struct count){quantile(u, N, 0.01), 0, quantile(v, N, 0.01)};
    for (int i = 0; ref_pmu && i < 200; i++) { /* the longest undisturbed share of 0.1 ms */
        struct mark m = mark();
        uint64_t t = now();
        chain(5000);
        t = now() - t;
        w[i] = since(m).ref / t;
    }
    ref_per_tick = ref_pmu ? quantile(w, 200, 0.75) : 0;
    repeat = tsc_ghz < 0.5 ? 0.5 / tsc_ghz + 1 : 1;
}

static void pin(int core)
{
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(core, &set);
    if (sched_setaffinity(0, sizeof set, &set))
        die("cannot pin to the core", NULL);
}

static cpu_set_t allowed;

static int trusted, one_thread; /* option -a: the other thread is ours and asleep; -A: there is none */

/* Tries every core we may use, to learn what the window probe reads when a
 * core is not shared, and the clock of scalar code.  On a host so busy that no
 * core is ever alone this reads too high; option -w then gives the value. */
static void survey(double known)
{
    enum { GROUPS = 200, N = 15 };
    double u[N], v[N];
    window_best = 1e9;
    static double ratio[GROUPS], clock[GROUPS];
    for (int c = 0; c < CPU_SETSIZE; c++) {
        if (!CPU_ISSET(c, &allowed))
            continue;
        pin(c);
        for (int g = 0; g < GROUPS; g++) {
            for (int i = 0; i < N; i++) {
                struct probe p = probe();
                u[i] = p.window, v[i] = p.chain;
            }
            clock[g] = centre(v, N, 0.5, tsc_step / repeat);
            ratio[g] = centre(u, N, 0.5, tsc_step / repeat) / clock[g] * CHAIN_CYCLES;
            if (v[N - 3] > v[2] * 1.005 + tsc_step / repeat || u[N - 3] > u[2] * 1.03 + tsc_step / repeat) /* unsteady readings */
                ratio[g] = 1e9;
        }
        double low = quantile(ratio, GROUPS, 0.02), ghz = CHAIN_CYCLES / quantile(clock, GROUPS, 0.05) * tsc_ghz;
        window_best = low < window_best ? low : window_best;
        scalar_ghz = ghz > scalar_ghz ? ghz : scalar_ghz;
    }
    printf("# window_surveyed: %.0f\n", window_best);
    if (known)
        window_best = known;
    if (window_best == 1e9 && !one_thread)
        die("no steady core found: give the window probe's reading with -w", NULL);
}

/* A reading below the best means that the clock probe was held up. */
static int alone(struct probe p)
{
    if (one_thread)
        return 1;
    double w = p.window / p.chain * CHAIN_CYCLES / window_best;
    return w > 1 - QUIET_WINDOW && w < 1 + QUIET_WINDOW && CHAIN_CYCLES / p.chain * tsc_ghz > scalar_ghz / 2;
}

/* Before each visit: if the core is shared just now, look for one that is not. */
static void settle(void)
{
    static int core;
    for (int tries = 0; tries < 4 * CPU_COUNT(&allowed); tries++) {
        int good = 0;
        for (int i = 0; i < 20; i++)
            good += alone(probe());
        if (good >= 19)
            return;
        do
            core = (core + 1) % CPU_SETSIZE;
        while (!CPU_ISSET(core, &allowed));
        pin(core);
    }
}

/* The median clock probe among those taken alone on the core; 0 if they are too few. */
static double clock_of(const struct probe *p, int n)
{
    static double c[MAX_CALLS];
    int kept = 0;
    for (int i = 0; i < n; i++)
        if (alone(p[i]))
            c[kept++] = p[i].chain;
    return 3 * kept >= n ? centre(c, kept, 0.5, tsc_step / repeat) : 0;
}

static int quiet(struct probe p, double chain_median)
{
    return p.chain > chain_median * (1 - QUIET_CLOCK) && p.chain < chain_median * (1 + QUIET_CLOCK) && alone(p);
}

/* Time that interrupts and the hypervisor take from us: gaps in a loop that reads the clock. */
static double stolen, watched;
static void watch(double us)
{
    uint64_t start = counter(), last = start;
    while (last - start < ticks(us)) {
        uint64_t t = counter();
        if (t - last > ticks(1) && t - last < ticks(LONG_GAP_US))
            stolen += t - last;
        last = t;
    }
    watched += last - start;
}

/* ---- libraries --------------------------------------------------------- */

static struct lib {
    const struct bench_lib *api;
    struct { char *from, *to; } seg[MAX_SEGS]; /* mapped code and data, for flushing */
    int n_seg;
} libs[MAX_LIBS];
static int n_libs;

/* Records the segments of the adapter's own file, and of every file that was
 * mapped while it was being opened. */
struct scan { struct lib *lib; void *own; int skip, seen; };
static int scan_one(struct dl_phdr_info *info, size_t size, void *arg)
{
    struct scan *s = arg;
    (void)size;
    if (s->seen++ < s->skip && (void *)info->dlpi_addr != s->own)
        return 0;
    for (int i = 0; s->lib && i < info->dlpi_phnum && s->lib->n_seg < MAX_SEGS; i++) {
        const ElfW(Phdr) *p = &info->dlpi_phdr[i];
        if (p->p_type != PT_LOAD || !(p->p_flags & PF_R))
            continue;
        char *from = (char *)info->dlpi_addr + p->p_vaddr;
        s->lib->seg[s->lib->n_seg].from = (char *)((uintptr_t)from & ~63ul);
        s->lib->seg[s->lib->n_seg++].to = from + p->p_memsz;
    }
    return 0;
}

static void load(char *spec)
{
    char *arg = strchr(spec, ':');
    if (arg)
        *arg++ = 0;
    struct scan before = {0};
    dl_iterate_phdr(scan_one, &before);
    void *h = dlopen(spec, RTLD_NOW | RTLD_LOCAL);
    if (!h)
        die("cannot load:", dlerror());
    const struct bench_lib *(*open)(const char *) = (const struct bench_lib *(*)(const char *))dlsym(h, "bench_open");
    const struct bench_lib *api = open ? open(arg ? arg : "") : NULL;
    if (!api) {
        fprintf(stderr, "bench: skipping %s:%s (not supported here)\n", spec, arg ? arg : "");
        return;
    }
    if (api->abi != BENCH_ABI || n_libs == MAX_LIBS)
        die("wrong ABI or too many libraries:", spec);
    Dl_info where;
    dladdr((void *)open, &where);
    struct scan after = {&libs[n_libs], where.dli_fbase, before.seen, 0};
    dl_iterate_phdr(scan_one, &after);
    libs[n_libs++].api = api;
}

/* The control takes its turn like any library and must read 60000 cycles. */
static int control_run(void *state, size_t i) { return (void)state, (void)i, control(), 0; }
static int nothing_run(void *state, size_t i) { return (void)state, (void)i, 0; }
static const struct bench_op control_op = {.variant = "60000 cycles", .batch = 1, .chain = 1, .run = control_run};
static const struct bench_lib control_api = {.name = "control"};
static struct lib control_lib = {.api = &control_api};

/* ---- inputs and cross-checks ------------------------------------------- */

static const struct curve { const char *name; size_t len, digest_len; const char *n, *p; } curves[] = {
    {"P-256", 32, 32, "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
     "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"},
    {"P-384", 48, 48,
     "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
     "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff"},
    {"P-521", 66, 64,
     "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa"
     "51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
     "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
     "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"},
    {"25519", 32, 32, NULL, NULL},
};

/* Uniform in [1, bound-1] by rejection (zero never comes up), or any bytes. */
static void random_below(uint8_t *out, size_t len, const char *bound_hex)
{
    uint8_t bound[BENCH_MAX];
    for (size_t i = 0; bound_hex && i < len; i++)
        sscanf(bound_hex + 2 * i, "%2hhx", &bound[i]);
    do {
        for (size_t i = 0; i < len; i++)
            out[i] = rnd();
        if (bound_hex && bound[0] == 1)
            out[0] &= 1;
    } while (bound_hex && memcmp(out, bound, len) >= 0);
}

#define OUT (1 + 3 * BENCH_MAX)
struct results { size_t n, len[POOL]; uint8_t v[POOL][OUT]; };

static void run_all(const struct bench_op *op, const struct bench_input *pool, struct results *r)
{
    r->n = POOL / op->batch * op->batch;
    void *state = op->prepare(op, pool, r->n);
    if (!state)
        die("prepare failed:", op->name);
    for (size_t i = 0; i < r->n; i += op->batch) {
        if (op->run(state, i))
            die("run failed:", op->name);
        for (size_t j = 0; j < op->batch; j++)
            r->len[i + j] = op->result(state, j, r->v[i + j]);
    }
    op->release(state);
}

/* The first library on the command line that has the operation is the reference. */
static const struct bench_op *reference(const char *curve, const char *name, unsigned chain)
{
    for (int l = 0; l < n_libs; l++)
        for (size_t i = 0; i < libs[l].api->n_ops; i++) {
            const struct bench_op *op = &libs[l].api->ops[i];
            if (!strcmp(op->curve, curve) && !strcmp(op->name, name) && op->chain == chain && op->batch == 1)
                return op;
        }
    return NULL;
}

static int make_pool(const struct curve *c, struct bench_input *pool)
{
    static struct bench_input tmp[POOL];
    static struct results r;
    const struct bench_op *mul_base = reference(c->name, "mul_base", 1), *sign = reference(c->name, "sign", 1);
    const struct bench_op *hash = reference(c->name, "hash", 1);
    if (!mul_base || !sign || !hash || !reference(c->name, "verify", 1) || !reference(c->name, "ecdh", 1))
        return 0;
    for (int i = 0; i < POOL; i++) {
        struct bench_input *in = &pool[i];
        *in = (struct bench_input){.len = c->len, .digest_len = c->digest_len};
        random_below(in->d, c->len, c->n), random_below(in->k, c->len, c->n);
        random_below(in->a, c->len, c->n), random_below(in->b, c->len, c->n);
        random_below(in->x, c->len, c->p), random_below(in->y, c->len, c->p);
        random_below(in->msg, sizeof in->msg, NULL);
    }
    run_all(hash, pool, &r);
    for (int i = 0; i < POOL; i++)
        memcpy(pool[i].digest, r.v[i], c->digest_len);
    for (int pass = 0; pass < 2; pass++) { /* Q = [d]G, then P = [random]G */
        memcpy(tmp, pool, sizeof tmp);
        for (int i = 0; i < POOL; i++)
            pass ? random_below(tmp[i].k, c->len, c->n) : (void)memcpy(tmp[i].k, pool[i].d, c->len);
        run_all(mul_base, tmp, &r);
        for (int i = 0; i < POOL; i++)
            memcpy(pass ? pool[i].P : pool[i].Q, r.v[i], r.len[i]);
    }
    run_all(sign, pool, &r);
    for (int i = 0; i < POOL; i++)
        memcpy(pool[i].sig, r.v[i], 2 * c->len);
    return 1;
}

/* Returns the number of inputs on which op is wrong or differs from the
 * reference, or -1 if there is nothing to compare with. */
static int check(const struct curve *c, const struct bench_op *op, const struct bench_input *pool)
{
    static struct bench_input tmp[POOL];
    static struct results mine, ref;
    const struct bench_op *same = reference(c->name, strcmp(op->name, "mul2") ? op->name : "mul2_vt", op->chain);
    int bad = 0;
    run_all(op, pool, &mine);
    memcpy(tmp, pool, sizeof tmp);
    if (!strcmp(op->name, "sign")) { /* the reference accepts the signatures */
        for (size_t i = 0; i < mine.n; i++)
            memcpy(tmp[i].sig, mine.v[i], 2 * c->len);
        run_all(reference(c->name, "verify", 1), tmp, &ref);
        for (size_t i = 0; i < mine.n; i++)
            bad += mine.len[i] != 2 * c->len || ref.v[i][0] != 1;
    } else if (!strcmp(op->name, "verify")) { /* accepts; and refuses another message */
        for (size_t i = 0; i < mine.n; i++)
            random_below(tmp[i].msg, sizeof tmp[i].msg, NULL), random_below(tmp[i].digest, c->digest_len, NULL);
        run_all(op, tmp, &ref);
        for (size_t i = 0; i < mine.n; i++)
            bad += mine.v[i][0] != 1 || ref.v[i][0] != 0;
    } else if (!strcmp(op->name, "keygen")) { /* the point belongs to the secret */
        for (size_t i = 0; i < mine.n; i++)
            memcpy(tmp[i].k, mine.v[i], c->len);
        run_all(reference(c->name, "mul_base", 1), tmp, &ref);
        for (size_t i = 0; i < mine.n; i++)
            bad += mine.len[i] != c->len + ref.len[i] || memcmp(mine.v[i] + c->len, ref.v[i], ref.len[i]) ||
                   (i && !memcmp(mine.v[i], mine.v[i - 1], c->len));
    } else if (!strcmp(op->name, "ecdhe")) { /* the peer, whose secret is d here, gets the same x */
        for (size_t i = 0; i < mine.n; i++)
            memcpy(tmp[i].P, pool[i].Q, sizeof tmp[i].P);
        run_all(op, tmp, &mine);
        for (size_t i = 0; i < mine.n; i++)
            memcpy(tmp[i].k, pool[i].d, c->len), memcpy(tmp[i].P, mine.v[i] + c->len, 1 + 2 * c->len);
        run_all(reference(c->name, "ecdh", 1), tmp, &ref);
        for (size_t i = 0; i < mine.n; i++)
            bad += mine.len[i] != 1 + 3 * c->len || memcmp(mine.v[i], ref.v[i], c->len);
    } else if (!same || same == op) {
        return -1;
    } else {
        run_all(same, pool, &ref);
        for (size_t i = 0; i < mine.n; i++)
            bad += !mine.len[i] || mine.len[i] != ref.len[i] || memcmp(mine.v[i], ref.v[i], ref.len[i]);
    }
    return bad;
}

/* ---- what happens between calls ---------------------------------------- */

static char *evict_buf;
static size_t evict_bytes; /* twice the L2 cache */
#define SLED_BYTES (2048 * 64)

/* Displaces L1 and L2 by reading a buffer, and the instruction cache, the
 * decoded-instruction cache and branch targets by jumping through code. */
static __attribute__((noinline)) void evict(void)
{
    for (size_t i = 0; i < evict_bytes; i += 64)
        (void)*(volatile char *)(evict_buf + i);
    jump_through_code();
}

/* With -H: the resident pages of all unnamed writable mappings (heaps and .bss, of
 * all libraries), up to 512 MiB.  The list is read at the start of each visit. */
static int heap_too;
static char *heap_page[1 << 17];
static size_t heap_pages;
static unsigned char resident[1 << 18];
static void list_heap(void)
{
    FILE *f = fopen("/proc/self/maps", "r");
    char line[512], mode[8], name[300];
    unsigned long from, to, inode;
    for (heap_pages = 0; f && fgets(line, sizeof line, f);) {
        *name = 0;
        if (sscanf(line, "%lx-%lx %7s %*s %*s %lu %299s", &from, &to, mode, &inode, name) < 4 || strncmp(mode, "rw", 2) ||
            inode || (*name && strcmp(name, "[heap]") && strncmp(name, "[anon", 5)))
            continue;
        if ((to - from) / 4096 > sizeof resident || mincore((void *)from, to - from, resident))
            continue;
        for (char *p = (char *)from; p < (char *)to && heap_pages < sizeof heap_page / sizeof *heap_page; p += 4096)
            if (resident[(p - (char *)from) / 4096] & 1 && (size_t)(p - evict_buf) >= evict_bytes &&
                (size_t)(p - (char *)heap_page) >= sizeof heap_page)
                heap_page[heap_pages++] = p;
    }
    if (f)
        fclose(f);
}

static void flush_heap(void)
{
    for (size_t i = 0, n; i < heap_pages; i += n) {
        for (n = 1; i + n < heap_pages && heap_page[i + n] == heap_page[i] + 4096 * n; n++)
            ;
        if (mincore(heap_page[i], 4096 * n, resident)) /* unmapped since */
            continue;
        for (char *p = heap_page[i]; p < heap_page[i] + 4096 * n; p += 64)
            flush_line(p);
    }
}

/* Sends the library's code and static data to memory.  Without -H, what a
 * library keeps on the heap is displaced from L2 only. */
static void flush(const struct lib *lib)
{
    if (heap_too)
        flush_heap();
    for (int i = 0; i < lib->n_seg; i++)
        for (char *p = lib->seg[i].from; p < lib->seg[i].to; p += 64)
            flush_line(p);
    flush_done();
}

enum work { SCALAR, COPY, WALK, SLEEP };
static const char *const work_names[] = {"scalar", "copy", "walk", "sleep"};
#define COPY_BYTES 1024
#define COPY_EVERY_US 400.0
static void **walk_at; /* a random cycle through walk_bytes, half the L2 cache */
static size_t walk_bytes;
static double walk_steps_per_us;

static void walk(uint64_t steps)
{
    void **p = walk_at;
    while (steps--)
        p = *p;
    walk_at = p;
}

static void make_buffers(size_t l2_kib)
{
    size_t l2 = 0;
    FILE *f = fopen("/sys/devices/system/cpu/cpu0/cache/index2/size", "r");
    if (!l2_kib && !(f && fscanf(f, "%zuK", &l2_kib) == 1))
        die("size of the L2 cache unknown: give it with -L", NULL);
    l2 = l2_kib * 1024;
    size_t lines = l2 / 2 / 64;
    evict_bytes = 2 * l2, walk_bytes = lines * 64;
    evict_buf = aligned_alloc(4096, evict_bytes);
    memset(evict_buf, 1, evict_bytes);
    void **buf = aligned_alloc(4096, walk_bytes);
    for (size_t i = 0; i < lines; i++)
        buf[8 * i] = &buf[8 * i];
    for (size_t i = lines - 1; i > 0; i--) { /* Sattolo's shuffle gives a single cycle */
        size_t j = rnd() % i;
        void *t = buf[8 * i];
        buf[8 * i] = buf[8 * j], buf[8 * j] = t;
    }
    walk_at = buf;
    double t[21];
    for (int i = 0; i < 21; i++) {
        uint64_t t0 = now();
        walk(100000);
        t[i] = now() - t0;
    }
    walk_steps_per_us = 100000 / quantile(t, 21, 0.1) * ticks(1);
}

/* A fixed amount of other work, which takes "us" on an undisturbed core. */
static void work(enum work kind, double us)
{
    static void *(*volatile copy)(void *, const void *, size_t) = memcpy;
    static char from[COPY_BYTES], to[COPY_BYTES];
    static double since_copy;
    if (kind == SLEEP) {
        struct timespec t = {0, us * 1000};
        clock_nanosleep(CLOCK_MONOTONIC, 0, &t, NULL);
    } else if (kind == WALK) {
        walk(us * walk_steps_per_us);
    } else {
        while (kind == COPY && since_copy + us >= COPY_EVERY_US) {
            double part = COPY_EVERY_US - since_copy;
            chain(1 + part * 1000 * scalar_ghz / 80);
            copy(to, from, COPY_BYTES);
            us -= part, since_copy = 0;
        }
        chain(1 + us * 1000 * scalar_ghz / 80);
        since_copy += kind == COPY ? us : 0;
    }
}

/* ---- timing ------------------------------------------------------------ */

struct values { double *v; size_t n, cap; };
struct series {
    struct values ticks, cycles;         /* by the probes */
    struct values user, all, slowdown, timed; /* by the counters */
    struct count sum;                    /* and what they read in all, over "span" ticks */
    double span;
    size_t seen;
};
struct row {
    struct lib *lib;
    const struct bench_op *op;
    void *state;
    size_t n_inputs, last;
    double gap, gaps;          /* ticks between calls, summed, and their number */
    struct series call, total; /* total: server scenarios only */
};

static void add(struct values *a, double x)
{
    if (a->n == a->cap)
        a->v = realloc(a->v, (a->cap = 2 * a->cap + 1024) * sizeof x);
    a->v[a->n++] = x;
}

/* The counters do not need a steady clock: their readings are kept whenever the core was not shared. */
static void record(struct series *s, double t, double cycles_per_tick, struct count c, int keep, int unshared)
{
    s->seen++;
    if (keep)
        add(&s->ticks, t), add(&s->cycles, t * cycles_per_tick);
    if (unshared) {
        add(&s->user, c.user), add(&s->all, c.all);
        s->sum.user += c.user, s->sum.ref += c.ref, s->sum.all += c.all, s->span += t;
    }
}

/* One timed call, on inputs other than those of the call before. */
static double call(struct row *r, int (*run)(void *, size_t))
{
    size_t slots = r->n_inputs / r->op->batch;
    r->last = (r->last + 1 + rnd() % (slots > 1 ? slots - 1 : 1)) % slots;
    size_t i = r->last * r->op->batch;
    struct mark m = mark();
    uint64_t t0 = now();
    int failed = run(r->state, i);
    uint64_t t1 = now();
    struct count c = since(m);
    if (failed)
        die("run failed:", r->op->name);
    after_call();
    last_count = net(c);
    /* a coarse step is spread out, so that quantiles fall between its multiples */
    return t1 - t0 - tsc_overhead + (tsc_step > 4 ? tsc_step * ((rnd() >> 11) * 0x1p-53 - 0.5) : 0);
}

enum scenario { WARM, COLD_L2, COLD_MEM, SERVER };

/* Back-to-back calls, or calls after eviction.  Cycles are ticks times the
 * clock that the probes read right after the calls. */
static void visit_plain(struct row *r, enum scenario s)
{
    static double t[MAX_CALLS];
    static struct count count[MAX_CALLS];
    static struct probe p[MAX_CALLS];
    double one = 0;
    for (uint64_t t0 = now(), n = 0; n < 2 || now() - t0 < ticks(WARMUP_US); n++)
        one = call(r, r->op->run);
    int per = s != WARM || one > ticks(BLOCK_US) ? 1 : one < ticks(BLOCK_US) / 32 ? 32 : ticks(BLOCK_US) / one;
    int blocks = 0;
    if (s == COLD_MEM && heap_too)
        list_heap();
    p[0] = probe();
    for (uint64_t t0 = now(); blocks < 4 || (now() - t0 < ticks(VISIT_US) && (blocks + 1) * per < MAX_CALLS); blocks++) {
        for (int i = 0; i < per; i++) {
            if (s != WARM) {
                uint64_t g = now();
                if (s == COLD_MEM)
                    flush(r->lib);
                evict();
                r->gap += now() - g, r->gaps++;
            }
            t[blocks * per + i] = call(r, r->op->run);
            count[blocks * per + i] = last_count;
        }
        if (s != WARM) /* the eviction has displaced the probes too */
            probe();
        p[blocks + 1] = probe();
    }
    double clock = clock_of(p + 1, blocks);
    for (int i = 0; i < blocks * per; i++)
        record(&r->call, t[i], CHAIN_CYCLES / clock, count[i], quiet(p[i / per], clock) && quiet(p[i / per + 1], clock),
               alone(p[i / per]) && alone(p[i / per + 1]));
}

/* Rounds of one call and "us" of other work.  Returns the mean length of the
 * quiet rounds (0 if fewer than half were quiet), and the calls' own times.
 * The mean, because a round of a millisecond or more is never free of timer
 * ticks, and because a call may be slow in some rounds only. */
static double rounds(struct row *r, int (*run)(void *, size_t), enum work kind, double us, int *n, double *calls,
                     struct count *count, char *ok, struct count *mean)
{
    static double len[MAX_CALLS], c[MAX_CALLS];
    static struct count whole[MAX_CALLS];
    static struct probe p[MAX_CALLS];
    uint64_t start = now();
    int kept = 0;
    *n = 0;
    for (int i = 0; *n < 5 || (now() - start < ticks(WARMUP_US + VISIT_US) && *n < MAX_CALLS); i++) {
        struct mark m = mark();
        uint64_t t0 = now();
        calls[*n] = call(r, run);
        count[*n] = last_count;
        uint64_t t1 = now();
        if (kind == SLEEP) /* probes right after the call, not right before the next one */
            p[*n] = probe();
        work(kind, us);
        if (kind != SLEEP)
            p[*n] = probe();
        uint64_t t2 = now();
        len[*n] = t2 - t0 - tsc_overhead, whole[*n] = net(since(m));
        if (i >= 2 && t0 - start > ticks(WARMUP_US)) { /* a steady state has been reached */
            r->gap += run == nothing_run ? 0 : t2 - t1, r->gaps += run != nothing_run;
            ++*n;
        }
    }
    /* Here the clock may change within a visit, so only the window probe counts. */
    double limit = quantile(memcpy(c, len, *n * sizeof *c), *n, 0.5) + ticks(LONG_GAP_US), sum = 0;
    *mean = (struct count){0};
    for (int i = 0, before = 1; i < *n; i++) {
        int after = alone(p[i]) || (trusted && kind == SLEEP); /* there the probe follows the call, and dense code disturbs it */
        if ((ok[i] = before && after && len[i] < limit))
            sum += len[i], kept++, mean->user += whole[i].user, mean->ref += whole[i].ref, mean->all += whole[i].all;
        before = after;
    }
    if (kept)
        mean->user /= kept, mean->ref /= kept, mean->all /= kept;
    return 2 * kept >= *n ? sum / kept : 0;
}

/* The same loop without and with the call.  "total" is the difference: the
 * call and all it costs the work around it.  Since a call may change the
 * clock, cycles here are ticks times the clock of the loop without calls.
 * The stolen share is taken off the difference, which is one of means.  The
 * counters split it: more cycles, and a slower clock for the whole round. */
static void visit_server(struct row *r, enum work kind, double us)
{
    static double calls[MAX_CALLS];
    static struct count count[MAX_CALLS];
    static char ok[MAX_CALLS];
    struct count a, b;
    struct probe p[9];
    int n;
    double without = rounds(r, nothing_run, kind == SLEEP ? SCALAR : kind, kind == SLEEP ? 10 : us, &n, calls, count, ok, &a);
    for (int i = 0; i < 9; i++)
        p[i] = probe();
    double clock = clock_of(p, 9);
    double with = rounds(r, r->op->run, kind, us, &n, calls, count, ok, &b), ours = 1 - stolen / watched;
    for (int i = 0; i < n; i++)
        record(&r->call, calls[i], CHAIN_CYCLES / clock, count[i], ok[i] && without && clock, ok[i]);
    if (kind != SLEEP) {
        int keep = with && without && clock;
        record(&r->total, (with - without) * ours, CHAIN_CYCLES / clock, (struct count){b.user - a.user, 0, (b.all - a.all) * ours}, keep, keep);
        double slowdown = keep && counted_clock(b, with) ? counted_clock(a, without) / counted_clock(b, with) : 0;
        if (slowdown)
            add(&r->total.slowdown, slowdown), add(&r->total.timed, user_pmu ? b.user * slowdown - a.user : (b.all * slowdown - a.all) * ours);
    }
}

static __attribute__((noinline)) void visit(struct row *r, enum scenario s, enum work kind, double us)
{
    volatile char *pad = alloca(64 * (1 + rnd() % 64)); /* vary the stack's place within a page */
    *pad = 0;
    settle();
    s == SERVER ? visit_server(r, kind, us) : visit_plain(r, s);
    *pad = 1;
}

static double inner_mean(struct values *a) /* of the middle eight tenths */
{
    double sum = 0;
    size_t cut = a->n / 10;
    qsort(a->v, a->n, sizeof *a->v, cmp);
    for (size_t i = cut; i < a->n - cut; i++)
        sum += a->v[i];
    return a->n ? sum / (a->n - 2 * cut) : 0;
}

static void report(const struct curve *c, const char *name, struct row *r, const char *scenario, double us,
                   const char *what, struct series *s)
{
    double per = (double)r->op->batch * r->op->chain, sum_t = 0, sum_c = 0;
    size_t n = s->ticks.n;
    if (!s->seen)
        return;
    for (size_t i = 0; i < n; i++)
        sum_t += s->ticks.v[i], sum_c += s->cycles.v[i];
#define Q(a, q) quantile(s->a.v, s->a.n, q)
    printf("%s,%s,%s,%s,%u,%u,%s,%g,%s,%.0f,%zu,%.3f,%.3f,%.2f,%.2f,%.2f,%.2f,%.3f,%.3f,%.2f,%.2f,%.2f,%.2f,%zu,%.4f,%.5f,%.5f,%.5f,%.2f,%.2f,%.3f\n",
           r->lib->api->name, r->op->variant, c->name, name, r->op->batch, r->op->chain, scenario, us, what,
           r->gaps ? r->gap / r->gaps / ticks(1) : 0, n, (double)n / s->seen, Q(ticks, 0.5) / tsc_ghz / per,
           Q(cycles, 0.5) / per, Q(cycles, 0.25) / per, Q(cycles, 0.75) / per, n ? sum_c / n / per : 0,
           sum_t ? sum_c / sum_t * tsc_ghz : 0, stolen / watched, Q(user, 0.5) / per, Q(user, 0.25) / per,
           Q(all, 0.5) / per, Q(all, 0.25) / per, s->user.n,
           s == &r->call && s->span ? counted_clock(s->sum, s->span) * tsc_ghz : 0, Q(slowdown, 0.5), Q(slowdown, 0.25),
           Q(slowdown, 0.75), Q(timed, 0.5) / per, inner_mean(&s->timed) / per,
           Q(ticks, 0.25) / tsc_ghz / per);
    s->ticks.n = s->cycles.n = s->user.n = s->all.n = s->slowdown.n = s->timed.n = s->seen = 0;
    s->sum = (struct count){0}, s->span = 0;
}

static double patience = 3;

static void measure(const struct curve *c, const char *name, struct row *rows, int n, const char *scenario, double us,
                    double seconds)
{
    enum scenario s = !strcmp(scenario, "warm") ? WARM : !strcmp(scenario, "cold-l2") ? COLD_L2
                    : !strcmp(scenario, "cold-mem") ? COLD_MEM : SERVER;
    enum work kind = SCALAR;
    while (s == SERVER && strcmp(scenario, work_names[kind]))
        if (kind++ == SLEEP)
            die("unknown scenario", scenario);
    stolen = watched = 0;
    watch(20000);
    uint64_t start = now();
    for (int round = 0;; round++) {
        /* Up to "patience" times as long while a row has few quiet samples. */
        int few = 0;
        for (int i = 0; i < n; i++)
            few |= rows[i].call.ticks.n < 30 || (rows[i].total.seen && rows[i].total.ticks.n < 8);
        if (round >= 5 && now() - start > ticks(seconds * 1e6 * n * (few ? patience : 1)))
            break;
        int order[MAX_ROWS];
        settle();
        watch(3000);
        for (int i = 0; i < n; i++) {
            int j = rnd() % (i + 1);
            order[i] = i, order[i] = order[j], order[j] = i;
        }
        for (int i = 0; i < n; i++)
            visit(&rows[order[i]], s, kind, us);
    }
    for (int i = 0; i < n; i++) {
        report(c, name, &rows[i], scenario, us, "call", &rows[i].call);
        report(c, name, &rows[i], scenario, us, "total", &rows[i].total);
        rows[i].gap = rows[i].gaps = 0;
    }
    fflush(stdout);
}

/* ---- main -------------------------------------------------------------- */

static int listed(const char *list, const char *word)
{
    size_t n = strlen(word);
    for (const char *p = list; p; p = strchr(p, ',') ? strchr(p, ',') + 1 : NULL)
        if (!strncmp(p, word, n) && (p[n] == ',' || !p[n]))
            return 1;
    return !list;
}

static void header(uint64_t first_seed)
{
    char line[4096];
    struct utsname u;
    FILE *f = fopen("/proc/cpuinfo", "r");
    while (f && fgets(line, sizeof line, f) && line[0] != '\n')
        if (!strncmp(line, "model", 5) || !strncmp(line, "cpu family", 10) || !strncmp(line, "stepping", 8) ||
            !strncmp(line, "microcode", 9) || !strncmp(line, "CPU ", 4))
            printf("# %.*s: %s", (int)strcspn(line, "\t:"), line, strchr(line, ':') + 2);
    uname(&u);
    printf("# virtual machine: %s\n# kernel: %s %.*s\n# compiler: %s\n", virtual_machine(), u.sysname,
           (int)(strchr(strchr(u.release, '.') + 1, '.') - u.release), u.release, __VERSION__);
    printf("# cores: %d\n# seed: %lu\n# tsc_ghz: %.4f\n# scalar_ghz: %.3f\n# window_best: %.0f\n", CPU_COUNT(&allowed),
           first_seed, tsc_ghz, scalar_ghz, window_best);
    printf("# tsc_overhead: %.1f ticks, taken off every reading\n# tsc_step: %.0f ticks\n", tsc_overhead, tsc_step);
    printf("# counters:%s%s%s\n", user_pmu ? " user" : "", ref_pmu ? " ref" : "", have_all ? " all" : "");
    printf("# counter_overhead: %.0f cycles user, %.0f all; ref_per_tick %.4f\n", count_overhead.user, count_overhead.all, ref_per_tick);
    printf("# evict_bytes: %zu data, %d code\n# walk_bytes: %zu\n", evict_bytes, SLED_BYTES, walk_bytes);
    for (int l = 0; l < n_libs; l++) {
        size_t bytes = 0;
        for (int i = 0; i < libs[l].n_seg; i++)
            bytes += libs[l].seg[i].to - libs[l].seg[i].from;
        printf("# library %s: %s; %zu bytes mapped\n", libs[l].api->name, libs[l].api->version, bytes);
    }
    printf("library,variant,curve,op,batch,chain,scenario,work_us,what,gap_us,n,quiet,ns,cycles,q1,q3,mean,ghz,stolen,"
           "counted,counted_q1,all,all_q1,n_counted,counted_ghz,slowdown,slowdown_q1,slowdown_q3,counted_timed,counted_timed_mean,ns_q1\n");
}

int main(int argc, char **argv)
{
    const char *want_curves = NULL, *want_ops = NULL, *counters = NULL;
    char scenarios[256] = "warm", gaps[256] = "10,30,100,300,1000,3000,5000";
    double seconds = 0.3, known = 0;
    int notes = 0, single = 0, l2_kib = 0, opt;
    seed = now();
    while ((opt = getopt(argc, argv, "C:o:s:g:t:p:r:w:L:c:W:aAH1l")) != -1)
        switch (opt) {
        case 'C': want_curves = optarg; break;
        case 'o': want_ops = optarg; break;
        case 's': snprintf(scenarios, sizeof scenarios, "%s", optarg); break;
        case 'g': snprintf(gaps, sizeof gaps, "%s", optarg); break;
        case 't': seconds = atof(optarg); break;
        case 'p': patience = atof(optarg); break;
        case 'r': seed = strtoull(optarg, NULL, 0); break;
        case 'w': known = atof(optarg); break;
        case 'L': l2_kib = atoi(optarg); break;
        case 'c': counters = optarg; break;
        case 'W': warmup_us = atof(optarg); break;
        case 'a': trusted = 1; break;
        case 'A': one_thread = 1; break;
        case 'H': heap_too = 1; break;
        case '1': single = 1; break;
        case 'l': notes = 1; break;
        default:
            die("usage: bench [-C curves] [-o operations] [-s scenarios] [-g microseconds of work]\n"
                "  [-t seconds per row] [-p factor on -t if the host is busy] [-r seed]\n"
                "  [-w window probe when alone] [-L KiB of L2 cache] [-c counters to try: perf,all,none]\n"
                "  [-W microseconds of warm-up in a visit] [-a: after a sleep, take the core to be ours alone]\n"
                "  [-A: the core has one thread] [-H: cold-mem flushes the heap too; pages of 4 KiB] [-1] [-l]\n"
                "  reference.so other.so[:arg]...\n"
                "scenarios: warm,cold-l2,cold-mem,scalar,copy,walk,sleep (-s check: only compare results)\n"
                "-1 leaves out batches; -l lists the operations and what they call; taskset limits the cores that are used", NULL);
        }
    if (heap_too) /* what calls free stays mapped */
        mallopt(M_MMAP_THRESHOLD, 1 << 25), mallopt(M_TRIM_THRESHOLD, 1 << 30);
    uint64_t first_seed = seed;
    sched_getaffinity(0, sizeof allowed, &allowed);
    for (int i = optind; i < argc; i++) /* before pinning: threads of a library's runtime stay free */
        load(argv[i]);
    for (int l = 0; notes && l < n_libs; l++)
        for (size_t i = 0; i < libs[l].api->n_ops; i++) {
            const struct bench_op *op = &libs[l].api->ops[i];
            printf("| %s %s | %s | %s | %s |\n", libs[l].api->name, op->variant, op->curve, op->name, op->note);
        }
    if (notes)
        return 0;
    prctl(PR_SET_TIMERSLACK, 1);
    pin(sched_getcpu());
    if (listed(counters, "perf") && (user_pmu = open_pmu(PERF_COUNT_HW_CPU_CYCLES)))
        ref_pmu = open_pmu(PERF_COUNT_HW_REF_CPU_CYCLES);
    have_all = listed(counters, "all") && all_cycles_readable();
    calibrate();
    if (!counters && count_overhead.all > 1000) /* the hypervisor answers the reading, which disturbs the calls */
        have_all = 0;
    survey(known);
    settle();
    calibrate(); /* again, now on a core of our own */
    make_buffers(l2_kib);
    printf("# source: %s\n# options:", SOURCE);
    for (int i = 1; i < optind; i++)
        printf(" %s", argv[i]);
    printf("\n");
    header(first_seed);

    static struct bench_input pool[POOL];
    int wrong = 0;
    for (const struct curve *c = curves; c < curves + sizeof curves / sizeof *curves; c++) {
        if (!listed(want_curves, c->name) || !make_pool(c, pool))
            continue;
        char done[4096] = "";
        for (int l0 = 0; l0 < n_libs; l0++)
            for (size_t i0 = 0; i0 < libs[l0].api->n_ops; i0++) {
                const char *name = libs[l0].api->ops[i0].name;
                if (strcmp(libs[l0].api->ops[i0].curve, c->name) || !listed(want_ops, name) || listed(done, name))
                    continue;
                strcat(strcat(done, ","), name);
                static struct row rows[MAX_ROWS];
                int n = 0;
                rows[n].lib = &control_lib, rows[n].op = &control_op, rows[n++].n_inputs = 1;
                for (int l = l0; l < n_libs; l++)
                    for (size_t i = 0; i < libs[l].api->n_ops; i++) {
                        const struct bench_op *op = &libs[l].api->ops[i];
                        if (strcmp(op->curve, c->name) || strcmp(op->name, name) || (single && op->batch > 1))
                            continue;
                        int bad = check(c, op, pool);
                        printf("# check %s %s %s %s: ", libs[l].api->name, op->variant, c->name, name);
                        bad < 0 ? printf("the reference, or nothing to compare with\n")
                                : printf("%d wrong of %u\n", bad, POOL / op->batch * op->batch);
                        if (n == MAX_ROWS)
                            die("too many rows for", name);
                        if (bad > 0) {
                            wrong = 1;
                            continue; /* not timed */
                        }
                        rows[n].lib = &libs[l], rows[n].op = op, rows[n].last = 0;
                        rows[n].n_inputs = POOL / op->batch * op->batch;
                        rows[n].state = op->prepare(op, pool, rows[n].n_inputs);
                        n++;
                    }
                char list[256], *save, *save2;
                for (char *s = strtok_r(strcpy(list, scenarios), ",", &save); s; s = strtok_r(NULL, ",", &save)) {
                    char list2[256];
                    if (!strcmp(s, "check"))
                        continue;
                    if (!strcmp(s, "warm") || !strncmp(s, "cold-", 5))
                        measure(c, name, rows, n, s, 0, seconds);
                    else
                        for (char *g = strtok_r(strcpy(list2, gaps), ",", &save2); g; g = strtok_r(NULL, ",", &save2))
                            measure(c, name, rows, n, s, atof(g), seconds);
                }
                for (int i = 1; i < n; i++)
                    rows[i].op->release(rows[i].state);
            }
    }
    return wrong;
}
