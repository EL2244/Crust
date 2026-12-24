/* clock.c: how wide vector instructions change the clock and the speed of an Intel core.
 * No performance counters are needed: the core clock is read by timing dependent additions
 * against the time-stamp counter.  README.md describes the experiments. */
#ifndef __x86_64__
#error "these experiments are about x86-64 vector units"
#endif
#define _GNU_SOURCE
#include <dlfcn.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>
#include <time.h>
#include <unistd.h>
#include "adapter.h"
#include "streams.h"
#define N_STREAMS (int)(sizeof streams / sizeof *streams)

static double tsc_ghz, overhead, full, window_best; /* full: ticks of the chain at the full clock */
static uint64_t buf[512] __attribute__((aligned(4096))), seed;

static inline uint64_t now(void)
{
    uint32_t lo, hi;
    __asm__ volatile("lfence; rdtsc; lfence" : "=a"(lo), "=d"(hi)::"memory");
    return (uint64_t)hi << 32 | lo;
}
static double ticks(double us) { return us * 1000 * tsc_ghz; }
static double micros(double t) { return t / tsc_ghz / 1000; }
static uint64_t rnd(void)
{
    uint64_t z = seed += 0x9e3779b97f4a7c15; /* SplitMix64 */
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
/* Ticks from a to b.  A coarse step of the counter is spread out, so that medians fall between its multiples. */
static double coarse;
static double span(uint64_t a, uint64_t b) { return b - a - overhead + (coarse ? coarse * ((rnd() >> 11) * 0x1p-53 - 0.5) : 0); }
/* 80 n dependent additions: 80 n core cycles. */
static __attribute__((noinline)) void chain(uint64_t n)
{
    uint64_t a = 1, b = 3;
    __asm__ volatile(".p2align 6; 1: .rept 80; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : "r"(b));
}
/* Slower when the other hardware thread is awake, which halves the reorder buffer. */
static __attribute__((noinline)) void window(uint64_t n)
{
    double x = 1.2345e200, t;
    __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr;"
                     ".rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x));
}
static int CHAIN_N = 25; /* 2000 cycles; longer where the time-stamp counter moves in coarse steps */
#define ALONE 1.12 /* the window probe within 12% of its best reading */
static int any_core; /* NO_WINDOW=1: the core is known to be ours (no second thread), the window probe is ignored */
struct probe { float clock, alone; }; /* share of the full clock; 1 if the core is ours alone */
static struct probe probe(void)
{
    uint64_t a = now();
    chain(CHAIN_N);
    uint64_t b = now();
    window(8);
    uint64_t c = now();
    double t = span(a, b);
    double w = (double)(c - b) / (b - a) / window_best;
    return (struct probe){full / t, any_core || (w < ALONE && w > 1 / ALONE)};
}
static void one(int bits) /* a single addition of that width */
{
    if (bits == 256) __asm__ volatile("vpaddq %%ymm14, %%ymm14, %%ymm15; vzeroupper" ::: "xmm15");
    /* The fence keeps the 512-bit addition off mispredicted paths, where it would lower the clock as well. */
    if (bits == 512) __asm__ volatile("lfence; nop; nop; nop; nop; vpaddq %%zmm14, %%zmm14, %%zmm15; vzeroupper" ::: "xmm15");
}
/* A return whose prediction is always wrong: the 512-bit addition behind the call is never retired. */
static __attribute__((noinline)) void skipped(void)
{
    __asm__ volatile("sub $128, %%rsp; call 1f; vpaddq %%zmm14, %%zmm14, %%zmm15; ud2;"
                     "1: lea 2f(%%rip), %%rax; mov %%rax, (%%rsp); clflush (%%rsp); mfence; ret; 2: add $128, %%rsp" ::: "rax", "memory");
}
static int awake_bits = 256;
static double level = 1; /* the clock that an experiment starts from */
/* Scalar work for that long; one wide addition every "period" microseconds, if not 0. */
static void idle(double us, double period)
{
    uint64_t t0 = now(), next = t0 + ticks(period), t;
    while ((t = now()) - t0 < ticks(us)) {
        if (period && t >= next) one(awake_bits), next = t + ticks(period);
        chain(4);
    }
}
static int cmp(const void *a, const void *b) { float x = *(const float *)a, y = *(const float *)b; return (x > y) - (x < y); }
static float quantile(float *v, int n, double q) { qsort(v, n, sizeof *v, cmp); return n ? v[(int)(q * (n - 1) + 0.5)] : 0; }

static void calibrate(void)
{
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC_RAW, &a);
    uint64_t t0 = now();
    double ns;
    do clock_gettime(CLOCK_MONOTONIC_RAW, &b), ns = (b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec);
    while (ns < 50e6);
    tsc_ghz = (now() - t0) / ns;
    static float seen[20000];
    float step = 1; /* intervals of many lengths: the widest gap between their readings is the step of the counter */
    for (int i = 0; i < 20000; i++) { uint64_t a = now(); for (volatile int n = i % 97; n > 0; n--); seen[i] = now() - a; }
    quantile(seen, 20000, 0);
    for (int i = 5000; i < 10000; i++) step = seen[i + 1] - seen[i] > step ? seen[i + 1] - seen[i] : step;
    if (step > 8) coarse = step, CHAIN_N = 100; /* steps of 10 ns on AMD cores: 0.5% of the probe, not 2% */
    printf("# tsc_step: %.0f ticks\n# probe: %d cycles\n", step, 80 * CHAIN_N);
    enum { N = 200000 }; /* long enough to see the core alone and at its full clock */
    static float u[N], v[N], w[N], x[N];
    for (int i = 0; i < N; i++) {
        uint64_t a = now(); chain(CHAIN_N); uint64_t b = now(); window(8); uint64_t c = now(); chain(2 * CHAIN_N);
        v[i] = span(c, now()), u[i] = span(a, b), x[i] = w[i] = (c - b) / u[i];
    }
    int n = 0;
    memcpy(x, u, sizeof x);
    float quick = 1.02 * quantile(x, N, 0.1); /* a chain that was held up makes the ratio look small */
    for (int i = 0; i < N; i++) if (u[i] < quick) x[n++] = w[i];
    window_best = getenv("WINDOW") ? atof(getenv("WINDOW")) : quantile(x, n, 0.01); /* WINDOW: a known value, for busy machines */
    n = 0;
    for (int i = 0; i < N; i++)
        if (any_core || (w[i] < window_best * ALONE && w[i] > window_best / ALONE)) x[n] = 2 * u[i] - v[i], u[n++] = u[i]; /* what timing the chain costs: 2 t(n) - t(2n) */
    overhead = getenv("OVERHEAD") ? atof(getenv("OVERHEAD")) : quantile(x, n, 0.5), full = quantile(u, n, coarse ? 0.5 : 0.25) - overhead;
    if (getenv("FULL_GHZ")) full = 80.0 * CHAIN_N / atof(getenv("FULL_GHZ")) * tsc_ghz; /* known values, for busy machines */
    if (n < N / 100 || overhead < 0 || overhead > 200) /* two reads of the counter cost some tens of ticks */
        fprintf(stderr, "clock: calibration failed (overhead %.0f ticks, %d clean samples): the machine is too busy, see README.md\n", overhead, n), exit(1);
    printf("# overhead_ticks: %.0f\n", overhead);
    printf("# tsc_ghz: %.4f\n# full_clock_ghz: %.3f\n# window_best: %.3f\n", tsc_ghz, 80.0 * CHAIN_N / full * tsc_ghz, window_best);
}
static double full_cycles(double t) { return t * 80 * CHAIN_N / full; } /* time in cycles of the full clock */
static int have_avx2, have_512, have_ifma; /* found by trying: virtual machines may hide them from CPUID */
static sigjmp_buf refused;
static void on_ill(int sig) { siglongjmp(refused, sig); }
#define TRY(flag, code) if (!sigsetjmp(refused, 1)) { __asm__ volatile(code "; vzeroupper" ::: "xmm1", "rax", "rcx"); flag = 1; }
static void try_instructions(void)
{
    signal(SIGILL, on_ill);
    TRY(have_avx2, "vpaddq %%ymm0, %%ymm0, %%ymm1; vfmadd231pd %%xmm1, %%xmm1, %%xmm1; mulx %%rax, %%rax, %%rcx")
    TRY(have_512, "vpaddq %%zmm0, %%zmm0, %%zmm1")
    TRY(have_ifma, "vpmadd52luq %%xmm0, %%xmm0, %%xmm1")
    signal(SIGILL, SIG_DFL);
    if (!have_avx2) fputs("clock: this processor lacks AVX2, FMA or BMI2\n", stderr), exit(1);
    printf("# avx512: %d\n# ifma: %d\n", have_512, have_ifma);
}
/* Where a cycle counter exists, it checks that the chain takes the cycles that are assumed of it. */
static void check_chain(void)
{
    struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE, .size = sizeof attr, .config = PERF_COUNT_HW_CPU_CYCLES, .exclude_kernel = 1};
    uint64_t x, y;
    int fd = getenv("NO_PERF") ? -1 : syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
    if (fd < 0) { puts("# cycle counter: none"); return; }
    if (read(fd, &x, 8) == 8 && (chain(1000000), read(fd, &y, 8) == 8)) printf("# cycle counter: %.4f cycles per addition (1 is assumed)\n", (y - x) / 8e7);
    close(fd);
}
static int usable(const struct stream *s) { return (!s->ifma || have_ifma) && (s->bits < 512 || have_512); }
static const struct stream *find(const char *label)
{
    for (int i = 0; i < N_STREAMS; i++)
        if (!strcmp(streams[i].group, "level") && !strcmp(streams[i].label, label) && usable(&streams[i])) return &streams[i];
    return NULL;
}

/* Samples by case and time bin. */
#define CASES 160
#define BINS 260
#define CAP 400
static struct cell { float *clock, *rate; int n; } cells[CASES][BINS];
static void put(int c, int bin, float clock, float rate)
{
    struct cell *x = &cells[c][bin];
    if (bin < 0 || bin >= BINS || !x->clock || x->n == CAP * 4) return;
    x->clock[x->n] = clock, x->rate[x->n++] = rate;
}
static void reserve(int cases, int bins)
{
    for (int c = 0; c < cases; c++)
        for (int b = 0; b < bins; b++) {
            cells[c][b].clock = malloc(CAP * 4 * 4), cells[c][b].rate = malloc(CAP * 4 * 4);
            memset(cells[c][b].clock, 0, CAP * 16), memset(cells[c][b].rate, 0, CAP * 16);
        }
}
static double share_below(const float *v, int n, double x) { int k = 0; for (int i = 0; i < n; i++) k += v[i] < x; return n ? (double)k / n : 0; }
static int ready(void) { struct probe p = probe(); return p.alone && p.clock > 0.985 * level && p.clock < 1.015 * level; }

static double alone_share = 0.8; /* a trial counts if so many of its probes found the core alone; the others are left out */
#define SLICES 8192
static struct { float t, clock, rate, alone; } log_[SLICES];

/* levels: 5 ms of scalar work, a stream for 3 ms in slices, 3 ms of scalar work. */
static void levels(double seconds)
{
    int id[CASES], n = 0;
    for (int i = 0; i < N_STREAMS; i++) if (!strcmp(streams[i].group, getenv("GROUP") ? getenv("GROUP") : "level") && usable(&streams[i])) id[n++] = i;
    reserve(n, 240);
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6);) {
        int c = rnd() % n, k = 0, alone = 0;
        const struct stream *s = &streams[id[c]];
        idle(5000, 0);
        if (!ready()) continue;
        uint64_t t0 = now(), t;
        while ((t = now()) - t0 < ticks(6000) && k < SLICES) {
            int on = t - t0 < ticks(3000);
            if (on) s->run(200, buf); else chain(200);
            uint64_t e = now();
            struct probe p = probe();
            log_[k].t = micros(t - t0), log_[k].clock = p.clock, log_[k].alone = p.alone, alone += p.alone;
            log_[k++].rate = on ? 96 * 200 / full_cycles(span(t, e)) : 0;
        }
        if (alone < alone_share * k) continue;
        for (int i = 0; i < k; i++) if (log_[i].alone) put(c, log_[i].t / 25, log_[i].clock, log_[i].rate);
    }
    puts("stream,bits,share,t_us,n,clock_q1,clock,clock_q3,rate_q1,rate,rate_q3");
    for (int c = 0; c < n; c++)
        for (int b = 0; b < 240; b++) {
            struct cell *x = &cells[c][b];
            printf("%s,%d,%.3f,%d,%d,%.4f,%.4f,%.4f,%.3f,%.3f,%.3f\n", getenv("GROUP") ? streams[id[c]].label : strchr(streams[id[c]].label, ' ') + 1, streams[id[c]].bits,
                   streams[id[c]].per_loop / 96.0, 25 * b, x->n, quantile(x->clock, x->n, .25), quantile(x->clock, x->n, .5), quantile(x->clock, x->n, .75),
                   quantile(x->rate, x->n, .25), quantile(x->rate, x->n, .5), quantile(x->rate, x->n, .75));
        }
}

/* One burst of 19,200 multiplications, in cycles of the full clock. */
static double burst(const struct stream *s) { uint64_t t = now(); s->run(200, buf); return full_cycles(span(t, now())); }
static void report(const char *head, int c, int b)
{
    struct cell *x = &cells[c][b];
    printf("%s,%d,%.0f,%.0f,%.0f,%.0f,%.0f,%.3f\n", head, x->n, quantile(x->rate, x->n, .1), quantile(x->rate, x->n, .25), quantile(x->rate, x->n, .5),
           quantile(x->rate, x->n, .75), quantile(x->rate, x->n, .9), 1 - share_below(x->rate, x->n, 20000));
}
/* wake: how long a burst takes after a pause, with the unit kept awake, or woken ahead. */
static void wake(double seconds)
{
    static const char *const kinds[] = {"1 xmul", "1 ymul", "1 zmul", "1 xmadd", "1 ymadd", "1 zmadd", "0.25 ymul"};
    static const double pause[] = {10, 30, 100, 200, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 1000, 1500, 2000, 3000, 5000};
    static const double period[] = {100, 300, 400, 500, 550, 600, 625, 650, 675, 700, 750, 800, 1000, 1500};
    static const double lead[] = {0, 10, 25, 50, 75, 100, 150, 200, 250, 300, 400, 500, 600, 650, 700, 800, 1000};
    enum { K = 7, P = 20, Q = 14, L = 17 };
    reserve(K + 4, P);
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6);) {
        int c = rnd() % (K + 4), b;
        const struct stream *s = find(c < K ? kinds[c] : c == K + 2 || c == K + 3 ? "1 zmul" : "1 ymul");
        if (!s) continue;
        if (c < K) { /* the same burst seven times over 0.6 ms, then the pause */
            b = rnd() % P;
            idle(1500, 0);
            for (int i = 0; i < 6; i++) s->run(200, buf), idle(100, 0);
            s->run(200, buf);
            idle(pause[b], 0);
        } else if (c == K) { /* kept awake through 3 ms */
            b = rnd() % Q;
            for (int i = 0; i < 6; i++) s->run(200, buf), idle(100, 0);
            idle(3000, period[b]);
        } else { /* woken ahead by one instruction: 256 for 256, 512 for 512, 256 for 512 */
            b = rnd() % L;
            idle(3000, 0);
            if (lead[b]) one(c == K + 2 ? 512 : 256), idle(lead[b], 0);
        }
        struct probe p = probe();
        double t = burst(s);
        struct probe q = probe();
        if (p.alone && q.alone) put(c, b, p.clock, t);
    }
    puts("experiment,burst,us,n,p10,q1,median,q3,p90,share_over_20000");
    char h[99];
    for (int c = 0; c < K; c++) for (int b = 0; b < P && find(kinds[c]); b++) sprintf(h, "pause,%s,%g", kinds[c], pause[b]), report(h, c, b);
    for (int b = 0; b < Q; b++) sprintf(h, "keep-awake period,1 ymul,%g", period[b]), report(h, K, b);
    for (int b = 0; b < L; b++) sprintf(h, "woken ahead by 256 bits,1 ymul,%g", lead[b]), report(h, K + 1, b);
    for (int b = 0; b < L; b++) sprintf(h, "woken ahead by 512 bits,1 zmul,%g", lead[b]), report(h, K + 2, b);
    for (int b = 0; b < L; b++) sprintf(h, "woken ahead by 256 bits,1 zmul,%g", lead[b]), report(h, K + 3, b);
}

/* trace: the clock before and after one burst or one library call. */
static struct action { char name[99]; const struct stream *s; int loops, bits; const struct bench_op *op; void *state; } acts[CASES / 2];
static struct bench_input pool[64][16];
static int load(char *spec, int n, int lib)
{
    char *arg = strchr(spec, ':');
    if (arg) *arg++ = 0;
    void *h = dlopen(spec, RTLD_NOW | RTLD_LOCAL);
    const struct bench_lib *(*open)(const char *) = h ? (const struct bench_lib *(*)(const char *))dlsym(h, "bench_open") : NULL;
    const struct bench_lib *api = open ? open(arg ? arg : "") : NULL;
    for (int curve = 0; api && curve < 2; curve++) {
        const struct bench_op *base = NULL, *mul = NULL;
        for (size_t i = 0; i < api->n_ops; i++) {
            const struct bench_op *op = &api->ops[i];
            if (strcmp(op->curve, curve ? "P-521" : "P-384") || op->batch != 1) continue;
            if (!base && !strcmp(op->name, "mul_base")) base = op;
            if (!mul && !strcmp(op->name, "mul")) mul = op;
        }
        if (!base || !mul) continue;
        struct bench_input *in = pool[2 * lib + curve];
        for (int i = 0; i < 16; i++) {
            in[i].len = curve ? 66 : 48;
            for (size_t j = 1; j < in[i].len; j++) in[i].k[j] = in[i].d[j] = rnd();
        }
        void *st = base->prepare(base, in, 16);
        for (int i = 0; i < 16; i++) base->run(st, i), base->result(st, 0, in[i].P), memcpy(in[i].Q, in[i].P, sizeof in[i].P);
        const struct bench_op *two[] = {base, mul};
        for (int j = 0; j < 2; j++, n++) {
            acts[n].op = two[j], acts[n].state = two[j]->prepare(two[j], in, 16);
            sprintf(acts[n].name, "%s %s %s", api->name, two[j]->curve, two[j]->name);
        }
    }
    return n;
}
static void trace(double seconds, int argc, char **argv)
{
    int n = 0;
    static const struct { const char *label; int loops; } syn[] = {{"1 sadd", 1000}, {"1 xmul", 1000}, {"1 ymul", 1000}, {"1 zmul", 1000},
        {"1 yfma", 1000}, {"1 ymadd", 1000}, {"1 zmadd", 1000}, {"1 zadd", 1000}, {"1 ymul", 100}, {"1 zmul", 100}};
    if (!argc) {
        for (size_t i = 0; i < sizeof syn / sizeof *syn; i++)
            if (find(syn[i].label)) acts[n].s = find(syn[i].label), acts[n].loops = syn[i].loops, sprintf(acts[n++].name, "%d x %s", 96 * syn[i].loops, syn[i].label + 2);
        acts[n].bits = 256, strcpy(acts[n++].name, "one 256-bit addition");
        if (have_512) acts[n].bits = 512, strcpy(acts[n++].name, "one 512-bit addition");
        acts[n].bits = 1, strcpy(acts[n++].name, "nothing");
        if (have_512) acts[n].bits = -1, strcpy(acts[n++].name, "512-bit addition on a mispredicted path");
    }
    for (int i = 0; i < argc; i++) n = load(argv[i], n, i);
    if (!n) fputs("clock: no adapter could be loaded\n", stderr), exit(1);
    reserve(2 * n, BINS);
    double longer = getenv("LONGER") ? atof(getenv("LONGER")) : 1; /* stretches the trial, for steps that last longer */
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6);) {
        int c = rnd() % n, awake = rnd() & 1, k = 0, alone = 0;
        double period = awake ? 40 : 0;
        struct action *a = &acts[c];
        if (a->op) a->op->run(a->state, rnd() % 16); /* caches warm */
        idle(3500 * longer, period);
        if (!ready()) continue;
        uint64_t t0 = now(), t, next;
        if (a->op) a->op->run(a->state, rnd() % 16); else if (a->s) a->s->run(a->loops, buf); else if (a->bits < 0) skipped(); else one(a->bits);
        uint64_t t1 = now();
        __asm__ volatile("vzeroupper");
        for (next = t1; (t = now()) - t0 < ticks(3200 * longer) && k < SLICES;) {
            if (awake && t >= next) one(256), next = t + ticks(period);
            struct probe p = probe();
            log_[k].t = micros(t - t0), log_[k].alone = p.alone, log_[k++].clock = p.clock, alone += p.alone;
            chain(80);
        }
        if (alone < alone_share * k) continue;
        double lost = 0; /* cycles that scalar work behind the action loses */
        for (int i = 0; i + 1 < k; i++) {
            if (log_[i].alone) put(2 * c + awake, log_[i].t / 12.5 / longer, log_[i].clock, 0);
            if (log_[i].clock > 0.6 && log_[i].clock < 0.975) lost += (1 - log_[i].clock) * full_cycles(ticks(log_[i + 1].t - log_[i].t));
        }
        put(2 * c + awake, BINS - 1, lost, full_cycles(span(t0, t1)));
    }
    puts("action,kept_awake,t_us,n,clock_q1,clock,clock_q3,share_low,share_lowest");
    for (int c = 0; c < 2 * n; c++)
        for (int b = 0; b < 256; b++) {
            struct cell *x = &cells[c][b];
            if (x->n) printf("%s,%d,%g,%d,%.4f,%.4f,%.4f,%.3f,%.3f\n", acts[c / 2].name, c & 1, 12.5 * longer * b, x->n, quantile(x->clock, x->n, .25), quantile(x->clock, x->n, .5),
                             quantile(x->clock, x->n, .75), share_below(x->clock, x->n, 0.97), share_below(x->clock, x->n, 0.82));
        }
    for (int c = 0; c < 2 * n; c++) {
        struct cell *x = &cells[c][BINS - 1];
        double m = 0;
        for (int i = 0; i < x->n; i++) m += x->clock[i] / x->n;
        printf("#sum,%s,%d,%d,%.0f,%.0f,%.0f,%.0f,%.0f\n", acts[c / 2].name, c & 1, x->n, quantile(x->rate, x->n, .25), quantile(x->rate, x->n, .5),
               quantile(x->rate, x->n, .75), quantile(x->clock, x->n, .5), m);
    }
}

/* rule: does one burst of about 17 microseconds of a mixture lower the clock? */
static void rule(double seconds, const char *group, double from, double to)
{
    int id[CASES], n = 0, all = 0;
    for (int i = 0; i < N_STREAMS; i++) if (!strcmp(streams[i].group, group) && (all++, usable(&streams[i]))) id[n++] = i;
    if (n < all) fprintf(stderr, "clock: %s: %d of %d mixtures need AVX-512 or IFMA, which this processor lacks; left out\n", group, all - n, all);
    if (!n) return;
    reserve(n + 1, 1);
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6);) {
        int c = rnd() % (n + 1), k = 0, low = 0, alone = 0, calm = 0;
        for (uint64_t t0 = now(); calm < 10 && now() - t0 < ticks(5000);) /* 300 us at the full clock, unit awake */
            one(awake_bits), idle(30, 0), calm = ready() ? calm + 1 : 0;
        if (calm < 10) continue;
        uint64_t t0 = now(), t;
        if (c < n) streams[id[c]].run(1800, buf); else chain(720);
        double cycles = full_cycles(span(t0, now())) / 1800;
        idle(from, 40);
        while ((t = now()) - t0 < ticks(to)) {
            struct probe p = probe();
            k++, alone += p.alone, low += p.clock < 0.97 * level && p.clock > 0.6;
            one(awake_bits), chain(400);
        }
        if (k && alone >= 0.9 * k) put(c, 0, 2 * low > k, cycles);
        idle(300, 40);
    }
    puts("mixture,counts,n,cycles_per_loop_q1,cycles_per_loop,share_stepped,n_fast,share_stepped_fast");
    for (int c = 0; c <= n; c++) {
        struct cell *x = &cells[c][0];
        static float r[CAP * 4];
        memcpy(r, x->rate, sizeof r);
        double q1 = quantile(r, x->n, .25), med = quantile(r, x->n, .5);
        int fast = 0, hit = 0, all = 0;
        for (int i = 0; i < x->n; i++) all += x->clock[i] > 0, fast += x->rate[i] <= q1 * 1.01, hit += x->rate[i] <= q1 * 1.01 && x->clock[i] > 0;
        printf("%s,%s,%d,%.2f,%.2f,%.3f,%d,%.3f\n", c < n ? streams[id[c]].label : "nothing", c < n ? streams[id[c]].counts : "", x->n, q1, med,
               x->n ? (double)all / x->n : 0, fast, fast ? (double)hit / fast : 0);
    }
}

int main(int argc, char **argv)
{
    static const char *const names[] = {"levels", "wake", "trace", "rule5", "fine5", "deep5", "rule4", "deep4", "dirty"};
    int known = 0;
    for (int i = 0; argc > 3 && i < 9; i++) known |= !strcmp(argv[1], names[i]);
    if (!known) return fputs("usage: clock levels|wake|trace|rule5|fine5|deep5|rule4|deep4|dirty CORE SECONDS [adapter.so[:arg]...]\n", stderr), 1;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(atoi(argv[2]), &set);
    if (sched_setaffinity(0, sizeof set, &set)) return fprintf(stderr, "clock: cannot run on core %s\n", argv[2]), 1;
    try_instructions();
    check_chain();
    seed = now();
    for (int i = 0; i < 128; i++) buf[i] = rnd();
    for (int i = 128; i < 256; i++) { double d = 1e-9 * (1 + rnd() % 1000 / 1000.0); memcpy(&buf[i], &d, 8); }
    any_core = getenv("NO_WINDOW") != NULL;
    if (getenv("ALONE_SHARE")) alone_share = atof(getenv("ALONE_SHARE"));
    calibrate();
    double s = atof(argv[3]);
    if (!strcmp(argv[1], "levels")) levels(s);
    if (!strcmp(argv[1], "wake")) wake(s);
    if (!strcmp(argv[1], "trace")) trace(s, argc - 4, argv + 4);
    if (!strcmp(argv[1], "rule5")) rule(s, "rule5", 250, 800);
    if (!strcmp(argv[1], "rule4")) rule(s, "rule4", 80, 550);
    if (!strcmp(argv[1], "fine5")) rule(s, "fine5", 250, 800);
    if (!strcmp(argv[1], "dirty")) rule(s, "dirty", 80, 550);
    if (!strncmp(argv[1], "deep", 4) && !have_512) fprintf(stderr, "clock: %s needs AVX-512, which this processor lacks; left out\n", argv[1]);
    if (!strncmp(argv[1], "deep", 4) && have_512) { /* from the level of light 512-bit code to the lowest */
        static float v[2000];
        int n = 0;
        awake_bits = 512;
        for (int i = 0; i < 2000; i++) { idle(100, 40); struct probe p = probe(); if (p.alone) v[n++] = p.clock; }
        level = quantile(v, n, 0.5);
        printf("# level of light 512-bit code: %.3f\n", level);
        rule(s, argv[1], argv[1][4] == '5' ? 250 : 80, argv[1][4] == '5' ? 650 : 550);
    }
    return 0;
}
