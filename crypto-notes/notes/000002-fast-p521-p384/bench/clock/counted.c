/* counted.c: the experiments of clock.c that counters make sharper, and those that need several threads.
 * It reads core cycles and fixed-rate cycles in user mode (perf, rdpmc), and any further events named in EVENTS.
 * Without counters only "hold", "start" and "together" run.  README.md describes the experiments. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <linux/perf_event.h>
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include <x86intrin.h>
#include "adapter.h"
#include "streams.h"
#define N_STREAMS (int)(sizeof streams / sizeof *streams)

static double tsc_ghz, ref_per_tick;
static __thread uint64_t buf[512] __attribute__((aligned(4096))), seed;
static inline uint64_t now(void)
{
    uint32_t lo, hi;
    __asm__ volatile("lfence; rdtsc; lfence" : "=a"(lo), "=d"(hi)::"memory");
    return (uint64_t)hi << 32 | lo;
}
static double ticks(double us) { return us * 1000 * tsc_ghz; }
static uint64_t rnd(void)
{
    uint64_t z = seed += 0x9e3779b97f4a7c15; /* SplitMix64 */
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
static __attribute__((noinline)) void chain(uint64_t n) /* 80 n cycles */
{
    uint64_t a = 1, b = 3;
    __asm__ volatile(".p2align 6; 1: .rept 80; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : "r"(b));
}
static __attribute__((noinline)) void window(uint64_t n) /* slower when the other hardware thread is awake */
{
    double x = 1.2345e200, t;
    __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr;"
                     ".rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x));
}
static void idle(double us) { for (uint64_t t0 = now(); now() - t0 < ticks(us);) chain(4); }
static void pin(int core)
{
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(core, &set);
    if (sched_setaffinity(0, sizeof set, &set)) fprintf(stderr, "counted: cannot run on core %d\n", core), exit(1);
}
static void fill(void)
{
    seed = now();
    for (int i = 0; i < 128; i++) buf[i] = rnd();
    for (int i = 128; i < 256; i++) { double d = 1e-9 * (1 + rnd() % 1000 / 1000.0); memcpy(&buf[i], &d, 8); }
}
static int cmp(const void *a, const void *b) { float x = *(const float *)a, y = *(const float *)b; return (x > y) - (x < y); }
static float quantile(float *v, int n, double q) { qsort(v, n, sizeof *v, cmp); return n ? v[(int)(q * (n - 1) + 0.5)] : 0; }

/* ---- counters: 0 core cycles, 1 fixed-rate cycles, 2 interrupts taken (first of EVENTS), 3.. the rest ---- */
#define MAX_EV 10
static int n_ev;
static char *ev_name[MAX_EV] = {"cycles", "ref"};
static __thread volatile struct perf_event_mmap_page *page[MAX_EV];
static void open_counters(void)
{
    for (int i = 0; i < n_ev; i++) {
        struct perf_event_attr attr = {.type = i < 2 ? PERF_TYPE_HARDWARE : PERF_TYPE_RAW, .size = sizeof attr, .exclude_kernel = 1, .exclude_hv = 1, .pinned = 1,
            .config = i == 0 ? PERF_COUNT_HW_CPU_CYCLES : i == 1 ? PERF_COUNT_HW_REF_CPU_CYCLES : strtoull(ev_name[i], NULL, 16)};
        int fd = syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
        void *p = fd < 0 ? MAP_FAILED : mmap(NULL, 4096, PROT_READ, MAP_SHARED, fd, 0);
        if (p == MAP_FAILED || !((struct perf_event_mmap_page *)p)->cap_user_rdpmc || !((struct perf_event_mmap_page *)p)->index)
            fprintf(stderr, "counted: cannot read event %s\n", ev_name[i]), exit(1);
        page[i] = p;
    }
}
struct mark { uint64_t t, ev[MAX_EV]; };
static inline void mark(struct mark *m)
{
    m->t = now();
    for (int i = 0; i < n_ev; i++) {
        uint32_t lock;
        do {
            lock = page[i]->lock;
            uint32_t shift = 64 - page[i]->pmc_width;
            m->ev[i] = page[i]->offset + ((int64_t)(__rdpmc(page[i]->index - 1) << shift) >> shift);
        } while (lock != page[i]->lock);
    }
    _mm_lfence();
}
struct span { double t, ev[MAX_EV]; };
static inline void add(struct span *s, const struct mark *a, const struct mark *b)
{
    s->t += b->t - a->t;
    for (int i = 0; i < n_ev; i++) s->ev[i] += b->ev[i] - a->ev[i];
}
static double ghz(const struct span *s) { return s->ev[0] / s->ev[1] * ref_per_tick * tsc_ghz; }
static double window_alone, mark_cost; /* cycles */
static int alone(void) /* needs counters */
{
    struct mark a, b;
    if (!window_alone) return 1;
    for (int i = 0; i < 2; i++) { /* a parked sibling that turns over holds up one reading, not two */
        window(1), mark(&a), window(8), mark(&b);
        if (b.ev[0] - a.ev[0] < 1.12 * window_alone) return 1;
    }
    return 0;
}
static void calibrate(void)
{
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC_RAW, &a);
    uint64_t t0 = now();
    double ns;
    do clock_gettime(CLOCK_MONOTONIC_RAW, &b), ns = (b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec);
    while (ns < 50e6);
    tsc_ghz = (now() - t0) / ns;
    printf("# tsc_ghz: %.4f\n", tsc_ghz);
    if (!n_ev) return;
    enum { N = 4000 };
    static float u[N], v[N], w[N];
    for (int i = 0; i < N; i++) {
        struct mark x, y, z;
        mark(&x), chain(2000), mark(&y), u[i] = (double)(y.ev[1] - x.ev[1]) / (y.t - x.t);
        window(1), mark(&x), window(8), mark(&y), mark(&z), v[i] = y.ev[0] - x.ev[0], w[i] = z.ev[0] - y.ev[0];
    }
    ref_per_tick = quantile(u, N, 0.6), mark_cost = quantile(w, N, 0.5);
    window_alone = getenv("NO_WINDOW") ? 0 : quantile(v, N, 0.02);
    printf("# ref_per_tick: %.5f (quartiles %.5f, %.5f)\n# window_alone: %.0f cycles\n# mark_cost: %.0f cycles\n", ref_per_tick, u[N / 4], u[3 * N / 4], window_alone, mark_cost);
}

/* ---- what can be run: a stream, or a call of a library ---- */
static int have_512, have_ifma;
static sigjmp_buf refused;
static void on_ill(int sig) { siglongjmp(refused, sig); }
#define TRY(flag, code) if (!sigsetjmp(refused, 1)) { __asm__ volatile(code "; vzeroupper" ::: "xmm1"); flag = 1; }
#define CASES 400
static struct action { char name[160]; void (*f)(void); const struct stream *s; const struct bench_op *op; const struct bench_input *in; void *state[64]; } acts[CASES];
static int n_acts;
static int listed(const char *list, const char *word)
{
    size_t n = strlen(word);
    for (const char *p = list; p; p = strchr(p, ',') ? strchr(p, ',') + 1 : NULL)
        if (!strncmp(p, word, n) && (p[n] == ',' || !p[n])) return 1;
    return !list;
}
static void take_streams(const char *group)
{
    for (int i = 0; i < N_STREAMS; i++)
        if (!strcmp(streams[i].group, group) && (!streams[i].ifma || have_ifma) && (streams[i].bits < 512 || have_512) && listed(getenv("ONLY"), streams[i].label))
            acts[n_acts].s = &streams[i], strcpy(acts[n_acts++].name, streams[i].label);
}
/* group "single": one wide instruction, run or only on a mispredicted path (behind a call whose return goes elsewhere) */
#define SINGLE(name, code) static __attribute__((noinline)) void name(void) { __asm__ volatile("lfence; nop; nop; nop; nop;" code "; vzeroupper" ::: "xmm15"); }
#define SKIPPED(name, code) static __attribute__((noinline)) void name(void) { __asm__ volatile("lfence; sub $128, %%rsp; call 1f;" code "; ud2;" \
    "1: lea 2f(%%rip), %%rax; mov %%rax, (%%rsp); clflush (%%rsp); mfence; ret; 2: add $128, %%rsp" ::: "rax", "memory"); }
SINGLE(add256, "vpaddq %%ymm14, %%ymm14, %%ymm15") SINGLE(mul256, "vpmuludq %%ymm14, %%ymm14, %%ymm15")
SINGLE(add512, "vpaddq %%zmm14, %%zmm14, %%zmm15") SINGLE(mul512, "vpmuludq %%zmm14, %%zmm14, %%zmm15")
SKIPPED(no_nop, "nop") SKIPPED(no_mul256, "vpmuludq %%ymm14, %%ymm14, %%ymm15")
SKIPPED(no_add512, "vpaddq %%zmm14, %%zmm14, %%zmm15") SKIPPED(no_mul512, "vpmuludq %%zmm14, %%zmm14, %%zmm15")
static void take_singles(void)
{
    static const struct { const char *name; void (*f)(void); int wide; } all[] = {{"one 256-bit addition", add256, 0}, {"one 256-bit multiplication", mul256, 0},
        {"one 512-bit addition", add512, 1}, {"one 512-bit multiplication", mul512, 1}, {"mispredicted: no-op", no_nop, 0}, {"mispredicted: 256-bit multiplication", no_mul256, 0},
        {"mispredicted: 512-bit addition", no_add512, 1}, {"mispredicted: 512-bit multiplication", no_mul512, 1}};
    for (int i = 0; i < 8; i++) if (have_512 || !all[i].wide) acts[n_acts].f = all[i].f, strcpy(acts[n_acts++].name, all[i].name);
}
static void load(char *spec) /* the operations named in OPS */
{
    char *arg = strchr(spec, ':');
    if (arg) *arg++ = 0;
    void *h = dlopen(spec, RTLD_NOW | RTLD_LOCAL);
    const struct bench_lib *(*open)(const char *) = h ? (const struct bench_lib *(*)(const char *))dlsym(h, "bench_open") : NULL;
    const struct bench_lib *api = open ? open(arg ? arg : "") : NULL;
    for (int curve = 0; api && curve < 2; curve++) {
        const struct bench_op *base = NULL;
        for (size_t i = 0; i < api->n_ops; i++)
            if (!strcmp(api->ops[i].curve, curve ? "P-521" : "P-384") && api->ops[i].batch == 1 && !base && !strcmp(api->ops[i].name, "mul_base")) base = &api->ops[i];
        if (!base) continue;
        struct bench_input *in = calloc(16, sizeof *in);
        for (int i = 0; i < 16; i++) {
            in[i].len = curve ? 66 : 48, in[i].digest_len = curve ? 64 : 48;
            for (size_t j = 1; j < in[i].len; j++) in[i].k[j] = in[i].d[j] = rnd();
        }
        void *st = base->prepare(base, in, 16);
        for (int i = 0; i < 16; i++) base->run(st, i), base->result(st, 0, in[i].P), memcpy(in[i].Q, in[i].P, sizeof in[i].P);
        for (size_t i = 0; i < api->n_ops; i++) {
            const struct bench_op *op = &api->ops[i];
            if (strcmp(op->curve, base->curve) || op->batch != 1 || !listed(getenv("OPS") ? getenv("OPS") : "mul_base,ecdh", op->name)) continue;
            struct action *a = &acts[n_acts++];
            a->op = op, a->in = in, a->state[0] = op->prepare(op, in, 16), a->state[1] = op->prepare(op, in, 16);
            sprintf(a->name, "%s %s %s", api->name, op->curve, op->name);
        }
    }
}
static inline void run(const struct action *a, int loops, int who)
{
    if (a->op) {
        a->op->run(a->state[who], rnd() % 16);
        __asm__ volatile("vzeroupper");
    } else if (a->f) a->f();
    else if (a->s) a->s->run(loops, buf);
    else chain(loops);
}
static void events_head(void) { for (int i = 3; i < n_ev; i++) printf(",%s", ev_name[i]); puts(""); }

/* line: scalar work, then the action for ON microseconds in slices (0: once), then scalar work; everything by time.
 * The clock is given relative to that of the last 2 ms before the action, trial by trial. */
static int room(int i, int n) {
    if (i >= n) fprintf(stderr, "more than %d cores or bins\n", n), exit(1);
    return i;
}
#define BINS 128
static struct cell { double n, clock, clock2, halted, ops; struct span s; } cells[CASES][BINS];
static void line(double seconds)
{
    double on = getenv("ON") ? atof(getenv("ON")) : 3000, before = getenv("BEFORE") ? atof(getenv("BEFORE")) : 5000, after = getenv("AFTER") ? atof(getenv("AFTER")) : 5000;
    int loops = getenv("LOOPS") ? atoi(getenv("LOOPS")) : 200, n_edge = 0, first_after;
    static double edge[BINS + 1], base[CASES], trials[CASES], lost[CASES], lost2[CASES], took[CASES];
    static float lost_v[CASES][2000], took_v[CASES][2000], late_v[CASES][2000], behind_v[CASES][2000];
    double least = getenv("LEAST_GHZ") ? atof(getenv("LEAST_GHZ")) : 0; /* where other cores move the clock: only trials that begin above this */
    #define EDGES(length) for (double t = 0; t < length; t += t < 30 ? 5 : t < 200 ? 10 : t < 500 ? 50 : t < 2000 ? 250 : 500) edge[room(n_edge++, BINS)] = t
    if (on) EDGES(on); else edge[n_edge++] = 0;
    first_after = n_edge;
    EDGES(after);
    strcpy(acts[n_acts++].name, "nothing");
    int tried = 0, shared_before = 0, taken = 0, shared_after = 0;
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6); tried++) {
        int c = rnd() % n_acts, ok = 1;
        struct action *a = &acts[c];
        static struct span s[BINS], lead;
        static double ops[BINS], halted[BINS];
        struct mark x, y, zero;
        memset(s, 0, sizeof s), memset(ops, 0, sizeof ops), memset(halted, 0, sizeof halted), memset(&lead, 0, sizeof lead);
        if (a->op) run(a, 0, 0); /* caches warm */
        idle(before - 2000), mark(&x), idle(2000), mark(&y), add(&lead, &x, &y);
        if (!alone() || ghz(&lead) < least) { shared_before++; continue; }
        mark(&x), zero = x;
        for (int phase = 0, b = 0; phase < 2; phase++) {
            int last = phase ? n_edge : first_after, slices = 0;
            for (b = phase ? first_after : 0; phase ? x.t - zero.t < ticks(after) : !slices || x.t - zero.t < ticks(on); slices++) {
                while (b + 1 < last && x.t - zero.t >= ticks(edge[b + 1])) b++;
                if (phase) chain(100); else run(a, loops, 0), ops[b] += a->s ? (double)a->s->per_loop * loops : 1;
                mark(&y), add(&s[b], &x, &y);
                if (y.ev[2] == x.ev[2]) halted[b] += (y.t - x.t) - (y.ev[1] - x.ev[1]) / ref_per_tick; /* time that passed, uncounted, without an interrupt */
                if (y.t - x.t > (y.ev[1] - x.ev[1]) / ref_per_tick + ticks(200)) ok = 0, taken++; /* another task had the core */
                x = y;
                if (phase && slices % 32 == 31 && !alone()) ok = 0, shared_after++;
                if (phase && slices % 32 == 31) mark(&x);
            }
            if (!phase) ok &= 1, zero = x;
        }
        if (!ok) continue;
        double f0 = lead.ev[0] / lead.ev[1], loss = 0, own = 0;
        for (int b = 0; b < n_edge; b++) {
            struct cell *z = &cells[c][b];
            if (!s[b].ev[1]) continue;
            double r = s[b].ev[0] / s[b].ev[1] / f0;
            z->n++, z->clock += r, z->clock2 += r * r, z->halted += halted[b], z->ops += ops[b], z->s.t += s[b].t;
            for (int i = 0; i < n_ev; i++) z->s.ev[i] += s[b].ev[i];
            if (b >= first_after) loss += s[b].ev[1] * f0 - s[b].ev[0] + halted[b] * ref_per_tick * f0;
            else own += (s[b].ev[1] + halted[b] * ref_per_tick) * f0;
        }
        struct span late = {0}, behind = {0}; /* the last quarter of the action; 0.1 to 0.5 ms after it */
        for (int b = 0; b < n_edge; b++)
            for (int i = 0; i < 2; i++)
                if (b < first_after && edge[b] >= 0.75 * on) late.ev[i] += s[b].ev[i];
                else if (b >= first_after && edge[b] >= 100 && edge[b] < 500) behind.ev[i] += s[b].ev[i];
        if (trials[c] < 2000) lost_v[c][(int)trials[c]] = loss, took_v[c][(int)trials[c]] = own, late_v[c][(int)trials[c]] = ghz(&late), behind_v[c][(int)trials[c]] = ghz(&behind);
        trials[c]++, base[c] += ghz(&lead), lost[c] += loss, lost2[c] += loss * loss, took[c] += own;
    }
    printf("# trials %d: shared or slow before %d, core taken %d, shared after %d\n", tried, shared_before, taken, shared_after);
    printf("action,phase,t_us,n,clock,error,ghz,per_cycle,halted_us,us");
    events_head();
    for (int c = 0; c < n_acts; c++)
        for (int b = 0; b < n_edge; b++) {
            struct cell *z = &cells[c][b];
            if (!z->n) continue;
            double m = z->clock / z->n, slices = acts[c].s ? z->ops / acts[c].s->per_loop / loops : z->ops;
            printf("%s,%s,%g,%.0f,%.4f,%.4f,%.3f,%.4g,%.3f,%.1f", acts[c].name, b < first_after ? "on" : "after", edge[b], z->n, m, sqrt(fmax(0, z->clock2 / z->n - m * m) / z->n), ghz(&z->s),
                   acts[c].op ? (z->ops ? z->s.ev[0] / z->ops - mark_cost : 0) : z->ops / (z->s.ev[0] - slices * mark_cost), z->halted / z->n / ticks(1), z->s.t / z->n / ticks(1));
            for (int i = 3; i < n_ev; i++) printf(",%.4f", z->s.ev[i] / z->s.ev[0]);
            puts("");
        }
    puts("#sum,action,n,ghz_before,own_mean,own_median,lost_mean,lost_error,lost_q1,lost_median,lost_q3,late_q1,late,late_q3,behind_q1,behind,behind_q3");
    for (int c = 0; c < n_acts; c++) {
        double n = trials[c], m = lost[c] / n;
        int k = n < 2000 ? n : 2000;
        if (n) printf("#sum,%s,%.0f,%.3f,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%.3f,%.3f,%.3f,%.3f,%.3f,%.3f\n", acts[c].name, n, base[c] / n, took[c] / n, quantile(took_v[c], k, .5), m, sqrt(fmax(0, lost2[c] / n - m * m) / n),
                      quantile(lost_v[c], k, .25), quantile(lost_v[c], k, .5), quantile(lost_v[c], k, .75), quantile(late_v[c], k, .25), quantile(late_v[c], k, .5),
                      quantile(late_v[c], k, .75), quantile(behind_v[c], k, .25), quantile(behind_v[c], k, .5), quantile(behind_v[c], k, .75));
    }
}

/* pause: core cycles and time of one action after a pause of scalar work; six times the same action go before. */
static void pauses(double seconds)
{
    static const double pause[] = {1, 3, 10, 30, 100, 200, 300, 400, 500, 600, 700, 800, 1000, 1500, 2000, 3000, 5000, 10000};
    enum { P = 18, CAP = 300 };
    static float cyc[64][P][CAP], tim[64][P][CAP], calm[64][P][CAP], hit[64][P][CAP]; /* by whether an interrupt came during the pause */
    static int n[64][P], n_calm[64][P], n_hit[64][P];
    int loops = getenv("LOOPS") ? atoi(getenv("LOOPS")) : 200;
    if (n_acts > 64) n_acts = 64;
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6);) {
        int c = rnd() % n_acts, b = rnd() % P;
        struct mark x, y, l0, l1, w;
        if (n[c][b] == CAP) continue;
        mark(&l0), idle(1500), mark(&l1);
        for (int i = 0; i < 6; i++) run(&acts[c], loops, 0), idle(100);
        int ok = alone();
        run(&acts[c], loops, 0), mark(&w), idle(pause[b]);
        mark(&x), run(&acts[c], loops, 0), mark(&y);
        if (!ok || !alone() || y.ev[2] != x.ev[2]) continue;
        double f0 = (double)(l1.ev[0] - l0.ev[0]) / (l1.ev[1] - l0.ev[1]) * ref_per_tick; /* the tail of the trial before may lower it */
        *(w.ev[2] == x.ev[2] ? &calm[c][b][n_calm[c][b]++] : &hit[c][b][n_hit[c][b]++]) = y.ev[0] - x.ev[0] - mark_cost;
        cyc[c][b][n[c][b]] = y.ev[0] - x.ev[0] - mark_cost, tim[c][b][n[c][b]++] = (y.t - x.t) * f0 - mark_cost;
    }
    puts("action,us,n,cycles_p10,cycles_q1,cycles,cycles_q3,cycles_p90,time_q1,time,time_q3,time_p90,n_calm,cycles_calm,n_interrupted,cycles_interrupted");
    for (int c = 0; c < n_acts; c++)
        for (int b = 0; b < P; b++) {
            int k = n[c][b];
            printf("%s,%g,%d,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%d,%.0f,%d,%.0f\n", acts[c].name, pause[b], k, quantile(cyc[c][b], k, .1), quantile(cyc[c][b], k, .25), quantile(cyc[c][b], k, .5),
                   quantile(cyc[c][b], k, .75), quantile(cyc[c][b], k, .9), quantile(tim[c][b], k, .25), quantile(tim[c][b], k, .5), quantile(tim[c][b], k, .75), quantile(tim[c][b], k, .9),
                   n_calm[c][b], quantile(calm[c][b], n_calm[c][b], .5), n_hit[c][b], quantile(hit[c][b], n_hit[c][b], .5));
        }
}

/* together: some cores (WORKERS) run the same random sequence of actions, each for PHASE microseconds, with scalar work between;
 * the others (the cores given) run scalar work throughout.  Clocks by action and time, of workers against the others. */
#define STEP_US 250
#define MAX_T 64
static struct thread { int core, worker; float *f, *rate; pthread_t id; } th[MAX_T];
static int n_th, n_steps, per_phase, *plan;
static uint64_t t_zero;
static void *together_thread(void *arg)
{
    struct thread *me = arg;
    struct mark x = {0}, y = {0};
    int who = me - th;
    pin(me->core), open_counters(), fill();
    while (now() < t_zero) chain(4);
    mark(&x);
    for (int k = 0; k < n_steps; k++) {
        int c = me->worker ? plan[k / per_phase] : -1;
        double ops = 0;
        uint64_t end = t_zero + ticks(STEP_US) * (k + 1);
        while (now() < end) if (c < 0) chain(20); else run(&acts[c], 50, who), ops++;
        mark(&y);
        if (!n_ev) { /* the clock by a probe at the end of the step */
            uint64_t a = now(), b = (chain(25), now()), d = (chain(75), now());
            double f = 4000 * tsc_ghz / ((double)(d - b) - (b - a));
            me->f[k] = f > 1 && f < 7 ? f : 0, y.ev[0] = x.ev[0] + (y.t - x.t) * (f > 1 ? f : 1) / tsc_ghz, y.ev[1] = 0;
        }
        double user = (y.ev[1] - x.ev[1]) / ref_per_tick / (y.t - x.t + 1);
        if (n_ev) me->f[k] = user > 0.9 ? (double)(y.ev[0] - x.ev[0]) / (y.ev[1] - x.ev[1]) * ref_per_tick * tsc_ghz : 0;
        me->rate[k] = c >= 0 ? ops * (acts[c].s ? 50 * acts[c].s->per_loop : acts[c].op ? 1e6 : 0) / (y.ev[0] - x.ev[0]) : 0; /* calls: per million cycles */
        x = y;
    }
    return NULL;
}
static void together(double seconds, char *cores)
{
    char *workers = getenv("WORKERS") ? strdup(getenv("WORKERS")) : NULL;
    for (char *p = strtok(cores, ","); p; p = strtok(NULL, ",")) th[room(n_th++, MAX_T)].core = atoi(p);
    int first_worker = n_th;
    for (char *p = workers ? strtok(workers, ",") : NULL; p; p = strtok(NULL, ",")) th[room(n_th, MAX_T)].worker = 1, th[n_th++].core = atoi(p);
    per_phase = (getenv("PHASE") ? atof(getenv("PHASE")) : 10000) / STEP_US, n_steps = seconds * 1e6 / STEP_US;
    strcpy(acts[n_acts++].name, "nothing");
    plan = malloc((n_steps / per_phase + 1) * sizeof *plan);
    for (int i = 0; i <= n_steps / per_phase; i++) plan[i] = i & 1 ? (int)(rnd() % n_acts) : -1;
    for (int i = 2; i < n_th; i++) /* each thread has its own objects */
        for (int c = 0; c < n_acts; c++) if (acts[c].op) acts[c].state[i] = acts[c].op->prepare(acts[c].op, acts[c].in, 16);
    t_zero = now() + ticks(600000);
    for (int i = 0; i < n_th; i++) {
        th[i].f = calloc(n_steps, 4), th[i].rate = calloc(n_steps, 4), memset(th[i].f, 1, n_steps * 4), memset(th[i].rate, 1, n_steps * 4);
        pthread_create(&th[i].id, NULL, together_thread, &th[i]);
    }
    for (int i = 0; i < n_th; i++) pthread_join(th[i].id, NULL);
    /* how the clocks move: spread of each, and of each ratio to the first core, in scalar phases */
    for (int i = 0; i < n_th; i++) {
        double n = 0, a = 0, a2 = 0, r = 0, r2 = 0;
        for (int k = 0; k < n_steps; k++)
            if (th[i].f[k] && th[0].f[k] && plan[k / per_phase] < 0 && k % per_phase >= per_phase / 2) { double q = th[i].f[k] / th[0].f[k]; n++, a += th[i].f[k], a2 += th[i].f[k] * th[i].f[k], r += q, r2 += q * q; }
        printf("# core %d%s: %.4f GHz, spread %.4f of it; over core %d: %.4f, spread %.4f; %.0f steps\n", th[i].core, th[i].worker ? " (worker)" : "", a / n, sqrt(a2 / n - a * a / n / n) / (a / n), th[0].core, r / n, sqrt(fmax(0, r2 / n - r * r / n / n)), n);
    }
    if (getenv("DUMP")) for (int k = 4000; k < 4000 + atoi(getenv("DUMP")) && k < n_steps; k++) { printf("# step %d", k); for (int i = 0; i < n_th; i++) printf(" %.3f", th[i].f[k]); puts(""); }
    /* the clock in the last four fifths of the action, against the mean of the last two fifths of the scalar phases before and after it */
    printf("#sum,action,n,rate,workers,error");
    for (int i = 0; i < first_worker; i++) printf(",core_%d,error", th[i].core);
    puts("");
    for (int c = 0; c < n_acts; c++) {
        double n = 0, rate = 0, s[MAX_T + 1] = {0}, s2[MAX_T + 1] = {0};
        for (int p = 1; (p + 2) * per_phase < n_steps; p += 2) {
            double v[MAX_T + 1] = {0}, rr = 0;
            int ok = plan[p] == c;
            for (int i = 0; ok && i < n_th; i++) {
                double f[3] = {0}, m[3] = {0};
                for (int j = 0; j < 3; j++)
                    for (int k = j == 1 ? per_phase / 5 : per_phase * 3 / 5; k < per_phase; k++) {
                        float x = th[i].f[(p + j - 1) * per_phase + k];
                        if (x) f[j] += x, m[j]++;
                        if (j == 1 && th[i].worker) rr += th[i].rate[p * per_phase + k] / (per_phase - per_phase / 5) / (n_th - first_worker);
                    }
                ok = m[0] > per_phase / 4 && m[1] > per_phase / 2 && m[2] > per_phase / 4;
                double r = f[1] / m[1] / (f[0] / m[0] + f[2] / m[2]) * 2;
                if (th[i].worker) v[0] += r / (n_th - first_worker); else v[1 + i] = r;
            }
            if (!ok) continue;
            n++, rate += rr;
            for (int i = 0; i <= first_worker; i++) s[i] += v[i], s2[i] += v[i] * v[i];
        }
        printf("#sum,%s,%.0f,%.4f", acts[c].name, n, rate / n);
        for (int i = 0; i <= first_worker; i++) printf(",%.5f,%.5f", s[i] / n, sqrt(fmax(0, s2[i] / n - s[i] * s[i] / n / n) / n));
        puts("");
    }
    /* each clock against its own in the last 2 ms before the action; then workers against the first core and against each other core */
    printf("action,t_us,n,workers,error,rate");
    for (int i = 0; i < first_worker; i++) printf(",over_%d,error,core_%d,error", th[i].core, th[i].core);
    puts("");
    int lead = 2000 / STEP_US;
    for (int c = 0; c < n_acts; c++)
        for (int b = 0; b < 2 * per_phase - lead;) {
            int width = b < 8 || (b >= per_phase && b < per_phase + 8) ? 1 : 4;
            if (b < per_phase && b + width > per_phase) width = per_phase - b;
            double n = 0, s[2 * MAX_T + 1] = {0}, s2[2 * MAX_T + 1] = {0}, rate = 0;
            for (int p = 1; (p + 2) * per_phase < n_steps; p += 2) {
                if (plan[p] != c) continue;
                double v[MAX_T], w = 0, rr = 0;
                int ok = 1;
                for (int i = 0; i < n_th; i++) {
                    double f0 = 0, f = 0;
                    for (int k = 1; k <= lead; k++) f0 += th[i].f[p * per_phase - k] / lead, ok &= th[i].f[p * per_phase - k] > 0;
                    for (int k = 0; k < width; k++) f += th[i].f[p * per_phase + b + k] / width, ok &= th[i].f[p * per_phase + b + k] > 0, rr += th[i].rate[p * per_phase + b + k] / width;
                    v[i] = f / f0;
                    if (th[i].worker) w += v[i] / (n_th - first_worker);
                }
                if (!ok) continue;
                n++, rate += rr / (n_th - first_worker), s[0] += w, s2[0] += w * w;
                for (int i = 0; i < first_worker; i++) s[1 + 2 * i] += w / v[i], s2[1 + 2 * i] += w * w / v[i] / v[i], s[2 + 2 * i] += v[i], s2[2 + 2 * i] += v[i] * v[i];
            }
            if (n) {
                #define ERR(j) sqrt(fmax(0, s2[j] / n - s[j] * s[j] / n / n) / n)
                printf("%s,%d,%.0f,%.5f,%.5f,%.3f", acts[c].name, b * STEP_US, n, s[0] / n, ERR(0), rate / n);
                for (int j = 1; j <= 2 * first_worker; j++) printf(",%.5f,%.5f", s[j] / n, ERR(j));
                puts("");
            }
            b += width;
        }
}

/* hold: the action at a steady rate, dependent additions between; how long the clock stays below that of scalar code after a call.
 * KEEP=1: a 256-bit addition every 128 probes keeps the wide unit active.
 * Needs no counter, but a fine time-stamp counter.  A stop of the core shorter than three probes (3 us) is not seen. */
static float probes[32768];
static __attribute__((noinline)) int probe_for(double us) /* ticks of one probe after the other */
{
    int n = 0, keep = !!getenv("KEEP");
    for (uint64_t zero = now(), b = zero, a; b - zero < ticks(us) && n < 32768; n++) {
        if (keep && n % 128 == 127) add256(), b = now();
        a = b, chain(50), b = now(), probes[n] = b - a;
    }
    return n;
}
static void hold(double seconds)
{
    enum { G = 20, CAP = 400 };
    static float held[32][G][CAP], low[32][G][CAP], took[32][G][CAP], lost[32][G][CAP], base[32][G][CAP];
    static int n[32][G];
    char *gaps = strdup(getenv("GAPS") ? getenv("GAPS") : "30,50,100,200,300,500,700,1000,1500,2000,3000,4000,5000,7000,10000,15000");
    double gap[G], least = getenv("LEAST_GHZ") ? atof(getenv("LEAST_GHZ")) : 0;
    int ng = 0, loops = getenv("LOOPS") ? atoi(getenv("LOOPS")) : 1000;
    for (char *p = strtok(gaps, ","); p && ng < G; p = strtok(NULL, ",")) gap[ng++] = atof(p);
    if (n_acts > 32) n_acts = 32;
    for (uint64_t start = now(); now() - start < ticks(seconds * 1e6);) {
        int c = rnd() % n_acts, g = rnd() % ng;
        if (n[c][g] >= CAP) continue;
        idle(12000);
        int m = probe_for(100);
        double full = quantile(probes, m, 0.3), ghz0 = 4000 * tsc_ghz / (full - 35); /* other cores move the clock of scalar code: each series has its own */
        if (ghz0 < least) continue;
        for (uint64_t first = now(), r = 0; r < 8 || now() - first < ticks(30000); r++) {
            uint64_t a = now();
            run(&acts[c], loops, 0);
            double call = now() - a, back = 0, sum = 0, level = 0, k = 0, t = 0;
            m = probe_for(gap[g]);
            int i = n[c][g];
            if (r < 4 || now() - first < ticks(15000) || i >= CAP || r % 2) continue; /* the sums below lengthen every other pause a little */
            for (int j = 0; j < m; t += probes[j++]) {
                float best = j < 2 ? 0 : probes[j] < probes[j - 1] ? probes[j] : probes[j - 1]; /* of three: interruptions only slow a probe */
                if (j >= 2 && probes[j - 2] < best) best = probes[j - 2];
                if (best * 0.985 > full && best * 0.7 < full) level += full / best, k++, sum += best - full, back = t + probes[j];
            }
            held[c][g][i] = back / ticks(1), low[c][g][i] = k > 2 ? level / k : 1, took[c][g][i] = call * ghz0 / tsc_ghz, lost[c][g][i] = sum * ghz0 / tsc_ghz, base[c][g][i] = ghz0, n[c][g]++;
        }
    }
    puts("action,gap_us,n,call_q1,call,call_q3,low_until_q1,low_until,low_until_q3,level,lost_q1,lost,lost_q3,ghz_before");
    for (int c = 0; c < n_acts; c++) for (int g = 0; g < ng; g++) {
        int k = n[c][g];
        printf("%s,%g,%d,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f,%.3f,%.0f,%.0f,%.0f,%.2f\n", acts[c].name, gap[g], k, quantile(took[c][g], k, .25), quantile(took[c][g], k, .5), quantile(took[c][g], k, .75),
               quantile(held[c][g], k, .25), quantile(held[c][g], k, .5), quantile(held[c][g], k, .75), quantile(low[c][g], k, .5), quantile(lost[c][g], k, .25), quantile(lost[c][g], k, .5), quantile(lost[c][g], k, .75), quantile(base[c][g], k, .5));
    }
}

/* start: a pause filled with some work, then the action again and again for ON microseconds; times and clock by time.  Needs no counter.
 * FILL names streams of group "level", or "chain" (dependent additions), "sleep"; GAPS the pauses in microseconds.
 * With REPEAT=n the pair of pause and action is made n times, and the last third counts: the steady state of a rate of calls (ON=0: one call).
 * SPAN=t sets n so that the repeats last about t microseconds.
 * With DENSE=t the action first runs for t microseconds without pauses, and all repeats count, by the time since then. */
static void start(double seconds)
{
    enum { T = 24, CAP = 1500, C = 160 };
    static double edge[T] = {0, 1e-3, 20, 50, 100, 200, 300, 500, 700, 1000, 1500, 2000, 3000, 4000, 5000, 7000, 10000, 15000, 20000, 30000, 50000, 70000, 100000, 1e9};
    for (int b = 2; getenv("STEP") && b < T - 1; b++) edge[b] = (b - 1) * atof(getenv("STEP")); /* even bins of this width */
    static float t[C][T][CAP], f[C][T][CAP / 4];
    static int n[C][T], nf_[C][T], trials[C];
    const struct stream *fill_s[16] = {0};
    char *fill_name[16], *list = strdup(getenv("FILL") ? getenv("FILL") : "chain"), *gaps = strdup(getenv("GAPS") ? getenv("GAPS") : "30,100,300,1000,3000,10000");
    double gap[16], on = getenv("ON") ? atof(getenv("ON")) : 2000;
    int nf = 0, ng = 0, loops = getenv("LOOPS") ? atoi(getenv("LOOPS")) : 200, repeat = getenv("REPEAT") ? atoi(getenv("REPEAT")) : 1;
    double dense = getenv("DENSE") ? atof(getenv("DENSE")) : 0, every = getenv("STEP") ? atof(getenv("STEP")) : 100;
    int getenv_step = getenv("STEP") != NULL, span = getenv("SPAN") ? atoi(getenv("SPAN")) : 0;
    for (char *p = strtok(list, ","); p && nf < 16; p = strtok(NULL, ","), nf++) {
        fill_name[nf] = p;
        for (int i = 0; i < N_STREAMS; i++) if (!strcmp(streams[i].group, "level") && !strcmp(streams[i].label, p)) fill_s[nf] = &streams[i];
    }
    for (char *p = strtok(gaps, ","); p && ng < 16; p = strtok(NULL, ",")) gap[ng++] = atof(p);
    if (n_acts * nf * ng > C) fputs("counted: too many cases\n", stderr), exit(1);
    memset(t, 0, sizeof t), memset(f, 0, sizeof f);
    for (uint64_t begin = now(); now() - begin < ticks(seconds * 1e6);) {
        int c = rnd() % n_acts, k = rnd() % nf, g = rnd() % ng, i = (c * nf + k) * ng + g;
        for (uint64_t t0 = now(), j = 0; j < 3 || now() - t0 < ticks(dense); j++) run(&acts[c], loops, 0);
        uint64_t first = now();
        if (span) repeat = span / (gap[g] + 50);
        for (int r = 0; r < repeat; r++) {
            if (!strcmp(fill_name[k], "sleep")) nanosleep(&(struct timespec){0, gap[g] * 1000}, NULL);
            else if (!fill_s[k]) idle(gap[g]);
            else for (uint64_t t0 = now(); now() - t0 < ticks(gap[g]);) fill_s[k]->run(10, buf);
            uint64_t zero = now(), a = zero, b, probe = zero;
            for (int bin = 0, keep = dense || 3 * r >= 2 * (repeat - 1), done = 0; !done++ || a - zero < ticks(on); a = b) {
                while (dense ? a - first >= ticks(100 * edge[bin + 1]) : a - zero >= ticks(edge[bin + 1])) bin++;
                run(&acts[c], loops, 0), b = now();
                if (keep && n[i][bin] < CAP && (dense || getenv_step || bin < 8 || rnd() % (1 << (bin - 8) / 2) == 0)) t[i][bin][n[i][bin]++] = (b - a) / tsc_ghz;
                if (b >= probe) { /* the clock, now and then */
                    chain(1), a = now(), chain(100), b = now(), probe = b + ticks(every);
                    if (keep && nf_[i][bin] < CAP / 4) f[i][bin][nf_[i][bin]++] = 8000 * tsc_ghz / (b - a - 50);
                    b = now();
                }
                bin += !bin;
            }
        }
        trials[i]++;
    }
    puts("action,fill,gap_us,repeat,trials,t_us,n,p10,q1,ns,q3,p90,ghz");
    for (int i = 0; i < n_acts * nf * ng; i++)
        for (int b = 0; b < T; b++) {
            float *v = t[i][b];
            int m = n[i][b];
            if (m) printf("%s,%s,%g,%d,%d,%.0f,%d,%.0f,%.0f,%.0f,%.0f,%.0f,%.3f\n", acts[i / ng / nf].name, fill_name[i / ng % nf], gap[i % ng], span ? (int)(span / (gap[i % ng] + 50)) : repeat, trials[i], b > 1 ? edge[b] * (dense ? 100 : 1) : b, m,
                          quantile(v, m, .1), quantile(v, m, .25), quantile(v, m, .5), quantile(v, m, .75), quantile(v, m, .9), quantile(f[i][b], nf_[i][b], .5));
        }
}

int main(int argc, char **argv)
{
    if (argc < 5) return fputs("usage: counted line|pause|hold|start|together CORES SECONDS GROUP-OF-STREAMS|adapter.so[:arg]...\n"
                               "  CORES: one core; together: cores that only add, as 1,2,3\n", stderr), 1;
    pin(atoi(argv[2]));
    signal(SIGILL, on_ill);
    TRY(have_512, "vpaddq %%zmm0, %%zmm0, %%zmm1")
    TRY(have_ifma, "vpmadd52luq %%xmm0, %%xmm0, %%xmm1")
    signal(SIGILL, SIG_DFL);
    char *events = getenv("EVENTS") ? strdup(getenv("EVENTS")) : NULL;
    if (events) n_ev = 2;
    for (char *p = events ? strtok(events, ",") : NULL; p && n_ev < MAX_EV; p = strtok(NULL, ",")) ev_name[n_ev++] = p;
    if (strcmp(argv[1], "start") && strcmp(argv[1], "hold") && strcmp(argv[1], "together") && n_ev < 3) return fputs("counted: set EVENTS to the raw code of interrupts taken (Intel 01cb, AMD 002c), then any others\n", stderr), 1;
    open_counters(), fill(), calibrate();
    for (int i = 4; i < argc; i++) if (strstr(argv[i], ".so")) load(argv[i]); else if (!strcmp(argv[i], "single")) take_singles(); else take_streams(argv[i]);
    if (!strcmp(argv[1], "line")) line(atof(argv[3]));
    if (!strcmp(argv[1], "pause")) pauses(atof(argv[3]));
    if (!strcmp(argv[1], "hold")) hold(atof(argv[3]));
    if (!strcmp(argv[1], "start")) start(atof(argv[3]));
    if (!strcmp(argv[1], "together")) together(atof(argv[3]), argv[2]);
    return 0;
}
