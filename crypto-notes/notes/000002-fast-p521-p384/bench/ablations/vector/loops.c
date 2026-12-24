/* loops [-r ROUNDS] [-s SECONDS] [-w MS] [-t TURNS] KERNEL.so:STATE ...   Cycles and time of one turn of each kernel, call_kernel(memory, turns), by turns in one process.
 * A sample follows MS milliseconds (1) of the same kernel, so that the clock has settled, and is the difference between a long and a short call. Cycles come from
 * a counter where there is one, else from a chain of additions timed right after. Samples count only if a probe finds the core's other thread asleep.
 * With -t a sample is the mean of 64 calls of TURNS turns, call and timer included, each behind 2,048 long no-ops, meant to displace the kernel from
 * the micro-op cache of Ice Lake (later cores hold more).
 * Prints the median and the lowest tenth of cycles, the median of ns, the share of samples kept, and the lowest fifth of ns. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <linux/perf_event.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/sendfile.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include <x86intrin.h>
typedef uint64_t u64;
enum { MAXK = 256, MAXR = 4000 };
static struct { const char *name; void (*f)(void *, long); void *mem; long n; double c[MAXR], t[MAXR], w[MAXR]; } k[MAXK];
static int nk, aperf;
static struct perf_event_mmap_page *pg;
static u64 seed = 0x9e3779b97f4a7c15;
static u64 rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; return seed ^= seed << 17; }
static inline u64 tsc(void) { _mm_lfence(); u64 v = __rdtsc(); _mm_lfence(); return v; }
static inline u64 cycles(void) {
    uint32_t lo, hi; u64 v;
    _mm_lfence();
    if (pg) v = __rdpmc(pg->index - 1);
    else { __asm__ volatile(".byte 0x0f, 0x01, 0xfd" : "=a"(lo), "=d"(hi) : "c"(1) : "cc", "memory"); v = (u64)hi << 32 | lo; }
    _mm_lfence();
    return v;
}
static void chain(long n) { u64 x = 1, y = 3; for (long i = 0; i < n; i += 8) __asm__ volatile("add %1,%0; add %0,%1; add %1,%0; add %0,%1; add %1,%0; add %0,%1; add %1,%0; add %0,%1" : "+r"(x), "+r"(y)); }
static __attribute__((noinline)) void window(u64 n) {
    double x = 1.2345e200, t;
    __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr; .rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x));
}
static double probe(double *clock) { u64 a = tsc(); chain(4000); u64 b = tsc(); window(1); u64 c = tsc(); window(16); u64 d = tsc(); *clock = 4000. / (b - a - 30); return (d - c - 30) * *clock; }
static __attribute__((noinline)) void other(void) { __asm__ volatile(".rept 2048; nopl 0x100(%rax, %rax); .endr"); }
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : *(double *)a > *(double *)b; }
static double q(double *v, int n, double p) { qsort(v, n, sizeof *v, less); return n ? v[(int)(p * (n - 1))] : 0; }

int main(int argc, char **argv) {
    int want = 150, turns = 0, o; double secs = 60, warm = 1;
    while ((o = getopt(argc, argv, "r:s:t:w:")) != -1) o == 't' ? (turns = atoi(optarg)) : o == 'r' ? (want = atoi(optarg)) : o == 'w' ? (warm = atof(optarg)) : (secs = atof(optarg));
    for (; optind < argc && nk < MAXK; optind++, nk++) {
        char *s = strrchr(argv[optind], ':'), name[64]; *s = 0;
        int from = open(argv[optind], O_RDONLY), to = memfd_create("k", 0), st = open(s + 1, O_RDONLY);      /* a copy in new pages */
        while (sendfile(to, from, 0, 1 << 30) > 0) {}
        sprintf(name, "/proc/self/fd/%d", to);
        void *h = dlopen(name, RTLD_NOW | RTLD_LOCAL);
        if (!h || st < 0) return puts(argv[optind]), 1;
        k[nk].name = argv[optind], k[nk].f = (void (*)(void *, long))dlsym(h, "call_kernel"), k[nk].mem = aligned_alloc(4096, 1 << 16);
        if (read(st, k[nk].mem, 1 << 16) <= 0) return 1;
        close(from), close(st);
    }
    struct perf_event_attr a = {.size = sizeof a, .type = PERF_TYPE_HARDWARE, .config = PERF_COUNT_HW_CPU_CYCLES, .exclude_kernel = 1, .exclude_hv = 1, .pinned = 1};
    int fd = syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    if (fd >= 0) { pg = mmap(0, 4096, PROT_READ, MAP_SHARED, fd, 0); if (pg == MAP_FAILED || !pg->cap_user_rdpmc || !pg->index) pg = 0; }
    unsigned x, y, z, w;
    aperf = !pg && __get_cpuid(0x80000008, &x, &y, &z, &w) && y >> 4 & 1;
    struct timespec t0, t1; u64 c0 = tsc(); clock_gettime(CLOCK_MONOTONIC, &t0); chain(100000000); u64 c1 = tsc(); clock_gettime(CLOCK_MONOTONIC, &t1);
    double ns = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / (c1 - c0), clock, alone; static double v[MAXR];
    seed ^= c1;
    for (int i = 0; i < 2000; i++) v[i] = probe(&clock);
    __cpuid(1, x, y, z, w);                             /* known readings of the probe on a core alone; elsewhere the lowest tenth */
    int family = (x >> 8 & 15) + (x >> 20 & 255), model = (x >> 4 & 15) | (x >> 12 & 0xf0);
    alone = family == 6 ? model == 106 ? 1125 : model == 85 ? 1553 : model == 143 || model == 173 ? 915 : 0 : family == 26 ? 1290 : family == 25 ? model >= 16 ? 1210 : 1630 : 0;
    double tenth = q(v, 2000, .1); if (!alone) alone = tenth;
    for (int i = 0; i < nk; i++) { k[i].f(k[i].mem, 200); u64 s = tsc(); k[i].f(k[i].mem, 200); k[i].n = 1e6 / ns / ((tsc() - s) / 200.); }
    int rounds = 0, good = 0; time_t start = time(0);
    for (; rounds < MAXR && good < want * nk && time(0) - start < secs; rounds++) {
        int order[MAXK];
        for (int i = 0; i < nk; i++) { int j = rnd() % (i + 1); order[i] = order[j]; order[j] = i; }
        for (int j = 0; j < nk; j++) {
            int i = order[j]; long m = k[i].n / 100 + 4; double k0, w0 = probe(&k0);
            k[i].f(k[i].mem, k[i].n * warm);
            u64 a0 = pg || aperf ? cycles() : 0, b0 = tsc(); k[i].f(k[i].mem, 6);
            u64 a1 = pg || aperf ? cycles() : 0, b1 = tsc(); k[i].f(k[i].mem, 6 + m);
            u64 a2 = pg || aperf ? cycles() : 0, b2 = tsc();
            if (turns) { a0 = a1 = a2 = b0 = b1 = b2 = 0; m = 64 * turns; }
            for (int n = 0; turns && n < 64; n++) { other(); u64 a = pg || aperf ? cycles() : 0, b = tsc(); k[i].f(k[i].mem, turns); b2 += tsc() - b; a2 += pg || aperf ? cycles() - a : 0; }
            double w1 = probe(&clock);
            k[i].t[rounds] = ((double)(b2 - b1) - (b1 - b0)) / m;
            k[i].c[rounds] = pg || aperf ? ((double)(a2 - a1) - (a1 - a0)) / m : k[i].t[rounds] * clock;
            k[i].w[rounds] = w0 > w1 ? w0 : w1, good += k[i].w[rounds] < 1.25 * alone;
        }
    }
    printf("# %s, %d rounds, probe alone %.0f (lowest tenth %.0f)\n", pg ? "counted cycles" : aperf ? "cycles by APERF" : "cycles at the probed clock", rounds, alone, tenth);
    for (int i = 0; i < nk; i++) {
        static double c[MAXR], t[MAXR]; int n = 0;
        for (int r = 0; r < rounds; r++) if (k[i].w[r] < 1.25 * alone) c[n] = k[i].c[r], t[n++] = k[i].t[r];
        printf("%s %.2f %.2f %.2f %d %.2f\n", k[i].name, q(c, n, .5), q(c, n, .1), q(t, n, .5) * ns, 100 * n / rounds, q(t, n, .2) * ns);
    }
}
