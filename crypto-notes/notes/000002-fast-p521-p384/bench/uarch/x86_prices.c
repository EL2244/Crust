/* x86_prices.c: times the loops of x86_prices.py on an x86-64 core; the commands are in that file.
 *
 * Each loop first runs for 3 ms, so that the clock has settled at the level that the loop causes.  It is then timed in runs of about
 * 100,000 cycles.  Cycles come from the cycle counter where perf_event_open gives it, else from a chain of 8,000 additions timed right
 * after each run; the header says which.  A run counts if the window probe of ../arch.h finds the core alone before and after it; the
 * median of 31 such runs is printed.  MXCSR is 0x1fbf. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <regex.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>
#include "arch.h"

struct test { const char *name, *mode, *needs; long count; void (*fn)(long, void *); };
#include "x86_tests.h"

enum { RUNS = 31, TRIES = 20000 };
static int pmu;
static double overhead; /* of reading the timer */
static cpu_set_t allowed;
static uint64_t buf[1024] __attribute__((aligned(4096)));
static int less(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }
static double tick_of_chain(void) { chain(1); uint64_t t = now(); chain(100); return now() - t - overhead; } /* 8,000 cycles */
static double window_cycles(void) { window(1); uint64_t t = now(); window(16); t = now() - t; return 8000 * t / tick_of_chain(); }
static uint64_t cycles(void) { uint64_t c = 0; return read(pmu, &c, 8) == 8 ? c : 0; }
static void next_core(void)
{
    static int c = -1;
    cpu_set_t one;
    do c = (c + 1) % CPU_SETSIZE; while (!CPU_ISSET(c, &allowed));
    CPU_ZERO(&one); CPU_SET(c, &one); sched_setaffinity(0, sizeof one, &one);
}
static void fill(void)
{
    static const double d[3] = {1.0, 0x1p-1040, 0x1p-520};
    for (int i = 0; i < 1024; i++) buf[i] = (0x9e3779b97f4a7c15 * (i + 1)) >> 12;
    for (int i = 0; i < 24; i++) memcpy(&buf[8 + i], &d[i / 8], 8);
    buf[32] = 5;
}
static double run(const struct test *t, long n) /* cycles */
{
    uint64_t c = pmu >= 0 ? cycles() : 0, a = now();
    t->fn(n, buf);
    uint64_t b = now();
    return pmu >= 0 ? cycles() - c : 8000 * (b - a) / tick_of_chain();
}

int main(int argc, char **argv)
{
    regex_t re;
    int filter = argc > 1 && !regcomp(&re, argv[1], REG_EXTENDED | REG_NOSUB);
    struct perf_event_attr a = {.size = sizeof a, .type = PERF_TYPE_HARDWARE, .config = PERF_COUNT_HW_CPU_CYCLES, .exclude_kernel = 1, .exclude_hv = 1};
    pmu = syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    sched_getaffinity(0, sizeof allowed, &allowed);
    _mm_setcsr(0x1fbf);
    static double w[2000];
    double alone = 1e9;
    for (int i = 0; i < 2000; i++) { uint64_t t = now(); w[i] = now() - t; }
    qsort(w, 2000, 8, less), overhead = w[1000];
    for (int c = 0; c < CPU_COUNT(&allowed); c++) {
        next_core();
        for (int i = 0; i < 2000; i++) w[i] = window_cycles();
        qsort(w, 2000, 8, less);
        if (w[100] < alone) alone = w[100];
    }
    if (getenv("WINDOW")) alone = atof(getenv("WINDOW"));
    unsigned name[13] = {0};
    for (int i = 0; i < 3; i++) __cpuid(0x80000002 + i, name[4 * i], name[4 * i + 1], name[4 * i + 2], name[4 * i + 3]);
    printf("# %s; virtual machine: %s; cycles from %s; window probe alone %.0f\n", (char *)name, virtual_machine(), pmu >= 0 ? "the cycle counter" : "a chain of additions", alone);
    printf("test,mode,count,cycles_each,per_cycle,runs\n");
    for (size_t i = 0; i < sizeof TESTS / sizeof *TESTS; i++) {
        const struct test *t = &TESTS[i];
        char full[128];
        snprintf(full, sizeof full, "%s %s", t->name, t->mode);
        if (filter && regexec(&re, full, 0, 0, 0)) continue;
        if (!strcmp(t->needs, "512") ? !__builtin_cpu_supports("avx512vl") : *t->needs && !__builtin_cpu_supports("avx512ifma")) continue;
        fill();
        long n = 1;
        while (run(t, n) < 1e5) n *= 2;
        double v[RUNS];
        int k = 0;
        for (int tries = 0, shared = 100; k < RUNS && tries < TRIES; tries++) {
            if (shared >= 100) {
                next_core(), shared = 0;
                for (double sum = 0; sum < 1e7;) sum += run(t, n);
            }
            double before = window_cycles(), c = (run(t, n), run(t, n)); /* the first run starts the wide units */
            if (before < 1.08 * alone && window_cycles() < 1.08 * alone) v[k++] = c; else shared++;
        }
        qsort(v, k, 8, less);
        double each = k ? v[k / 2] / n / t->count : 0;
        printf("%s,%s,%ld,%.3f,%.3f,%d\n", t->name, t->mode, t->count, each, k ? 1 / each : 0, k);
        fflush(stdout);
    }
}
