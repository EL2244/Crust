/* timer.h: core cycles without counters, as in bench/README.md, for short experiments.
 * Candidates take turns. A sample counts only if the probes before and after it say that the core was not shared;
 * ticks are converted by a chain of dependent additions run right after the call. */
#define _GNU_SOURCE
#include <alloca.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "arch.h"

struct candidate { const char *name; void (*run)(void); double per; };
#define KEEP 4000
static int cmp_double(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static double probe(void) { uint64_t t = now(); chain(20); uint64_t u = now(); window(24); uint64_t v = now(); return (double)(v - u) / (u - t); }

static __attribute__((noinline)) uint64_t timed(void (*f)(void), int shift)   /* with the stack shifted */
{
    volatile char *pad = alloca(shift);
    pad[0] = 0; f();
    uint64_t a = now(); f(); return now() - a;
}

/* Prints name, samples, lower quartile, median and upper quartile of cycles divided by per. */
static void take_turns(const struct candidate *c, int n, double seconds)
{
    static double kept[80][KEEP];
    int count[80] = {0};
    cpu_set_t allowed, one;
    sched_getaffinity(0, sizeof allowed, &allowed);
    int cpus[256], m = 0;
    for (int i = 0; i < 256; i++) if (CPU_ISSET(i, &allowed)) cpus[m++] = i;
    double alone = 1e9;
    for (int r = 0; r < 8 * m; r++) {                  /* the probe's value on a core that is alone: least median */
        CPU_ZERO(&one); CPU_SET(cpus[r % m], &one); sched_setaffinity(0, sizeof one, &one);
        double v[201];
        for (int i = 0; i < 201; i++) v[i] = probe();
        qsort(v, 201, sizeof *v, cmp_double);
        if (v[100] < alone) alone = v[100];
    }
    if (getenv("ALONE")) alone = atof(getenv("ALONE"));
    printf("# probe alone %.3f\n", alone);
    uint64_t start = now(), t0 = now(); chain(100000);
    double ticks_per_second = (now() - t0) / 8e6 * 3.2e9;   /* rough; only ends the run */
    int at = 0;
    while (now() - start < seconds * ticks_per_second) {
        int j = rand() % n;
        if (count[j] >= KEEP) continue;
        for (int tries = 0; tries < 4 * m && (probe() > 1.08 * alone || probe() > 1.08 * alone); tries++) {
            at = (at + 1) % m; CPU_ZERO(&one); CPU_SET(cpus[at], &one); sched_setaffinity(0, sizeof one, &one);
        }
        for (uint64_t w = now(); now() - w < 0.002 * ticks_per_second;) c[j].run();   /* warm-up */
        int shift = 64 + 64 * (rand() % 64);
        for (int i = 0; i < 40 && count[j] < KEEP; i++) {
            double p = probe();
            uint64_t ticks = timed(c[j].run, shift);
            after_call();
            uint64_t d = now(); chain(50); uint64_t e = now();
            if (p < 1.08 * alone && probe() < 1.08 * alone) kept[j][count[j]++] = (double)ticks * 4000 / (e - d - 30) / c[j].per;
        }
    }
    for (int j = 0; j < n; j++) {
        int k = count[j];
        qsort(kept[j], k, sizeof(double), cmp_double);
        if (k) printf("%s,%d,%.1f,%.1f,%.1f\n", c[j].name, k, kept[j][k / 4], kept[j][k / 2], kept[j][3 * k / 4]);
        else printf("%s,0\n", c[j].name);
    }
}
