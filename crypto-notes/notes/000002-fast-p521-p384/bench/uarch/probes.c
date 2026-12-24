/* probes.c SECONDS: what the probes of the benchmark program (../bench.c) read on this machine, on the processors that taskset allows, one at a time.
 *
 *   cc -O2 -I.. -o probes probes.c && taskset -c 2-9 ./probes 60
 *
 * window: the window probe in cycles.  Alone is the median of the readings within 8% of the lowest, shared are those more than 30% above
 * it (their 2% quantile and median); then the shares of all readings in steps of 4%.
 * gap: time lost in a loop that reads the time-stamp counter, by the length of the gap.  Also the smallest step
 * of the counter, and the time of one pair of probes with the runs that warm them. */
#define _GNU_SOURCE
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "arch.h"

enum { N = 15, MOST = 1 << 20, BINS = 30, GAPS = 9 };
static double w[MOST], one[MOST], took[MOST];
static int less(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }
static double quantile(double *v, int n, double q) { qsort(v, n, 8, less); return v[(int)(q * (n - 1))]; }

int main(int argc, char **argv)
{
    if (argc < 2) return 2;
    cpu_set_t allowed, set;
    sched_getaffinity(0, sizeof allowed, &allowed);
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC_RAW, &a);
    uint64_t t0 = now(), step = -1;
    do clock_gettime(CLOCK_MONOTONIC_RAW, &b); while ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec < 5e7);
    double tick = (now() - t0) / ((b.tv_sec - a.tv_sec) * 1e6 + (b.tv_nsec - a.tv_nsec) / 1e3); /* ticks a microsecond */
    static long seen[4096];
    for (int i = 0; i < 1000000; i++) { /* lengths of chains of 1 to 8 x 80 additions: a coarse counter shows few values */
        uint64_t t = now();
        chain(1 + i % 8), t = now() - t;
        if (t < 4096) seen[t]++;
    }
    for (uint64_t t = 0, last = 0; t < 4096; t++)
        if (seen[t] > 1000 && t > last + 1) { if (last && t - last < step) step = t - last; last = t; }
    for (int i = 0; i < 1000; i++) { uint64_t t = now(); one[i] = now() - t; }
    double overhead = quantile(one, 1000, 0.5), alone = 1e9, share = atof(argv[1]) * 1e6 * tick / CPU_COUNT(&allowed) / 2, watched = 0;
    static const double edge[GAPS + 1] = {1, 2, 5, 10, 20, 40, 80, 200, 1000, 1e9};
    double lost[GAPS] = {0}, count[GAPS] = {0};
    int n = 0;
    for (int c = 0; c < CPU_SETSIZE; c++) {
        if (!CPU_ISSET(c, &allowed)) continue;
        CPU_ZERO(&set); CPU_SET(c, &set); sched_setaffinity(0, sizeof set, &set);
        int first = n;
        for (uint64_t start = now(); now() - start < share && n < MOST; n++) { /* medians of 15 pairs, as in the survey of bench.c */
            double u[N], v[N], all[N];
            for (int i = 0; i < N; i++) {
                uint64_t s = now();
                window(1), chain(100);
                uint64_t x = now();
                chain(100);
                uint64_t y = now();
                window(16);
                uint64_t z = now();
                v[i] = y - x - overhead, u[i] = z - y - overhead, all[i] = z - s;
            }
            one[n - first] = w[n] = quantile(u, N, 0.5) / quantile(v, N, 0.5) * 8000, took[n] = quantile(all, N, 0.5) / tick;
        }
        double low = quantile(one, n - first, 0.02);
        if (low < alone) alone = low;
        uint64_t start = counter(), last = start;
        while (last - start < share) {
            uint64_t t = counter();
            for (int g = 0; t - last > tick && g < GAPS; g++)
                if (t - last < edge[g + 1] * tick) { lost[g] += t - last, count[g]++; break; }
            last = t;
        }
        watched += last - start;
    }
    printf("# virtual machine: %s; processors: %d; counter at %.3f GHz\nwhat,from,to,value\n", virtual_machine(), CPU_COUNT(&allowed), tick / 1000);
    int near = 0, far = 0;
    qsort(w, n, 8, less);
    while (near < n && w[near] < 1.08 * alone) near++;
    while (far < n && w[n - 1 - far] > 1.3 * alone) far++;
    alone = w[near / 2];
    printf("counter_step_ticks,,,%d\nprobes_us,,,%.1f\nwindow_alone,,,%.0f\n", (int)step, quantile(took, n, 0.5), alone);
    if (far > n / 100) printf("window_shared_least,,,%.0f\nwindow_shared,,,%.0f\n", w[n - far + far / 50], w[n - far / 2]);
    long bin[BINS] = {0};
    for (int i = 0; i < n; i++) { int k = (w[i] / alone - 0.96) / 0.04; bin[k < 0 ? 0 : k >= BINS ? BINS - 1 : k]++; }
    for (int k = 0; k < BINS; k++) printf("window_share,%.0f,%.0f,%.4f\n", k ? alone * (0.96 + 0.04 * k) : 0, k < BINS - 1 ? alone * (1 + 0.04 * k) : 1e6, (double)bin[k] / n);
    for (int g = 0; g < GAPS; g++) printf("gap_share_of_time,%g,%g,%.5f\ngaps_per_ms,%g,%g,%.4f\n", edge[g], edge[g + 1], lost[g] / watched, edge[g], edge[g + 1], count[g] / watched * tick * 1000);
}
