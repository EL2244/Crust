// Times in microseconds: the median over many runs, on one core with warm caches.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "kem.h"

enum { RUNS = 301, CELLS = 64 };
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
static int order(const void *a, const void *b) { return *(double *)a > *(double *)b ? 1 : -1; }
#define MEDIAN(out, runs, per, work) do { double t_[RUNS];                       \
    for (int r_ = 0; r_ < runs; r_++) { double s_ = now(); work; t_[r_] = (now() - s_) / (per); } \
    qsort(t_, runs, sizeof *t_, order); out = t_[runs / 2]; } while (0)

#define BENCH(n) do {                                                                       \
    n##_setup(&P);                                                                          \
    for (u32 g = 64; g <= 4096; g *= 8) {                                                   \
        double table, single, batched, filler, enc, fill;                                   \
        MEDIAN(table, 11, 1, n##_close(n##_open(dt, g)));                                   \
        n##_wallet *w = n##_open(dt, g);                                                    \
        n##_addr(&a, w, dt);                                                                \
        for (int i = 0; i < CELLS; i++) ad[i][0] = i, n##_enc(ct[i], &a, mu, ad[i]);        \
        MEDIAN(single, RUNS, CELLS, for (int i = 0; i < CELLS; i++) n##_dec(o + i, 0, w, ct[i], ad[i], 1)); \
        MEDIAN(batched, RUNS, CELLS, n##_dec(o, 0, w, ct[0], ad[0], CELLS));                \
        for (int i = 0; i < CELLS; i++) if (!o[i].ok) exit(1);                              \
        MEDIAN(enc, RUNS, CELLS, for (int i = 0; i < CELLS; i++) n##_enc(ct[i], &a, mu, ad[i])); \
        MEDIAN(fill, RUNS, CELLS, for (int i = 0; i < CELLS; i++) n##_fill(ct[i], ad[i]));  \
        MEDIAN(filler, RUNS, CELLS, n##_dec(o, 0, w, ct[0], ad[0], CELLS));                 \
        printf("%-7s %5u %9.0f %8.1f %8.1f %14.1f %6.1f %6.1f\n", #n, g, table, single, batched, \
               filler, enc, fill);                                                          \
        n##_close(w);                                                                       \
    } } while (0)

int main(void) {
    static params P;
    static u8 ct[CELLS][CT_BYTES], ad[CELLS][32], dt[32] = {1}, mu[32] = {8}, rho[32] = {2};
    static opened o[CELLS];
    address a;
    params_init(&P, rho);
    puts("build    keys     table   single  batched batched,filler    enc   fill");
    BENCH(avx2);
    if (__builtin_cpu_supports("avx512vnni")) BENCH(avx512);
}
