// main.c: "test N" runs the checks, and "bench N", "first", "tape N" and "count" measure.
#define _GNU_SOURCE
#include <stdio.h>
#include <sys/resource.h>
#include <time.h>
#include "proof.h"
#include "statements.h"

static Context cx;
static u8 st[4096], wit[1 << 19], pf[MAXPROOF + 64];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e3 * t.tv_sec + 1e-6 * t.tv_nsec; }
static int cmpd(const void *a, const void *b) { return *(double *)a > *(double *)b ? 1 : -1; }
static double median(double *a, int n) { return qsort(a, n, 8, cmpd), a[n / 2]; }
static u64 counter;
static void counting_nonce(u8 *o) { memset(o, 0, 64), memcpy(o, &counter, 8), counter++; }   // repeatable runs
static void stuck_nonce(u8 *o) { memset(o, 7, 64); }
static void fresh(Index *x, u64 seed, int trapdoor) { memset(st, 0, sizeof st), memset(wit, 0, sizeof wit), build(x, st, wit, seed, trapdoor); }
#include "tests.h"

static void bench(int runs) {
    Source src = {{{1, 2, 3}}, system_nonce, 0, 0, 0};
    double t[4][runs], t0, bytes = 0, calls = 0, trials = 0;
    size_t len = prove(&cx, &src, st, wit, pf), lo = len, hi = len;
    for (int i = 0; i < runs; i++) {
        for (int m = 0; m < 3; m++) {   // without checks, with them, and with the fault check as well
            src.skip_checks = !m, src.fault_check = m == 2, t0 = now(), len = prove(&cx, &src, st, wit, pf), t[m][i] = now() - t0;
            if (!len) puts("prover failed"), exit(1);
        }
        t0 = now();
        if (!verify(&cx, st, pf, len)) puts("rejected"), exit(1);
        t[3][i] = now() - t0, bytes += len, lo = len < lo ? len : lo, hi = len > hi ? len : hi;
        calls += cx.v->r.s.calls, trials += cx.v->r.s.trials;
    }
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    double mean[4] = {0};
    for (int m = 0; m < 4; m++) for (int i = 0; i < runs; i++) mean[m] += t[m][i] / runs;
    printf("%s: bytes mean %.0f range %zu-%zu | mean ms (median): prove %.1f (%.1f), with checks %.1f (%.1f), with fault check %.1f (%.1f), "
           "verify %.1f (%.1f) | memory %.0f MB | verifier: hash calls %.0f, grinding trials %.0f\n",
           NAME, bytes / runs, lo, hi, mean[0], median(t[0], runs), mean[1], median(t[1], runs), mean[2], median(t[2], runs),
           mean[3], median(t[3], runs), u.ru_maxrss * 1024e-6, calls / runs, trials / runs);
}
static void bench_tape(int runs) {
    Source src = {{{1, 2, 3}}, system_nonce, hardware_tape, 0, 0};
    double t0 = now();
    for (int i = 0; i < runs; i++) if (!prove(&cx, &src, st, wit, pf)) puts("prover failed"), exit(1);
    printf("%s: with a tape from RDSEED, mean ms %.0f\n", NAME, (now() - t0) / runs);
}
int main(int argc, char **argv) {
    fresh(&cx.x, 1, 0);
    double t0 = now();
    u32 need = wit_symbols(&cx.x) + pads_needed(&cx.x);
    if (!register_index(&cx)) return printf("index refused; it needs %u rows\n", (need + K2 * J - 1) / (K2 * J) + 5), 1;
    int n = argc > 2 ? atoi(argv[2]) : 100;
    if (argc > 1 && !strcmp(argv[1], "bench")) bench(n);
    else if (argc > 1 && !strcmp(argv[1], "first")) {   // with the tables and the checks
        Source src = {{{1, 2, 3}}, system_nonce, 0, 0, 0};
        if (prove(&cx, &src, st, wit, pf)) printf("%.0f\n", now() - t0);
    }
    else if (argc > 1 && !strcmp(argv[1], "tape")) bench_tape(n);
#ifdef COUNT
    else if (argc > 1 && !strcmp(argv[1], "count")) {
        Source src = {{{1}}, counting_nonce, 0, 0, 0};
        size_t len = prove(&cx, &src, st, wit, pf);
        products = 0, verify(&cx, st, pf, len), printf("%s: the verifier makes %lu products in K\n", NAME, products);
    }
#endif
    else return tests(n);
}
