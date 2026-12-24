// Build: gcc -O3 -fno-predictive-commoning -march=native integer_fold.c -o integer_fold -lm   (needs AVX-512 VNNI)
// The unreduced fold z = sum_j c_j x_j of the exact integer merge, over the integers.
// N columns of M rows; a row has L cells; c_j is ternary with K coefficients and operator norm at most T
// on the roots of X^512+1. The fold uses neither the modulus nor the commitment matrix.
// Results go to stdout, the time to stderr.
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
enum {
    N = 1024,
    M = 1130,
    L = 232,
    K = 141,
    T = 26,
    W = L + K - 1,
    RB = (M + 15) / 16,
    G = N / 4,
    TILE = 24,
    PAD = TILE,
    NT = (W + TILE - 1) / TILE,
    CELL = 35,
    OFF = 64,
    GB = 2
};
static uint64_t s = 1;
static uint64_t rnd(void) {
    uint64_t z = s += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static double co[1024];
// One draw of signs and bits; returns 1 if the norm test passes (double precision).
static int draw(int8_t *c) {
    for (int n = 0; n < K; n++) {
        uint64_t r = rnd();
        c[n] = r & 1 ? (r & 2 ? 1 : -1) : 0;
    }
    for (int v = 1; v < 512; v += 2) {
        double a = 0, b = 0;
        for (int n = 0; n < K; n++) a += c[n] * co[v * n & 1023], b += c[n] * co[(v * n + 768) & 1023];
        if (a * a + b * b > T * T) return 0;
    }
    return 1;
}
static int8_t c[N][K];
static int32_t c4[G][K + 2 * PAD], shift[NT * TILE];
static uint8_t *x; // [row block][group of 4 columns][cell][16 rows][4 columns], cells stored plus OFF
static __m512i *z; // [row block][coefficient][16 rows]
static size_t at(int j, int i, int l) { return ((((size_t)(i / 16) * G + j / 4) * L + l) * 16 + i % 16) * 4 + j % 4; }
static void fold(void) {
    for (int b = 0; b < RB; b++) {
        __m512i *o = z + (size_t)b * NT * TILE;
        for (int k = 0; k < NT * TILE; k++) o[k] = _mm512_set1_epi32(-shift[k]);
        for (int g0 = 0; g0 < G; g0 += GB)
            for (int k0 = 0; k0 < W; k0 += TILE) {
                __m512i a[TILE];
                int lo = k0 - K + 1 < 0 ? 0 : k0 - K + 1, hi = k0 + TILE < L ? k0 + TILE : L;
#pragma GCC unroll 24
                for (int t = 0; t < TILE; t++) a[t] = o[k0 + t];
                for (int g = g0; g < g0 + GB; g++) {
                    const __m512i *p = (const __m512i *)x + ((size_t)b * G + g) * L;
                    for (int l = lo; l < hi; l++) {
                        __m512i v = p[l];
                        const int32_t *q = c4[g] + PAD + k0 - l;
#pragma GCC unroll 24
                        for (int t = 0; t < TILE; t++) a[t] = _mm512_dpbusd_epi32(a[t], v, _mm512_set1_epi32(q[t]));
                    }
                }
#pragma GCC unroll 24
                for (int t = 0; t < TILE; t++) o[k0 + t] = a[t];
            }
    }
}
int main(void) {
    for (int i = 0; i < 1024; i++) co[i] = cos(M_PI * i / 512);
    int pass = 0, tries = 200000;
    for (int i = 0; i < tries; i++) pass += draw(c[0]);
    double pi = (double)pass / tries;
    printf("challenge filter: %d of %d pass, density %.3f\n", pass, tries, pi);
    for (int j = 0; j < N; j++) {
        while (!draw(c[j])) {}
        for (int n = 0; n < K; n++) {
            ((int8_t *)&c4[j / 4][PAD + n])[j % 4] = c[j][n];
            for (int l = 0; l < L; l++) shift[n + l] += OFF * c[j][n];
        }
    }
    size_t bytes = (size_t)RB * G * L * 64;
    x = aligned_alloc(64, bytes);
    z = aligned_alloc(64, (size_t)RB * NT * TILE * 64);
    memset(x, OFF, bytes);
    double sx = 0, cells = (double)N * M * L;
    for (int i = 0; i < M; i++)
        for (int j = 0; j < N; j++)
            for (int l = 0; l < L; l++) {
                int v = (int)(rnd() % (2 * CELL + 1)) - CELL;
                x[at(j, i, l)] = v + OFF;
                sx += v * v;
            }
    printf("%d columns of %d cells, uniform on [-%d,%d], mean square %.1f\n", N, M * L, CELL, CELL, sx / cells);
    for (int r = 0; r < 7; r++) {
        double t = now();
        fold();
        t = now() - t;
        fprintf(stderr, "fold %.3f s, %.3f ns a cell\n", t, 1e9 * t / cells);
    }
    int bad = 0, rows = 0;
    for (int i = 0; i < M; i += 113, rows++) {
        static int32_t y[W];
        memset(y, 0, sizeof y);
        for (int j = 0; j < N; j++)
            for (int l = 0; l < L; l++) {
                int v = x[at(j, i, l)] - OFF;
                for (int n = 0; n < K; n++) y[l + n] += v * c[j][n];
            }
        for (int k = 0; k < W; k++) bad += y[k] != ((int32_t *)(z + (size_t)(i / 16) * NT * TILE + k))[i % 16];
    }
    printf("rows compared with the schoolbook sum: %d, coefficients that differ: %d\n", rows, bad);
    double sz = 0;
    for (size_t i = 0; i < (size_t)RB * NT * TILE * 16; i++) {
        double v = ((int32_t *)z)[i];
        sz += v * v;
    }
    double beta = sqrt(K / 0.78 * sx); // Lemma D.2, at the pass rate that Lemma B.6 proves
    printf("lg |z| = %.2f, lg beta = %.2f, lg 8 T beta = %.2f\n", log2(sqrt(sz)), log2(beta), log2(8 * T * beta));
    return bad != 0;
}
