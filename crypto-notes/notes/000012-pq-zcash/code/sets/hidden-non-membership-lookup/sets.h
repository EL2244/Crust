// Parameter sets, the bounds that follow from them, test randomness and timing.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <immintrin.h>
typedef uint64_t u64;
typedef int64_t i64;
typedef uint32_t u32;
typedef unsigned __int128 u128;
typedef __m512i V;
#define QC 45055ULL
#define Q ((1ULL << 51) - QC)
#define NU 3072
#define U 3
// lc, lk, l0: log2 of Delta_c, Delta_K and b_0; bits: the width of a stored entry of a column.
typedef struct {
    int d, L, C, load, k, lc, lk, l0, bits;
    double b, sx;
    int n, kw, nw, np, nk;
    double sf, beta, rdc, rdk, sv, Bv, Bl, Bm;
} Set;
static Set sets[4] = {{1024, 1, 128, 84, 9, 4, 11, 30, 34, 5.64e7, 5.5},
                      {256, 2, 128, 76, 10, 4, 10, 30, 32, 6.71e7, 5.5},
                      {1024, 2, 64, 27, 14, 4, 10, 30, 34, 6.71e7, 5.5},
                      {1024, 2, 128, 72, 13, 3, 8, 30, 34, 5.64e7, 5.5}};
static double ups(double a, double x) {
    double l = 1, h = 100;
    for (int i = 0; i < 80; i++) {
        double m = (l + h) / 2;
        if (a / 2 * (m - 1 - log(m)) < x)
            l = m;
        else
            h = m;
    }
    return h;
}
static double rd(double D, double a) {
    return sqrt(a * (1 + D / Q) * (D * D + 2) / 12 + D * D / 4 * sqrt(a * 24 * M_LN2 / 2));
}
static void derive(Set *s) {
    double xg = 130 * M_LN2, eta = 2.37, s1 = 1 / (1 / (eta * eta) - 1 / (3.19 * 3.19)), s0 = 3.19 * 3.19 + s1,
           sp = 1 / (1 / s0 - 1 / (s->sx * s->sx)), r = sqrt(sp / (1 - eta * eta / sp));
    int d = s->d, L = s->L, k = s->k;
    s->n = NU / d;
    s->kw = k + U - 1;
    s->nw = 2 * (s->C + U - 1);
    int per = d / s->kw;
    s->np = (s->nw + per - 1) / per;
    s->nk = s->nw * s->kw;
    double b = s->b, bb = ceil(Q / b), b0 = ldexp(1, s->l0), pv = (2 * d - 1) * (bb * bb + b + 1) / 4,
           pl = L * (2 * d - 1) * (b * b + b) / 4 + b0 * b0 / 4, T = L * NU * pv + NU * pl, x = log(6 * pow(2 * d, L));
    double Bv = sqrt(ups(L * NU, x) * L * NU * pv), Bl = sqrt(ups(NU, x) * NU * pl),
           Bm2 = 32. / 31 * 32 / 31 * ups(T / (k * fmax(pv, pl)), x + k * log(9)) * T;
    s->Bv = Bv;
    s->Bl = Bl;
    s->Bm = sqrt(Bm2);
    s->rdc = rd(ldexp(1, s->lc), L * NU);
    s->sv = bb * sqrt((2 * d - 1) / 6.);
    double b1 = (s->sx * sqrt(ups(L * NU, xg) * L * NU) + s->rdc) * Bv + s->sx * sqrt(ups(NU, xg) * NU) * Bl;
    double Bw = sqrt(2. * s->C) * (ceil(sqrt(Q)) + 1) / 2;
    s->rdk = rd(ldexp(1, s->lk), s->nk);
    s->sf = r * sqrt(Bm2 + U * U * Bw * Bw);
    s->beta = b1 + (s->sx * sqrt(ups(s->nk, xg) * s->nk) + s->rdk) * sqrt(U) * Bw + s->sf * sqrt(2 * (xg + log(2 * k)));
}
static void *al(size_t n) {
    void *p = aligned_alloc(64, (n + 127) / 64 * 64);
    memset(p, 0, (n + 127) / 64 * 64);
    return p;
}
static u64 rs = 88172645463325252ULL;
static u64 rn(void) {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs;
}
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
static u64 red(u128 x) {
    x = (x & ((1ULL << 51) - 1)) + (x >> 51) * QC;
    x = (x & ((1ULL << 51) - 1)) + (x >> 51) * QC;
    u64 y = ((u64)x & ((1ULL << 51) - 1)) + (u64)(x >> 51) * QC;
    return y >= Q ? y - Q : y;
}
static u64 mm(u64 a, u64 b) { return red((u128)a * b); }
static u64 lift(__int128 x) {
    x %= (__int128)Q;
    return x < 0 ? x + Q : x;
}
