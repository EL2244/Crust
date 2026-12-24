// Shape, generator and arithmetic in Z[X]/(X^D + 1) for the ticket's prototype.
// Polynomials are held eight at a time: coefficient c of polynomial l is at 8c + l.
// Products use a floating-point transform.  Nothing here is constant time.
#pragma once
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#ifndef D // the shape; build.sh sets the other two
#define D 1024
#define M 13      // rows m
#define GROUPS 58 // groups of four columns, K / 4
#define RANK 1    // k
#define NU 7      // rows of randomness
#define LOG_Q 43
#define DROP 8 // j
#endif
#define K (4 * GROUPS)
#define KB (K / 8)       // blocks of eight columns
#define MB ((M + 7) / 8) // blocks of eight columns of an opening
#define H (D / 2)
#define FREE_ROWS (NU - RANK) // the rows that A' multiplies
#define ROWS (M + NU)         // an opening has m rows, then those of A', then those of I_k
#define EVEN(n) (((n) + 1) & ~1)

typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
typedef __m512d vd;
typedef struct {
    vd re, im;
} c8; // eight complex numbers
#define ALL _mm512_set1_pd

// xoshiro256** of Blackman and Vigna, seeded by SplitMix64.  Not cryptographic.
static u64 state[4];
static inline u64 rotl(u64 x, int k) { return x << k | x >> (64 - k); }
static inline u64 rnd(void) {
    u64 r = rotl(state[1] * 5, 7) * 9, t = state[1] << 17;
    state[2] ^= state[0], state[3] ^= state[1], state[1] ^= state[2], state[0] ^= state[3];
    state[2] ^= t, state[3] = rotl(state[3], 45);
    return r;
}
static void seed(u64 x) {
    for (int i = 0; i < 4; i++) {
        u64 z = x += 0x9e3779b97f4a7c15ULL;
        z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ z >> 27) * 0x94d049bb133111ebULL;
        state[i] = z ^ z >> 31;
    }
}
static inline double uniform(void) { return (rnd() >> 11) * 0x1p-53; }

// step * round(N(0, deviation / step)), by the polar method; n is even.
static void gaussian(int32_t *out, long n, double deviation, int step) {
    for (long j = 0; j < n; j += 2) {
        double a, b, q;
        do a = 2 * uniform() - 1, b = 2 * uniform() - 1, q = a * a + b * b;
        while (q >= 1 || q == 0);
        q = sqrt(-2 * log(q) / q) * deviation / step;
        out[j] = step * lrint(a * q), out[j + 1] = step * lrint(b * q);
    }
}

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}

static void *zeroed(size_t n) {
    size_t page = 1 << 21;
    n = (n + page - 1) & ~(page - 1);
    void *p = aligned_alloc(page, n);
    madvise(p, n, MADV_HUGEPAGE);
    return memset(p, 0, n);
}

// The transform evaluates at D/2 roots of X^D + 1, one from each conjugate pair,
// in bit-reversed order.
static double root_re[H], root_im[H], twist_re[H], twist_im[H], max_rounding;
static c8 work[H];

static void transform_init(void) {
    for (int j = 0; j < H; j++) twist_re[j] = cos(M_PI * j / D), twist_im[j] = sin(M_PI * j / D);
    for (int l = 1; l < H; l *= 2)
        for (int j = 0; j < l; j++) root_re[l + j] = cos(M_PI * j / l), root_im[l + j] = sin(M_PI * j / l);
}

static inline void forward(c8 *out, long stride) {
    for (int j = 0; j < H; j++) {
        vd a = work[j].re, b = work[j].im, c = ALL(twist_re[j]), s = ALL(twist_im[j]);
        work[j].re = a * c - b * s, work[j].im = a * s + b * c;
    }
    for (int l = H / 2; l >= 1; l /= 2)
        for (int o = 0; o < H; o += 2 * l)
            for (int j = 0; j < l; j++) {
                c8 *p = work + o + j, *q = p + l;
                vd re = p->re - q->re, im = p->im - q->im, c = ALL(root_re[l + j]), s = ALL(root_im[l + j]);
                p->re += q->re, p->im += q->im;
                q->re = re * c - im * s, q->im = re * s + im * c;
            }
    for (int e = 0; e < H; e++) out[e * stride] = work[e];
}

static inline vd load8(const int8_t *p) {
    return _mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i *)p)));
}
static inline vd load32(const int32_t *p) { return _mm512_cvtepi32_pd(_mm256_loadu_si256((__m256i *)p)); }
static inline vd load64(const i64 *p) { return _mm512_cvtepi64_pd(_mm512_loadu_si512(p)); }
#define DEFINE_FORWARD(name, type, load)                                                              \
    static void name(const type *p, c8 *out, long stride) {                                           \
        for (int j = 0; j < H; j++) work[j].re = load(p + 8 * j), work[j].im = load(p + 8 * (j + H)); \
        forward(out, stride);                                                                         \
    }
DEFINE_FORWARD(forward8, int8_t, load8)
DEFINE_FORWARD(forward32, int32_t, load32)
DEFINE_FORWARD(forward64, i64, load64)

// Back to integer coefficients.  max_rounding records the largest distance to an integer.
static void inverse(const c8 *in, i64 *out) {
    memcpy(work, in, sizeof work);
    for (int l = 1; l < H; l *= 2)
        for (int o = 0; o < H; o += 2 * l)
            for (int j = 0; j < l; j++) {
                c8 *p = work + o + j, *q = p + l;
                vd c = ALL(root_re[l + j]), s = ALL(root_im[l + j]);
                vd re = q->re * c + q->im * s, im = q->im * c - q->re * s;
                q->re = p->re - re, q->im = p->im - im;
                p->re += re, p->im += im;
            }
    vd worst = ALL(0);
    for (int j = 0; j < H; j++) {
        vd c = ALL(twist_re[j] / H), s = ALL(twist_im[j] / H);
        vd lo = work[j].re * c + work[j].im * s, hi = work[j].im * c - work[j].re * s;
        __m512i a = _mm512_cvtpd_epi64(lo), b = _mm512_cvtpd_epi64(hi);
        worst = _mm512_max_pd(worst, _mm512_abs_pd(lo - _mm512_cvtepi64_pd(a)));
        worst = _mm512_max_pd(worst, _mm512_abs_pd(hi - _mm512_cvtepi64_pd(b)));
        _mm512_storeu_si512(out + 8 * j, a);
        _mm512_storeu_si512(out + 8 * (j + H), b);
    }
    max_rounding = fmax(max_rounding, _mm512_reduce_max_pd(worst));
}

// Entry (row, i) of a product at embedding e is lane i % 8 of this element.
static inline c8 *entry(c8 *P, int row, int i, int e) { return P + ((long)row * MB + i / 8) * H + e; }

// Two rows of Y against n rows of Phi, at one embedding.
static inline __attribute__((always_inline)) void product_block(const c8 *y, const c8 *phi, int n, c8 *P, int row,
                                                                int i0, int e) {
    vd re0[5], im0[5], re1[5], im1[5];
    for (int j = 0; j < n; j++) re0[j] = im0[j] = re1[j] = im1[j] = ALL(0);
    for (int k = 0; k < KB; k++) {
        c8 a = y[k], b = y[KB + k];
        for (int j = 0; j < n; j++) {
            c8 f = phi[j * KB + k];
            re0[j] += a.re * f.re, re0[j] += a.im * f.im, im0[j] += a.im * f.re, im0[j] -= a.re * f.im;
            re1[j] += b.re * f.re, re1[j] += b.im * f.im, im1[j] += b.im * f.re, im1[j] -= b.re * f.im;
        }
    }
    for (int j = 0; j < n; j++) {
        int i = i0 + j;
        c8 *p = entry(P, row, i, e), *q = entry(P, row + 1, i, e);
        p->re[i % 8] = _mm512_reduce_add_pd(re0[j]), p->im[i % 8] = _mm512_reduce_add_pd(im0[j]);
        q->re[i % 8] = _mm512_reduce_add_pd(re1[j]), q->im[i % 8] = _mm512_reduce_add_pd(im1[j]);
    }
}

// P = Y Phi^* for the first rows of Y (an even number), all transformed.
// Y holds stride rows at each embedding, and Phi holds EVEN(M), taken four or five at a time.
_Static_assert(M >= 12 && K % 8 == 0, "M must be a sum of fours and fives");
static void product(const c8 *Y, int stride, int rows, const c8 *Phi, c8 *P) {
    for (int e = 0; e < H; e++)
        for (int row = 0; row < rows; row += 2) {
            const c8 *y = Y + ((long)e * stride + row) * KB, *phi = Phi + (long)e * EVEN(M) * KB;
            int i = 0;
            for (; (M - i) % 5; i += 4) product_block(y, phi + i * KB, 4, P, row, i, e);
            for (; i < M; i += 5) product_block(y, phi + i * KB, 5, P, row, i, e);
        }
}

// Arithmetic modulo Q.
static u64 Q;
static u64 power(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = (u128)a * a % Q)
        if (e & 1) r = (u128)r * a % Q;
    return r;
}
static inline i64 centered(__int128 x) {
    i64 r = x % (i64)Q;
    if (r < 0) r += Q;
    return r > (i64)Q / 2 ? r - (i64)Q : r;
}
// (hi 2^shift + lo) mod Q, in [0, Q).
static inline i64 combine(i64 hi, int shift, i64 lo) {
    double q = floor(((double)hi * (double)(1LL << shift) + (double)lo) / (double)Q);
    i64 r = (i64)(((u64)hi << shift) + (u64)lo - (u64)(i64)q * Q);
    while (r < 0) r += Q;
    while (r >= (i64)Q) r -= Q;
    return r;
}
// The representative of x modulo 2^bits in [-2^(bits-1), 2^(bits-1)).
static inline i64 low_bits(i64 x, int bits) {
    return ((x + (1LL << (bits - 1))) & ((1LL << bits) - 1)) - (1LL << (bits - 1));
}
