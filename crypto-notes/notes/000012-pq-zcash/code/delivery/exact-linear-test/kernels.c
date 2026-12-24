// Rates of the server's four kernels for Appendix D, on one core with AVX-512, modulo Q = 63 * 2^21 + 1.
// kernels.sh builds and runs it.
// The three arithmetic kernels are checked against plain arithmetic (the hash is not); rates go to stdout in millions a
// second.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "blake3.h"
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m512i V;
#define Q 132120577u
#define NONRES 5 // X^6 - 5 is irreducible modulo Q
static u64 st = 88172645463325252ull;
static u32 rnd(void) {
    st ^= st << 13;
    st ^= st >> 7;
    st ^= st << 17;
    return st % Q;
}
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static u32 mul(u64 a, u64 b) { return a * b % Q; }
static u32 pw(u32 a, u64 e) {
    u32 r = 1;
    for (; e; e >>= 1, a = mul(a, a))
        if (e & 1) r = mul(r, a);
    return r;
}
static u32 *buf(size_t n) {
    u32 *p = aligned_alloc(64, 4 * n);
    for (size_t i = 0; i < n; i++) p[i] = rnd();
    return p;
}
static void check(int ok, const char *s) {
    if (!ok) {
        printf("%s: wrong result\n", s);
        exit(1);
    }
}
static u32 QI;              // Q^-1 mod 2^32
static inline V redc(V x) { // x 2^-32 mod Q for x < 2^32 Q, in 64-bit lanes
    V m = _mm512_mul_epu32(x, _mm512_set1_epi64(QI));
    V r = _mm512_srai_epi64(_mm512_sub_epi64(x, _mm512_mul_epu32(m, _mm512_set1_epi64(Q))), 32);
    return _mm512_mask_add_epi64(r, _mm512_movepi64_mask(r), r, _mm512_set1_epi64(Q));
}
// 1. Products in the transform domain: G groups of clues, J = 192 digit polynomials each, against the keys of W wallets
// served together.
enum { J = 192, G = 128, W = 8, S = 128 }; // S blocks of 16 slots
static void mac(const u32 *d, const u32 *k, u32 *o) {
    for (int s = 0; s < S; s++)
        for (int g = 0; g < G; g += 2)
            for (int w = 0; w < W; w += 4) {
                V a[2][4][2];
                for (int i = 0; i < 16; i++) ((V *)a)[i] = _mm512_setzero_si512();
                const V *D = (const V *)d + ((size_t)s * G + g) * J, *K = (const V *)k + ((size_t)s * W + w) * J;
                for (int j = 0; j < J; j++) {
                    V x0 = D[j], x1 = D[J + j], y0 = _mm512_srli_epi64(x0, 32), y1 = _mm512_srli_epi64(x1, 32);
                    for (int i = 0; i < 4; i++) {
                        V c = K[i * J + j], e = _mm512_srli_epi64(c, 32);
                        a[0][i][0] = _mm512_add_epi64(a[0][i][0], _mm512_mul_epu32(x0, c));
                        a[0][i][1] = _mm512_add_epi64(a[0][i][1], _mm512_mul_epu32(y0, e));
                        a[1][i][0] = _mm512_add_epi64(a[1][i][0], _mm512_mul_epu32(x1, c));
                        a[1][i][1] = _mm512_add_epi64(a[1][i][1], _mm512_mul_epu32(y1, e));
                    }
                }
                V c32 = _mm512_set1_epi64((1ull << 32) % Q), lo = _mm512_set1_epi64(0xffffffffu);
                for (int b = 0; b < 2; b++)
                    for (int i = 0; i < 4; i++) {
                        V r[2];
                        for (int h = 0; h < 2; h++) {
                            V x = a[b][i][h]; // fold the top word, then reduce: the sum times 2^-32
                            r[h] = redc(_mm512_add_epi64(_mm512_mul_epu32(_mm512_srli_epi64(x, 32), c32),
                                                         _mm512_and_si512(x, lo)));
                        }
                        ((V *)o)[((size_t)s * G + g + b) * W + w + i] =
                            _mm512_or_si512(r[0], _mm512_slli_epi64(r[1], 32));
                    }
            }
}
// 2. Sixteen interleaved cyclic transforms of length 2^18, radix 2, twiddles in Montgomery form, output in bit-reversed
// order.
enum { LG = 18, N = 1 << LG };
static inline V mulm(V a, V w) {
    return _mm512_or_si512(redc(_mm512_mul_epu32(a, w)),
                           _mm512_slli_epi64(redc(_mm512_mul_epu32(_mm512_srli_epi64(a, 32), w)), 32));
}
static void ntt(V *a, int n, const u32 *tw, int stride) { // decimation in frequency, depth first
    V q = _mm512_set1_epi32(Q);
    int h = n / 2;
    for (int i = 0; i < h; i++) {
        V x = a[i], y = a[i + h], s = _mm512_add_epi32(x, y), d = _mm512_sub_epi32(x, y);
        a[i] = _mm512_min_epu32(s, _mm512_sub_epi32(s, q));
        a[i + h] = mulm(_mm512_min_epu32(d, _mm512_add_epi32(d, q)), _mm512_set1_epi64(tw[(size_t)i * stride]));
    }
    if (h > 1) {
        ntt(a, h, tw, 2 * stride);
        ntt(a + h, h, tw, 2 * stride);
    }
}
// 3. Products in the extension of degree 6, eight at a time; coefficient i of element e is at [e / 8][i][e % 8].
static void ext(const u32 *a, const u32 *b, u32 *c, size_t n) {
    for (size_t e = 0; e < n / 8; e++) {
        V x[6], y[6], z[6];
        for (int i = 0; i < 6; i++) {
            x[i] = _mm512_cvtepu32_epi64(*(const __m256i *)(a + 48 * e + 8 * i));
            y[i] = _mm512_cvtepu32_epi64(*(const __m256i *)(b + 48 * e + 8 * i));
            z[i] = _mm512_add_epi64(y[i], _mm512_slli_epi64(y[i], 2));
        } // 5 y, below 2^30
        for (int k = 0; k < 6; k++) {
            V t = _mm512_setzero_si512();
            for (int i = 0; i < 6; i++)
                t = _mm512_add_epi64(t, _mm512_mul_epu32(x[i], i <= k ? y[k - i] : z[k + 6 - i]));
            *(__m256i *)(c + 48 * e + 8 * k) = _mm512_cvtepi64_epi32(redc(t));
        }
    }
}
int main(void) {
    QI = 1;
    for (int i = 0; i < 5; i++) QI *= 2 - Q * QI;
    u32 R = (1ull << 32) % Q, Ri = pw(R, Q - 2);
    double t;
    check(pw(NONRES, (Q - 1) / 2) != 1 && pw(NONRES, (Q - 1) / 3) != 1, "nonresidue");
    {
        u32 *d = buf((size_t)S * G * J * 16), *k = buf((size_t)S * W * J * 16), *o = buf((size_t)S * G * W * 16);
        t = now();
        for (int r = 0; r < 4; r++) mac(d, k, o);
        t = now() - t;
        u64 x = 0;
        for (int j = 0; j < J; j++)
            x = (x + mul(d[((77ul * G + 5) * J + j) * 16 + 3], k[((77ul * W + 6) * J + j) * 16 + 3])) % Q;
        check(o[((77ul * G + 5) * W + 6) * 16 + 3] == mul(x, Ri), "mac");
        printf("mac %.0f M/s\n", 4e-6 * S * G * J * 16 * W / t);
        free(d);
        free(k);
        free(o);
    }
    {
        u32 *a = buf((size_t)N * 16), *tw = malloc(2 * N), w = pw(NONRES, (Q - 1) >> LG), x = R;
        u64 y = 0, p = 1;
        check(pw(w, N / 2) == Q - 1, "root");
        for (int i = 0; i < N / 2; i++, x = mul(x, w)) tw[i] = x;
        for (int i = 0; i < N; i++, p = mul(p, w)) y = (y + mul(a[16 * i + 9], p)) % Q; // output 1 sits at index N / 2
        ntt((V *)a, N, tw, 1);
        check(a[16 * (N / 2) + 9] == y, "ntt");
        t = now();
        for (int r = 0; r < 8; r++) ntt((V *)a, N, tw, 1);
        t = now() - t;
        printf("butterfly %.0f M/s\n", 8e-6 * 16 * (N / 2) * LG / t);
        free(a);
        free(tw);
    }
    {
        size_t n = 1 << 20;
        u32 *a = buf(6 * n), *b = buf(6 * n), *c = buf(6 * n);
        t = now();
        for (int r = 0; r < 20; r++) ext(a, b, c, n);
        t = now() - t;
        u64 x = 0;
        for (int i = 0; i < 6; i++) x = (x + mul(mul(a[8 * i + 2], b[8 * ((8 - i) % 6) + 2]), i <= 2 ? 1 : NONRES)) % Q;
        check(c[8 * 2 + 2] == mul(x, Ri), "ext");
        printf("ext %.0f M/s\n", 20e-6 * n / t);
        free(a);
        free(b);
        free(c);
    }
    {
        size_t n = 1 << 24;
        u32 *a = buf(n);
        uint8_t h[32];
        blake3_hasher s; // bytes a second, on 16 kB inputs, which fill the lanes as a batch of columns does
        t = now();
        for (int r = 0; r < 4; r++)
            for (size_t i = 0; i < n; i += 4096) {
                blake3_hasher_init(&s);
                blake3_hasher_update(&s, a + i, 16384);
                blake3_hasher_finalize(&s, h, 32);
                a[i] ^= h[0];
            }
        t = now() - t;
        printf("hash %.0f M/s\n", 16e-6 * n / t);
    }
}
