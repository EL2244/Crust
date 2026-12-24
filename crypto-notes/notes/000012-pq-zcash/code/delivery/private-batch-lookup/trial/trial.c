// the flat wallet's trial loop. For each key, each row: t = AES256_k(nu|0)[0:8]; pass iff top X bits of s t (GF(2^128))
// equal x.  gcc -O3 -march=native trial.c; ./a.out N q [control]; time on stderr
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <immintrin.h>
typedef __m128i V;
typedef uint64_t U;
static U z = 88172645463325252ULL;
static U rn() {
    z ^= z << 13;
    z ^= z >> 7;
    z ^= z << 17;
    return z;
}
static V a1(V a, V t) {
    t = _mm_shuffle_epi32(t, 0xff);
    a = _mm_xor_si128(a, _mm_slli_si128(a, 4));
    a = _mm_xor_si128(a, _mm_slli_si128(a, 8));
    return _mm_xor_si128(a, t);
}
static V a2(V a, V b) {
    V t = _mm_shuffle_epi32(_mm_aeskeygenassist_si128(a, 0), 0xaa);
    b = _mm_xor_si128(b, _mm_slli_si128(b, 4));
    b = _mm_xor_si128(b, _mm_slli_si128(b, 8));
    return _mm_xor_si128(b, t);
}
#define S(i, r)                                                  \
    k[i] = a1(k[i - 2], _mm_aeskeygenassist_si128(k[i - 1], r)); \
    if (i < 14) k[i + 1] = a2(k[i], k[i - 1]);
static void ks(V *k) { S(2, 1) S(4, 2) S(6, 4) S(8, 8) S(10, 16) S(12, 32) S(14, 64) }
static V enc(V *k, V m) {
    m = _mm_xor_si128(m, k[0]);
    for (int i = 1; i < 14; i++) m = _mm_aesenc_si128(m, k[i]);
    return _mm_aesenclast_si128(m, k[14]);
}
// bits 64..127 of s t: hi(s0 t) + lo(s1 t); the fold of bits 128+ reaches bit 70 only, below the top X <= 57
static inline V hs(V s, V t) {
    return _mm_xor_si128(_mm_clmulepi64_si128(s, t, 0x00), _mm_slli_si128(_mm_clmulepi64_si128(s, t, 0x01), 8));
}
int main(int c, char **v) {
    if (c < 3 || atoi(v[1]) < 48 || atoi(v[2]) < 1) return fputs("usage: trial N q [control], N >= 48\n", stderr), 2;
    int N = atoi(v[1]) / 16 * 16, q = atoi(v[2]), X = 27, bad = c > 3;
    V *K = aligned_alloc(64, q * 256), *nu = aligned_alloc(64, N * 16), *s = aligned_alloc(64, N * 16),
      *x = aligned_alloc(64, N * 16);
    for (int i = 0; i < q; i++) {
        K[16 * i] = _mm_set_epi64x(rn(), rn());
        K[16 * i + 1] = _mm_set_epi64x(rn(), rn());
        ks(K + 16 * i);
    }
    {
        unsigned char kk[32], p[16], o[16],
            e[16] = {0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89};
        V k[16];
        for (int i = 0; i < 32; i++) kk[i] = i;
        for (int i = 0; i < 16; i++) p[i] = 17 * i;
        k[0] = _mm_loadu_si128((V *)kk);
        k[1] = _mm_loadu_si128((V *)(kk + 16));
        ks(k);
        _mm_storeu_si128((V *)o, enc(k, _mm_loadu_si128((V *)p)));
        if (memcmp(o, e, 16)) {
            puts("FIPS-197 vector fails");
            return 1;
        }
    }
    V m = _mm_set_epi64x(~0ULL << (64 - X), 0);
    for (int i = 0; i < N; i++) {
        nu[i] = _mm_set_epi64x(0, rn());
        s[i] = _mm_set_epi64x(rn(), rn());
        V t = _mm_set_epi64x(0, rn());
        if (i % (N / 8) == 5) {
            t = enc(K + 16 * (i % q), nu[i]);
            if (bad) t = _mm_xor_si128(t, _mm_set_epi64x(0, 1));
        }
        x[i] = _mm_and_si128(hs(s[i], t), m);
    }
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    long ps = 0, tr = 0;
    for (int o = 0; o < N; o += 512) {
        int e = o + 512 < N ? o + 512 : N;
        for (int j = 0; j < q; j++) {
            V *k = K + 16 * j;
#ifdef __VAES__
            __m512i r[15], mm = _mm512_broadcast_i32x4(m);
            for (int i = 0; i < 15; i++) r[i] = _mm512_broadcast_i32x4(k[i]);
            for (int i = o; i < e; i += 16) {
                __m512i t[4];
                for (int u = 0; u < 4; u++) t[u] = _mm512_xor_si512(_mm512_load_si512(nu + i + 4 * u), r[0]);
                for (int w = 1; w < 14; w++)
                    for (int u = 0; u < 4; u++) t[u] = _mm512_aesenc_epi128(t[u], r[w]);
                for (int u = 0; u < 4; u++) {
                    __m512i y = _mm512_aesenclast_epi128(t[u], r[14]), g = _mm512_load_si512(s + i + 4 * u);
                    y = _mm512_xor_si512(_mm512_clmulepi64_epi128(g, y, 0),
                                         _mm512_bslli_epi128(_mm512_clmulepi64_epi128(g, y, 1), 8));
                    unsigned h =
                        _mm512_cmpeq_epi64_mask(_mm512_and_si512(y, mm), _mm512_load_si512(x + i + 4 * u)) & 0xaa;
                    if (h)
                        for (int w = 0; w < 4; w++)
                            if (h >> (2 * w + 1) & 1) {
                                ps++;
                                int d = i + 4 * u + w;
                                tr += d % (N / 8) == 5 && d % q == j;
                            }
                }
            }
#else
            for (int i = o; i < e; i += 8) {
                V t[8];
                for (int u = 0; u < 8; u++) t[u] = _mm_xor_si128(nu[i + u], k[0]);
                for (int w = 1; w < 14; w++) {
                    V r = k[w];
                    for (int u = 0; u < 8; u++) t[u] = _mm_aesenc_si128(t[u], r);
                }
                for (int u = 0; u < 8; u++) {
                    V y = _mm_xor_si128(hs(s[i + u], _mm_aesenclast_si128(t[u], k[14])), x[i + u]);
                    if (_mm_testz_si128(y, m)) {
                        ps++;
                        int d = i + u;
                        tr += d % (N / 8) == 5 && d % q == j;
                    }
                }
            }
#endif
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    double t = b.tv_sec - a.tv_sec + 1e-9 * (b.tv_nsec - a.tv_nsec);
    fprintf(stderr, "%.2f s, %.2f ns a trial\n", t, t / N / q * 1e9);
    printf("N %d q %d: passes %ld (chance mean %.1f), planted found %ld of 8%s\n", N, q, ps, (double)N * q / (1 << X),
           tr, bad ? " (control: one bit off)" : "");
}
