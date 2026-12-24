// gcc -O3 -march=native symbol.c -o symbol
// Time of one symbol by Horner's rule, best of 20 runs: over GF(2^128), and over a degree-4 extension of a
// 40-bit prime field, where a random 4x4 matrix stands in for multiplication by the point.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#include <wmmintrin.h>
#include <emmintrin.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static inline __m128i mul(__m128i a, __m128i b) {
    __m128i l = _mm_clmulepi64_si128(a, b, 0), h = _mm_clmulepi64_si128(a, b, 0x11),
            m = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 1), _mm_clmulepi64_si128(a, b, 0x10));
    l = _mm_xor_si128(l, _mm_slli_si128(m, 8));
    h = _mm_xor_si128(h, _mm_srli_si128(m, 8));
    __m128i p = _mm_set_epi64x(0, 0x87);
    __m128i t = _mm_clmulepi64_si128(h, p, 1);
    l = _mm_xor_si128(l, _mm_slli_si128(t, 8));
    h = _mm_xor_si128(h, _mm_srli_si128(t, 8));
    return _mm_xor_si128(l, _mm_clmulepi64_si128(h, p, 0));
}
static double now() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
#define Q ((1ULL << 40) - 87)
static inline u64 red(u128 x) {
    x = (x >> 40) * 87 + (x & ((1ULL << 40) - 1));
    u64 y = (u64)x;
    y = (y >> 40) * 87 + (y & ((1ULL << 40) - 1));
    return y >= Q ? y - Q : y;
}
int main() {
    for (int lk = 16; lk <= 18; lk += 2) {
        int k = 1 << lk;
        u64 *b = aligned_alloc(64, k * 32);
        for (int i = 0; i < 4 * k; i++) b[i] = (((u64)rand() << 31) ^ rand()) % Q;
        double best = 1e9;
        __m128i a = _mm_set_epi64x(rand(), rand()), s = a;
        for (int r = 0; r < 20; r++) {
            double t = now();
            for (int i = 0; i < k; i++) s = _mm_xor_si128(mul(s, a), ((__m128i *)b)[i]);
            t = now() - t;
            if (t < best) best = t;
        }
        printf("k=2^%d GF(2^128) %.3f ms (%llx)\n", lk, best, (unsigned long long)_mm_cvtsi128_si64(s));
        u64 M[4][4], v[4] = {1, 2, 3, 4};
        for (int i = 0; i < 16; i++) M[i / 4][i % 4] = b[i];
        best = 1e9;
        for (int r = 0; r < 20; r++) {
            double t = now();
            for (int i = 0; i < k; i++) {
                u64 w[4];
                for (int j = 0; j < 4; j++)
                    w[j] = red((u128)M[j][0] * v[0] + (u128)M[j][1] * v[1] + (u128)M[j][2] * v[2] +
                               (u128)M[j][3] * v[3] + b[4 * i + j]);
                for (int j = 0; j < 4; j++) v[j] = w[j];
            }
            t = now() - t;
            if (t < best) best = t;
        }
        printf("k=2^%d degree 4 over a 40-bit prime (4x4 matrix step) %.3f ms (%llx)\n", lk, best,
               (unsigned long long)v[0]);
    }
}
