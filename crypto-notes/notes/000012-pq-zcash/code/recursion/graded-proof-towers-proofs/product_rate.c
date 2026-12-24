// gcc -O3 -march=native product_rate.c -lm -o product_rate
// Products in GF(2^128) per second on one core, four to a 512-bit register (AVX-512 with VPCLMULQDQ), and the gates per
// second at 2^14 a product.
#include <immintrin.h>
#include <math.h>
#include <stdio.h>
#include <time.h>

static inline __m512i mul(__m512i x, __m512i y) {
    const __m512i p = _mm512_set1_epi64(0x87);
    __m512i lo = _mm512_clmulepi64_epi128(x, y, 0), hi = _mm512_clmulepi64_epi128(x, y, 0x11);
    __m512i mid =
        _mm512_clmulepi64_epi128(x, y, 1) ^ _mm512_clmulepi64_epi128(x, y, 0x10) ^ _mm512_clmulepi64_epi128(hi, p, 1);
    hi ^= _mm512_bsrli_epi128(mid, 8);
    return lo ^ _mm512_bslli_epi128(mid, 8) ^ _mm512_clmulepi64_epi128(hi, p, 0);
}

int main(void) {
    enum { LANES = 8 };
    const long rounds = 100000000;
    __m512i a[LANES], y = _mm512_set_epi64(3, 5, 7, 11, 13, 17, 19, 23), sum = _mm512_setzero_si512();
    for (int i = 0; i < LANES; i++) a[i] = _mm512_set1_epi64(i + 2);
    struct timespec s, e;
    clock_gettime(CLOCK_MONOTONIC, &s);
    for (long r = 0; r < rounds; r++)
        for (int i = 0; i < LANES; i++) a[i] = mul(a[i], y);
    clock_gettime(CLOCK_MONOTONIC, &e);
    for (int i = 0; i < LANES; i++) sum ^= a[i];
    double rate = 4.0 * LANES * rounds / (e.tv_sec - s.tv_sec + 1e-9 * (e.tv_nsec - s.tv_nsec));
    printf("products a second 2^%.2f, gates a second 2^%.2f (check %llx)\n", log2(rate), log2(rate) + 14,
           (unsigned long long)_mm512_reduce_add_epi64(sum));
}
