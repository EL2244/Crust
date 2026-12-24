// Time of one Keccak-f[1600] permutation when eight run side by side in AVX-512 registers.
// The result is checked against the first lane of the permutation of the zero state.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

static const uint64_t RC[24] = {0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
                                0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
                                0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
                                0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
                                0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
                                0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
static const int ROT[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                            25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};

#define XOR3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define CHI(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0xd2)

static void permute(__m512i a[25]) {
    for (int round = 0; round < 24; round++) {
        __m512i c[5], r[5], b[25];
#pragma GCC unroll 5
        for (int x = 0; x < 5; x++) c[x] = XOR3(XOR3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
#pragma GCC unroll 5
        for (int x = 0; x < 5; x++) r[x] = _mm512_rol_epi64(c[x], 1);
#pragma GCC unroll 25
        for (int i = 0; i < 25; i++) {
            int x = i % 5, y = i / 5;
            b[y + 5 * ((2 * x + 3 * y) % 5)] =
                _mm512_rolv_epi64(XOR3(a[i], c[(x + 4) % 5], r[(x + 1) % 5]), _mm512_set1_epi64(ROT[i]));
        }
#pragma GCC unroll 25
        for (int i = 0; i < 25; i++) {
            int x = i % 5, row = i - x;
            a[i] = CHI(b[i], b[row + (x + 1) % 5], b[row + (x + 2) % 5]);
        }
        a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(RC[round]));
    }
}

int main(void) {
    __m512i a[25];
    uint64_t lane[8];
    for (int i = 0; i < 25; i++) a[i] = _mm512_setzero_si512();
    permute(a);
    _mm512_storeu_si512(lane, a[0]);
    if (lane[0] != 0xf1258f7940e1dde7) {
        printf("test vector FAILS\n");
        return 1;
    }
    printf("test vector matches\n");
    const long batches = 20000000;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (long i = 0; i < batches; i++) permute(a);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    _mm512_storeu_si512(lane, a[0]);
    double ns = (t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec);
    printf("%.0f ns per permutation (last lane %016lx)\n", ns / (8.0 * batches), (unsigned long)lane[7]);
}
