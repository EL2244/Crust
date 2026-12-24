// The model's unit of work: one SHA-256 compression, here with 16 independent inputs in the lanes of AVX-512 registers.
// usage: sha_unit [time]
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
typedef __m512i V;
#define A _mm512_add_epi32
#define R _mm512_ror_epi32
#define T(a, b, c, f) _mm512_ternarylogic_epi32(a, b, c, f)
static uint32_t K[64], H[8];
static uint32_t root(int p, int k) {   // first 32 fractional bits of the k-th root of p
    unsigned __int128 x = 0, t = (unsigned __int128)p << 32 * k;
    for (int b = 36; b >= 0; b--) { unsigned __int128 y = x | (unsigned __int128)1 << b; if ((k == 2 ? y * y : y * y * y) <= t) x = y; }
    return x;
}
static void compress(V *s, const uint32_t *in) {   // in: 16 blocks of 64 bytes, one after another
    V w[16], v[8], ix = _mm512_mullo_epi32(_mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0), _mm512_set1_epi32(16));
    V sw = _mm512_broadcast_i32x4(_mm_set_epi8(12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3));
    for (int i = 0; i < 16; i++) w[i] = _mm512_shuffle_epi8(_mm512_i32gather_epi32(ix, in + i, 4), sw);
    for (int i = 0; i < 8; i++) v[i] = s[i];
#pragma GCC unroll 64
    for (int i = 0; i < 64; i++) {
#define v(j) v[(j - i) & 7]
        if (i >= 16) {
            V a = w[(i + 1) & 15], b = w[(i + 14) & 15];
            w[i & 15] = A(A(w[i & 15], w[(i + 9) & 15]), A(T(R(a, 7), R(a, 18), _mm512_srli_epi32(a, 3), 0x96), T(R(b, 17), R(b, 19), _mm512_srli_epi32(b, 10), 0x96)));
        }
        V t = A(A(v(7), T(R(v(4), 6), R(v(4), 11), R(v(4), 25), 0x96)), A(T(v(4), v(5), v(6), 0xca), A(w[i & 15], _mm512_set1_epi32(K[i]))));
        v(3) = A(v(3), t);
        v(7) = A(t, A(T(R(v(0), 2), R(v(0), 13), R(v(0), 22), 0x96), T(v(0), v(1), v(2), 0xe8)));
    }
    for (int i = 0; i < 8; i++) s[i] = A(s[i], v[i]);
}
static uint32_t buf[1 << 18];
int main(int argc, char **argv) {
    for (int p = 2, n = 0; n < 64; p++) { int d = 2; while (p % d) d++; if (d == p) { K[n] = root(p, 3); if (n < 8) H[n] = root(p, 2); n++; } }
    V s[8]; for (int i = 0; i < 8; i++) s[i] = _mm512_set1_epi32(H[i]);
    buf[0] = 0x80636261; buf[15] = 0x18000000; compress(s, buf);   // "abc" in lane 0
    printf("SHA-256(abc) "); for (int i = 0; i < 8; i++) printf("%08x", (uint32_t)_mm512_cvtsi512_si32(s[i])); printf("\n");
    if (argc < 2) return (uint32_t)_mm512_cvtsi512_si32(s[0]) != 0xba7816bf || (uint32_t)_mm512_cvtsi512_si32(s[7]) != 0xf20015ad;
    struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a);
    for (int r = 0; r < 4000; r++) for (int i = 0; i < 1 << 18; i += 256) compress(s, buf + i);
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("ns per compression %.1f (%x)\n", ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec) / (4000. * 1024 * 16), (uint32_t)_mm512_cvtsi512_si32(s[0]));
}
