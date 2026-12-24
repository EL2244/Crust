/* The inner loop of a merge: expand a key from a seed and multiply it into short columns.
 *
 * The modulus is taken to be a product of primes p < 2^50 with p = 1 mod 2d, and ring elements are held
 * in evaluation form. A product of a key with L columns then splits into independent products modulo one
 * prime at one evaluation point. We handle eight points at once, one in each 64-bit lane.
 *
 * A key entry is one 64-bit word of AES-256 in counter mode, cut to the width of p. A word that is not
 * below p is drawn again under another counter, so entries are uniform. Keys are never stored.
 *
 *   carrier_kernel          compares the product with a plain reference
 *   carrier_kernel time     prints the time for each limb of the key
 */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
enum { ROWS = 4, MAX_L = 4, SPAN = 2048 }; /* SPAN products of 52-bit halves fit in 64 bits */

static __m128i round_key[15];

static __m128i expand_step(__m128i k, __m128i t) {
    k = _mm_xor_si128(k, _mm_slli_si128(k, 4));
    k = _mm_xor_si128(k, _mm_slli_si128(k, 8));
    return _mm_xor_si128(k, t);
}

#define EXPAND(i, rcon)                                                                                            \
    round_key[i] =                                                                                                 \
        expand_step(round_key[i - 2], _mm_shuffle_epi32(_mm_aeskeygenassist_si128(round_key[i - 1], rcon), 0xff)); \
    if (i < 14)                                                                                                    \
    round_key[(i + 1) % 15] =                                                                                      \
        expand_step(round_key[i - 1], _mm_shuffle_epi32(_mm_aeskeygenassist_si128(round_key[i], 0), 0xaa))

static void set_seed(const uint8_t seed[32]) {
    round_key[0] = _mm_loadu_si128((const __m128i *)seed);
    round_key[1] = _mm_loadu_si128((const __m128i *)(seed + 16));
    EXPAND(2, 1);
    EXPAND(4, 2);
    EXPAND(6, 4);
    EXPAND(8, 8);
    EXPAND(10, 16);
    EXPAND(12, 32);
    EXPAND(14, 64);
}

static __m128i aes(__m128i x) {
    x = _mm_xor_si128(x, round_key[0]);
    for (int r = 1; r < 14; r++) x = _mm_aesenc_si128(x, round_key[r]);
    return _mm_aesenclast_si128(x, round_key[14]);
}

/* The entry in one row, column and lane. The counter block is (4 * column + lane / 2, row + 2^48 * attempt). */
static uint64_t entry(uint64_t row, uint64_t column, int lane, uint64_t p, uint64_t mask) {
    for (uint64_t attempt = 0;; attempt++) {
        uint64_t w[2];
        _mm_storeu_si128((__m128i *)w, aes(_mm_set_epi64x(row + (attempt << 48), 4 * column + lane / 2)));
        if ((w[lane & 1] & mask) < p) return w[lane & 1] & mask;
    }
}

static __attribute__((noinline)) __m512i redraw(uint64_t row, uint64_t column, uint64_t p, uint64_t mask) {
    uint64_t w[8];
    for (int lane = 0; lane < 8; lane++) w[lane] = entry(row, column, lane, p, mask);
    return _mm512_loadu_si512(w);
}

/* out[r][c] = sum over j of K[row + r][j] * v[j][c] mod p, in each lane, for r < ROWS and c < L. */
static inline __attribute__((always_inline)) void block(int L, uint64_t row, size_t M, const __m512i *v, uint64_t p,
                                                        uint64_t mask, uint64_t out[ROWS][MAX_L][8]) {
    const __m512i vp = _mm512_set1_epi64(p), vmask = _mm512_set1_epi64(mask);
    const __m512i step = _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4);
    memset(out, 0, sizeof(uint64_t) * ROWS * MAX_L * 8);
    for (size_t start = 0; start < M; start += SPAN) {
        size_t end = start + SPAN < M ? start + SPAN : M;
        for (int r = 0; r < ROWS; r += 2) { /* two rows at a time keep the accumulators in registers */
            __m512i lo[2][MAX_L], hi[2][MAX_L], ctr[2];
            for (int s = 0; s < 2; s++) {
                uint64_t x = row + r + s, c = 4 * start;
                ctr[s] = _mm512_set_epi64(x, c + 3, x, c + 2, x, c + 1, x, c);
                for (int c2 = 0; c2 < L; c2++) lo[s][c2] = hi[s][c2] = _mm512_setzero_si512();
            }
            for (size_t j = start; j < end; j += 2) { /* four blocks of AES in flight; M is even */
                __m512i k[4];
                for (int i = 0; i < 4; i++) {
                    k[i] = _mm512_xor_si512(ctr[i & 1], _mm512_broadcast_i32x4(round_key[0]));
                    ctr[i & 1] = _mm512_add_epi64(ctr[i & 1], step);
                }
                for (int n = 1; n < 14; n++)
                    for (int i = 0; i < 4; i++) k[i] = _mm512_aesenc_epi128(k[i], _mm512_broadcast_i32x4(round_key[n]));
                for (int i = 0; i < 4; i++) {
                    k[i] =
                        _mm512_and_si512(_mm512_aesenclast_epi128(k[i], _mm512_broadcast_i32x4(round_key[14])), vmask);
                    if (__builtin_expect(_mm512_cmpge_epu64_mask(k[i], vp), 0))
                        k[i] = redraw(row + r + (i & 1), j + i / 2, p, mask);
                    for (int c = 0; c < L; c++) {
                        __m512i x = v[(j + i / 2) * L + c];
                        lo[i & 1][c] = _mm512_madd52lo_epu64(lo[i & 1][c], k[i], x);
                        hi[i & 1][c] = _mm512_madd52hi_epu64(hi[i & 1][c], k[i], x);
                    }
                }
            }
            for (int s = 0; s < 2; s++)
                for (int c = 0; c < L; c++) {
                    uint64_t a[8], b[8];
                    _mm512_storeu_si512(a, lo[s][c]);
                    _mm512_storeu_si512(b, hi[s][c]);
                    for (int lane = 0; lane < 8; lane++)
                        out[r + s][c][lane] = (out[r + s][c][lane] + a[lane] + ((u128)b[lane] << 52)) % p;
                }
        }
    }
}

static void product(int L, uint64_t row, size_t M, const __m512i *v, uint64_t p, uint64_t mask,
                    uint64_t out[ROWS][MAX_L][8]) {
    switch (L) { /* one specialized copy for each number of columns */
    case 1: block(1, row, M, v, p, mask, out); break;
    case 2: block(2, row, M, v, p, mask, out); break;
    case 3: block(3, row, M, v, p, mask, out); break;
    default: block(4, row, M, v, p, mask, out);
    }
}

static uint64_t *columns(size_t M, int L, uint64_t p, uint64_t mask) {
    uint64_t *v = aligned_alloc(64, M * L * 64);
    for (size_t i = 0; i < M * L * 8; i++) v[i] = entry(1ull << 40, i / 8, i % 8, p, mask);
    return v;
}

static int check(uint64_t p, int bits, size_t M) {
    uint64_t mask = (1ull << bits) - 1, out[ROWS][MAX_L][8];
    int wrong = 0;
    for (int L = 1; L <= MAX_L; L++) {
        uint64_t *v = columns(M, L, p, mask);
        product(L, 7, M, (__m512i *)v, p, mask, out);
        for (int r = 0; r < ROWS; r++)
            for (int c = 0; c < L; c++)
                for (int lane = 0; lane < 8; lane++) {
                    uint64_t sum = 0;
                    for (size_t j = 0; j < M; j++)
                        sum = (sum + (u128)entry(7 + r, j, lane, p, mask) * v[(j * L + c) * 8 + lane]) % p;
                    wrong += sum != out[r][c][lane];
                }
        free(v);
    }
    printf("modulus %llu, %zu key columns: %d wrong entries\n", (unsigned long long)p, M, wrong);
    return wrong;
}

int main(int argc, char **argv) {
    const uint64_t p = (1ull << 50) - (1ull << 14) + 1; /* a prime that is 1 mod 2048 */
    uint8_t seed[32];
    for (int i = 0; i < 32; i++) seed[i] = i;
    set_seed(seed);
    if (argc < 2) {
        /* FIPS 197, Appendix C.3 */
        static const uint8_t want[16] = {0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf,
                                         0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89};
        uint8_t in[16], got[16];
        for (int i = 0; i < 16; i++) in[i] = 0x11 * i;
        _mm_storeu_si128((__m128i *)got, aes(_mm_loadu_si128((__m128i *)in)));
        int bad = memcmp(got, want, 16) != 0;
        printf("AES-256 test vector: %s\n", bad ? "wrong" : "right");
        /* The second modulus is far below a power of two, so that redrawing is exercised. */
        bad += check(p, 50, 5000);
        bad += check(12289, 14, 5000);
        return bad != 0;
    }
    const size_t M = 8192, blocks = 4096;
    for (int L = 1; L <= MAX_L; L++) {
        uint64_t *v = columns(M, L, p, (1ull << 50) - 1), out[ROWS][MAX_L][8], sink = 0;
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (size_t b = 0; b < blocks; b++) {
            product(L, ROWS * b, M, (__m512i *)v, p, (1ull << 50) - 1, out);
            sink ^= out[0][0][0];
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double ns = (t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec);
        printf("columns %d: %.3f ns per limb of the key (check word %016llx)\n", L,
               ns / ((double)blocks * ROWS * M * 8), (unsigned long long)sink);
        free(v);
    }
    return 0;
}
