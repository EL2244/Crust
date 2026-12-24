/* The digits of a comb as a transposition (chapter 5). The comb has eight columns and eight tables of eight teeth, so
 * that byte u of word t of the recoded scalar holds tooth u of table t for the eight columns. Byte j of digits[t] is
 * the digit of column j: seven bits of index, complemented where the top tooth is 0, and in bit 7 the sign minus.
 * Compilers may put the plain forms in 128-bit vectors. The times include a call, which is most of those in 512 bits. */
// needs: avx2 avx512bw gfni
#include "check.h"
#include <immintrin.h>

#define PLAIN __attribute__((noinline))
#define UNROLL _Pragma("GCC unroll 8")
#define ONES 0x0101010101010101
static uint64_t scalar[8] __attribute__((aligned(64))), digits[8] __attribute__((aligned(64)));

/* signs turns eight bytes of teeth into digits. */
static inline uint64_t signs(uint64_t x) { return x ^ (~x >> 7 & ONES) * 127 ^ ONES << 7; }

PLAIN static void bits(void) {
  for (int t = 0; t < 8; t++) {
    uint64_t x = 0;
    UNROLL for (int j = 0; j < 8; j++)
      UNROLL for (int u = 0; u < 8; u++) x |= (scalar[t] >> (8 * u + j) & 1) << (8 * j + u);
    digits[t] = signs(x);
  }
}
PLAIN static void gather(void) { /* a product moves bit 8u to bit 56 + u */
  for (int t = 0; t < 8; t++) {
    uint64_t x = 0;
    UNROLL for (int j = 0; j < 8; j++) x |= (scalar[t] >> j & ONES) * 0x0102040810204080 >> 56 << 8 * j;
    digits[t] = signs(x);
  }
}
PLAIN static void spread(void) { /* a product moves bit j of four to bit 8j, as the C implementation does on 16 bits */
  for (int t = 0; t < 8; t++) {
    uint64_t x = 0;
    UNROLL for (int u = 0; u < 8; u++)
      UNROLL for (int j = 0; j < 8; j += 4) x |= ((scalar[t] >> (8 * u + j) & 15) * 0x204081 & 0x01010101) << (8 * j + u);
    digits[t] = signs(x);
  }
}
/* Bit 8u + j goes to 8j + u, so the three bits of u trade places with those of j, one pair at a time. For the pair of
 * weight s = 1, 2, 4 only the places where the two bits differ move: one with s in j and not in u changes with the place
 * 8s - s higher, which has s in u and not in j. STRIPES(n) is n ones, n zeros and so on from bit 0: the places without n.
 * EXCHANGE swaps the bits under mask with those distance higher; it is a macro in order to take words and vectors. */
#define STRIPES(n) (~0ull / ((1ull << (n)) + 1))
#define EXCHANGE(word, mask, distance) \
  do { __typeof__(word) differ = (word ^ word >> (distance)) & (mask); word ^= differ ^ differ << (distance); } while (0)
#define TRADE(word, s) EXCHANGE(word, ~STRIPES(s) & STRIPES(8 * (s)), 8 * (s) - (s))
#define TRANSPOSE(word) do { TRADE(word, 1); TRADE(word, SPOIL(1) ? 1 : 2); TRADE(word, 4); } while (0)
PLAIN static void swaps(void) {
  for (int t = 0; t < 8; t++) {
    uint64_t x = scalar[t];
    TRANSPOSE(x);
    digits[t] = signs(x);
  }
}
typedef uint64_t eight __attribute__((vector_size(64), may_alias));
__attribute__((noinline, target("avx512bw"))) static void swaps512(void) {
  eight x = *(eight *)scalar;
  TRANSPOSE(x);
  eight d = ~x >> 7 & ONES;
  *(eight *)digits = x ^ ((d << 7) - d) ^ (uint64_t)ONES << 7;
}
__attribute__((noinline, target("avx2"))) static void compare(void) { /* vpmovmskb reads a bit of 32 bytes: four columns */
  __m256i low = _mm256_set_epi64x(ONES << 3, ONES << 2, ONES << 1, ONES), high = _mm256_slli_epi64(low, 4);
  for (int t = 0; t < 8; t++) {
    __m256i x = _mm256_set1_epi64x(scalar[t]);
    uint32_t a = _mm256_movemask_epi8(_mm256_cmpeq_epi8(x & low, low)), b = _mm256_movemask_epi8(_mm256_cmpeq_epi8(x & high, high));
    digits[t] = signs(a | (uint64_t)b << 32);
  }
}
/* gf2p8affineqb(x, A, c): bit i of a byte of the result is the parity of x and byte 7 - i of A, plus bit i of c.
 * With A the scalar and x = 2^j it is tooth 7 - i of column j. A second map restores the order and sets the signs. */
__attribute__((noinline, target("avx512bw,gfni"))) static void affine(void) {
  __m512i x = _mm512_gf2p8affine_epi64_epi8(_mm512_set1_epi64(0x8040201008040201), *(__m512i *)scalar, 0);
  *(__m512i *)digits = _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(0x8141211109050301), SPOIL(2) ? 0x7f : 0xff);
}

static const struct form forms[] = {{"bit by bit", bits, 0}, {"a product gathers the teeth", gather, 0}, {"a product spreads a tooth", spread, 0},
  {"three masked swaps", swaps, 0}, {"compare and vpmovmskb", compare, 0}, {"gf2p8affineqb in 512 bits", affine, 0},
  {"three masked swaps in 512 bits", swaps512, 0}};

static void test(void) {
  for (int i = 0; i < 512 + 512 + 1000; i++) { /* one bit set, one bit clear, random */
    for (int t = 0; t < 8; t++) scalar[t] = i < 512 ? 0 : i < 1024 ? ~0ull : random_word();
    if (i < 1024) scalar[i / 64 % 8] ^= 1ull << i % 64;
    for (int f = 0; f < 7; f++) {
      memset(digits, 0x55, sizeof digits);
      forms[f].run();
      for (int d = 0; d < 64; d++) { /* the signed sum of the teeth, tooth u counting 2^u */
        int digit = digits[d / 8] >> d % 8 * 8 & 255, value = 128, want = 0;
        for (int u = 0; u < 7; u++) value += digit >> u & 1 ? 1 << u : -(1 << u);
        for (int u = 0; u < 8; u++) want += scalar[d / 8] >> (8 * u + d % 8) & 1 ? 1 << u : -(1 << u);
        expect((digit & 128 ? -value : value) == want, forms[f].name, i);
      }
    }
  }
}

#define LOOP(f, n) static void loop##f(void) { for (int i = 0; i < n; i++) forms[f].run(); }
LOOP(0, 100) LOOP(1, 500) LOOP(2, 200) LOOP(3, 1000) LOOP(4, 1000) LOOP(5, 10000) LOOP(6, 5000)
static void timing(void) {
  RACE("digits", "", "x86-64", "64 digits", {forms[0].name, loop0, 100}, {forms[1].name, loop1, 500}, {forms[2].name, loop2, 200},
       {forms[3].name, loop3, 1000}, {forms[4].name, loop4, 1000}, {forms[6].name, loop6, 5000}, {forms[5].name, loop5, 10000});
}
