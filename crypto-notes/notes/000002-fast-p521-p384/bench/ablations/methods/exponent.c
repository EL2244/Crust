/* The sign of a digit in the exponent of a double, with AVX2, for public data only (chapter 5): a y-coordinate of a
 * table for P-384, eight limbs v < 2^48 in each of four lanes, becomes s v + b for a sign s and a bias 0 <= b < 2^52.
 * The word 0x4330 or 0xc330 on top of v gives the double s(2^52 + v), and one addition of b - s 2^52 is exact in every
 * rounding mode. The usual way takes four operations (exponent, subtraction of 2^52, sign, bias), or three if a
 * multiply-add by s applies sign and bias. Each form also stores its limbs, which can bound the shortest. */
// needs: avx2 fma
// flags: -mavx2 -mfma -ffp-contract=off -frounding-math
#include "check.h"
#include <fenv.h>
#include <immintrin.h>

enum { COUNT = 16 };
static __m256i table[COUNT][8], minus[COUNT]; /* minus: all ones in lanes with a negative digit */
static __m256d out[COUNT][8], bias;
#define TOP _mm256_set1_epi64x(0x4330ll << 48)
#define SIGN _mm256_set1_epi64x(1ull << 63)

__attribute__((noinline)) static void usual_plain(void) {
  for (int i = 0; i < COUNT; i++) {
    __m256d sign = _mm256_castsi256_pd(minus[i] & SIGN);
#pragma GCC unroll 8
    for (int j = 0; j < 8; j++) out[i][j] = _mm256_xor_pd(_mm256_castsi256_pd(table[i][j] | TOP) - _mm256_set1_pd(0x1p52), sign) + bias;
  }
}
__attribute__((noinline)) static void fused_plain(void) {
  for (int i = 0; i < COUNT; i++) {
    __m256d s = _mm256_xor_pd(_mm256_set1_pd(1), _mm256_castsi256_pd(minus[i] & SIGN));
#pragma GCC unroll 8
    for (int j = 0; j < 8; j++) out[i][j] = _mm256_fmadd_pd(_mm256_castsi256_pd(table[i][j] | TOP) - _mm256_set1_pd(0x1p52), s, bias);
  }
}
__attribute__((noinline)) static void exponent_plain(void) {
  for (int i = 0; i < COUNT; i++) {
    __m256i top = TOP | (minus[i] & SIGN);
    __m256d more = bias - _mm256_castsi256_pd(SPOIL(1) ? TOP : top);
#pragma GCC unroll 8
    for (int j = 0; j < 8; j++) out[i][j] = _mm256_castsi256_pd(table[i][j] | top) + more;
  }
}
#define RUN(f) static void f##_run(void) { for (int n = 0; n < 600; n++) f##_plain(); }
RUN(usual) RUN(fused) RUN(exponent)

static void fill(int t) {
  bias = _mm256_set1_pd(limb(t / 2, 0, (1ll << (52 + SPOIL(2))) - 1));
  for (int i = 0; i < COUNT; i++) for (int j = 0; j < 8; j++) for (int l = 0; l < 4; l++) table[i][j][l] = limb(t, 0, (1ll << 48) - 1), minus[i][l] = -(random_word() & 1);
}
static void test(void) {
  static const int mode[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
  void (*form[3])(void) = {usual_plain, fused_plain, exponent_plain};
  for (int t = 0; t < 3000; t++) {
    fesetround(mode[t / 8 % 4]), fill(t);
    for (int k = 0; k < 3; k++) {
      form[k]();
      for (int i = 0; i < COUNT; i++) for (int j = 0; j < 8; j++) for (int l = 0; l < 4; l++)
        expect((int64_t)out[i][j][l] == (minus[i][l] ? -table[i][j][l] : table[i][j][l]) + (int64_t)bias[l], "signed limb", t);
    }
  }
  fesetround(FE_TONEAREST);
}
static void timing(void) {
  fill(8);
  RACE("sign in the exponent", "P-384", "AVX2", "coordinate", {"four operations", usual_run, 600 * COUNT * 4}, {"three operations", fused_run, 600 * COUNT * 4},
       {"two operations", exponent_run, 600 * COUNT * 4});
}
