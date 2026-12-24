/* Inversions without IFMA: the update in signed limbs, in words with the signs kept aside and in AVX2 lanes; pairs of
 * inversions, modulo p and modulo n, with the steps in two chains of general registers or in vector lanes, and the update in words. */
// needs: x86_64 avx2 bmi2
// flags: -mavx2 -mbmi2 -fwrapv -Wno-psabi
#include "invert.h"

/* The step in 32-bit lanes with one column, in 128 bits (cut = 25): A = (64 f, v) and G = (128 g, 2 r) for each inversion. */
INLINE void narrow_begin(chains *s, int cut, const i64 *f, const i64 *g) {
  s->a1 = _mm_setr_epi32(64 * f[0], 0, 64 * f[1], 0), s->g1 = _mm_setr_epi32(128 * g[0], 2 << 25, 128 * g[1], 2 << 25), s->z1 = _mm_set1_epi32(1);
}
INLINE void narrow_step(chains *s, int j) {
  __m128i odd = _mm_shuffle_epi8(s->g1, _mm_setr_epi32(0x00808080, 0x00808080, 0x08808080, 0x08808080));
  __m128i w = _mm_sign_epi32(s->z1, odd), h = _mm_srai_epi32(s->g1, 1);
  s->g1 = _mm_add_epi32(h, _mm_sign_epi32(s->a1, w));
  s->a1 = _mm_castps_si128(_mm_blendv_ps(_mm_castsi128_ps(s->a1), _mm_castsi128_ps(h), _mm_castsi128_ps(w)));
  s->z1 = _mm_add_epi32(_mm_max_epu32(s->z1, w), _mm_set1_epi32(2));
  PINV(s->g1);
}
INLINE void narrow_hand_over(chains *s, int cut, ends *e) {
  __m128i gamma = {e[0].gamma, e[SPOIL(10) ? 0 : 1].gamma}, a = s->a1, g = s->g1;
  __m128i x = a + _mm_mul_epu32(_mm_shuffle_epi32(a, 0xf5), gamma), y = g + _mm_mul_epu32(_mm_shuffle_epi32(g, 0xf5), gamma);
  s->a1 = _mm_srai_epi32(_mm_slli_epi32(x, 1), 1) & (i64)ones(32), s->g1 = _mm_blend_epi32(y, _mm_set1_epi32(2 << 25), 10);
  UNROLL for (int w = 0; w < 2; w++) e[w].f1 = (int32_t)a[w] >> 6, e[w].g1 = (int32_t)g[w] >> 7, e[w].p.v = a[w] >> 32, e[w].p.r = g[w] >> 33;
}
static const engine narrow_lanes = {narrow_begin, narrow_step, narrow_hand_over, 2, 1, 1, 0};

/* Period-three steps in 64-bit lanes, three deep (cut <= 30). The first lane of a half decides, A = 2^30 f and G = 2^31 g. The second
 * carries both columns, A = 2^32 u + v and G = 2^33 q + 2 r at the end. G is held 2^63 larger, and A 2^62, so that a logical shift
 * halves. Each 32-bit lane of z holds 2^31 + c. */
#define BIAS ((u64)1 << 62)
#define PAIRS(a, b) ((v4){a, b, a, b})
INLINE void long_begin(chains *s, int cut, const i64 *f, const i64 *g) {
  s->a = (v4){f[0] << 30, (i64)1 << (32 + cut), f[1] << 30, (i64)1 << (32 + cut)} + (i64)BIAS;
  s->g = (v4){g[0] << 31, (i64)2 << cut, g[1] << 31, (i64)2 << cut} + (i64)(2 * BIAS), s->z = _mm256_set1_epi32(1u << 31);
}
INLINE void long_step(chains *s, int j) {
  v4 odd = _mm256_shuffle_epi32(s->g, 0), h = _mm256_srli_epi64(s->g, 1), t = BLEND(_mm256_set1_epi64x(BIAS), s->a, odd), w = odd & s->z;
  s->g = j % 3 == 2 ? h + t : (h ^ (i64)(2 * BIAS)) - t;
  if (j % 3 != (SPOIL(11) ? 2 : 1)) s->minus = _mm256_sub_epi32((v4){0}, s->z); /* a step without increment leaves it valid for the next */
  if (j % 3) s->z = _mm256_add_epi32(s->z, _mm256_set1_epi32(1));
  s->a = BLEND(s->a, h, w), s->z = BLEND(s->z, s->minus, w);
  PINV(s->g);
}
INLINE void long_hand_over(chains *s, int cut, ends *e) {
  /* With 2^31 added the upper half of a column lane is u or 2 q; this and the biases change no product modulo 2^30 or 2^31. */
  v4 high = {e[0].gh, e[0].fh, e[1].gh, e[1].fh}, a = s->a + PAIRS(0, 1u << 31), g = s->g + PAIRS(0, 1u << 31);
  v4 x = _mm256_mul_epu32(_mm256_shuffle_epi32(a, 0xba), high), y = _mm256_mul_epu32(_mm256_shuffle_epi32(g, 0xba), high);
  s->a = ((a + ((x + SWAP(x)) << 30)) & PAIRS(ones(cut) << 30, 0)) | PAIRS(BIAS, BIAS + ((u64)1 << (32 + cut)));
  s->g = ((g + ((y + SWAP(y)) << 30)) & PAIRS(ones(cut) << 31, 0)) | PAIRS(2 * BIAS, 2 * BIAS + ((u64)2 << cut));
  UNROLL for (int w = 0; w < 2; w++) {
    i64 row = a[2 * w + 1] - BIAS, other = g[2 * w + 1] - 2 * BIAS;
    e[w].f1 = (i64)(a[2 * w] - BIAS) >> 30, e[w].g1 = (i64)(g[2 * w] - 2 * BIAS) >> 31;
    e[w].p = (matrix){row >> 32, (int32_t)(row - (1u << 31)), other >> 33, (int32_t)(other - (1u << 31)) >> 1};
  }
}
static const engine long_lanes = {long_begin, long_step, long_hand_over, 2, 2, 0, 1};

/* name, engine, form, cut, and the steps of the two inner batches on P-384 and on P-521 */
#define SINGLES(X) X(in_words, one_chain, words, 26, 26, 26, 25, 25) X(in_words_whole, one_chain, words_whole, 26, 26, 26, 25, 25) \
  X(in_limbs, one_chain, limbs, 26, 26, 26, 25, 25) X(in_lanes, one_chain, lanes, 26, 26, 26, 25, 25)
#define DOUBLES(X) X(chains_words, two_chains, words, 26, 26, 26, 25, 25) X(narrow_words, narrow_lanes, words, 25, 25, 25, 25, 25) \
  X(wide_words, wide_lanes, words, 25, 25, 25, 25, 25) X(long_words, long_lanes, words, 28, 27, 27, 27, 27)
#define MAKE(name, ...) ROUTINE(name, __VA_ARGS__) TIMED(name)
SINGLES(MAKE) DOUBLES(MAKE)
#define FORMS(X) X(limbs, 60, 1) X(words, 56, 1) X(words_whole, 56, 1) X(lanes, 60, 1)
FORMS(UPDATES)

static void test(void) {
  FORMS(TEST_FORM)
  test_engine("one", &one_chain, 26, 26), test_engine("two", &two_chains, 26, 25), test_engine("wide", &wide_lanes, 25, 25);
  test_engine("narrow", &narrow_lanes, 25, 25), test_engine("long", &long_lanes, 28, 27), test_engine("long", &long_lanes, 30, 30);
#define TEST(name, E, ...) test_routine(#name, name, E.ways, E.three, 1);
  SINGLES(TEST) DOUBLES(TEST)
}
static void timing(void) {
  for (timed = p384; timed <= p521; timed += 2) {
    const char *curve = timed ? "P-521" : "P-384";
    RACE("update", curve, "AVX2", "inversion", {"30-bit limbs in lanes", time_in_lanes, 10}, {"words; signs kept aside", time_in_words, 10},
         {"words; multiple of the whole modulus", time_in_words_whole, 10}, {"signed 60-bit limbs", time_in_limbs, 10});
    RACE("pair-words", curve, "AVX2", "call", {"one inversion", time_in_words, 10}, {"modulo p; then modulo n", both_in_words, 10},
         {"a pair; two chains", time_chains_words, 10}, {"a pair; 32-bit lanes; 128 bits", time_narrow_words, 10},
         {"a pair; 32-bit lanes; 256 bits", time_wide_words, 10}, {"a pair; 64-bit lanes; period three", time_long_words, 10});
  }
}
