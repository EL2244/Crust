/* Carries excluded by checking the table (chapter 5). Sum and difference of two entries of comb tables of P-521, eight
 * pairs side by side, from packed 64-bit words to ten carried limbs of 52 bits and a signed top limb.
 * The short form takes each carry from the two words that meet. It is right unless two such words are equal (in a
 * difference) or complementary (in a sum), which allowed() excludes for every pair of entries of two tables. */
// needs: avx512f avx512_vbmi2
// flags: -mavx512f -mavx512vbmi2 -DFASTP_NO_ASM -I../../../code/small/c ../../../code/small/c/*.c
#include "check.h"
#include "fastp.h"
#include <immintrin.h>

typedef __m512i z;
static z a[9], b[9], sum[11], difference[11];
#define UNROLL _Pragma("GCC unroll 11")
#define MASK _mm512_set1_epi64((1ll << 52) - 1)
#define ONE _mm512_set1_epi64(1)

/* unpack reads nine words, the last signed. */
#define LIMB(i) r[i] = _mm512_shrdi_epi64(w[52 * i / 64], w[52 * i / 64 + 1], 52 * i % 64) & MASK
static inline void unpack(z *r, const z *w) {
  LIMB(0), LIMB(1), LIMB(2), LIMB(3), LIMB(4), LIMB(5), LIMB(6), LIMB(7), LIMB(8), LIMB(9);
  r[10] = _mm512_srai_epi64(w[8], 8);
}

static __attribute__((noinline)) void limbs(void) { /* unpack, add and subtract, carry from limb to limb */
  z x[11], y[11], c = {0}, d = {0};
  unpack(x, a), unpack(y, b);
  UNROLL for (int i = 0; i < 11; i++) {
    c += x[i] + y[i], d += x[i] - y[i];
    sum[i] = c, difference[i] = d;
    if (i < 10) sum[i] &= MASK, difference[i] &= MASK;
    c = _mm512_srai_epi64(c, 52), d = _mm512_srai_epi64(d, 52);
  }
}

static inline __attribute__((always_inline)) void words(int full) {
  z s[9], d[9];
  __mmask8 carry = 0, borrow = 0, made = 0;
  UNROLL for (int i = 0; i < 9; i++) {
    s[i] = _mm512_add_epi64(a[i], b[i]), d[i] = _mm512_sub_epi64(a[i], b[i]);
    __mmask8 c = _mm512_cmplt_epu64_mask(s[i], a[i]), w = _mm512_cmplt_epu64_mask(a[i], b[i]);
    if (full) { /* a carry passes through all ones, a borrow through zero */
      c |= _mm512_mask_cmpeq_epi64_mask(SPOIL(4) ? made : carry, s[i], _mm512_set1_epi64(-1));
      w |= _mm512_mask_testn_epi64_mask(borrow, d[i], d[i]);
    }
    s[i] = _mm512_mask_add_epi64(s[i], carry, s[i], ONE), d[i] = _mm512_mask_sub_epi64(d[i], borrow, d[i], ONE);
    carry = SPOIL(1) && i == 7 ? 0 : c, borrow = w;
    if (SPOIL(4)) made = _mm512_cmplt_epu64_mask(a[i] + b[i], a[i]);
  }
  unpack(sum, s), unpack(difference, d);
}
static __attribute__((noinline)) void full(void) { words(1); }
static __attribute__((noinline)) void two_words(void) { words(0); }

typedef uint64_t number[9];
/* allowed tests words 1 to 7: no carry enters word 0, and none leaves word 8. */
static int allowed(const uint64_t *x, const uint64_t *y) {
  for (int i = 1; i < 8; i++)
    if ((x[i] == y[i] && !SPOIL(2)) || (x[i] == ~y[i] && !SPOIL(3))) return 0;
  return 1;
}

/* right runs a form on eight pairs. */
static int right(void (*form)(void), number *x, number *y) {
  int ok = 1;
  for (int i = 0; i < 72; i++) a[i / 8][i % 8] = x[i % 8][i / 8], b[i / 8][i % 8] = y[i % 8][i / 8];
  memset(sum, 0x55, sizeof sum), memset(difference, 0x55, sizeof difference);
  form();
  for (int l = 0; l < 8; l++) {
    big u = {{0}}, v = u, s = u, d = u;
    for (int i = 0; i < 9; i++) u = big_add(u, big_of(x[l][i], 64 * i)), v = big_add(v, big_of(y[l][i], 64 * i));
    for (int i = 0; i < 11; i++) {
      s = big_add(s, big_of(sum[i][l], 52 * i)), d = big_add(d, big_of(difference[i][l], 52 * i));
      ok &= i == 10 || (sum[i][l] | difference[i][l]) >> 52 == 0;
    }
    ok &= big_equal(s, big_add(u, v)) && big_equal(d, big_sub(u, v));
  }
  return ok;
}

static void test(void) {
  /* Twelve tables of five teeth, tooth u being 2^(8u) G: sixteen entries each, x and y. Tables 2k and 2k + 1 meet. */
  static fastp_curve curve;
  static fastp_work work;
  static number table[12][2][16];
  expect(!fastp_init(&curve, &work, 521, 0), "curve", 0);
  for (int t = 0; t < 12; t++)
    for (int e = 0; e < 16; e++) {
      uint8_t k[66], point[132];
      big s = big_of(1, 8 * (5 * t + 5));
      for (int u = 0; u < 4; u++) s = big_add(s, big_of(e >> u & 1 ? 1 : -1, 8 * (5 * t + 1 + u)));
      for (int i = 0; i < 66; i++) k[65 - i] = big_bits(s, 8 * i, 8);
      expect(!fastp_public_key(&curve, &work, point, k), "entry", t);
      for (int i = 0; i < 132; i++) table[t][i / 66][e][(65 - i % 66) / 8] |= (uint64_t)point[i] << (65 - i % 66) % 8 * 8;
    }
  for (int t = 0; t < 12; t += 2)
    for (int c = 0; c < 2; c++)
      for (int e = 0; e < 16; e++)
        for (int f = 0; f < 16; f += 8) {
          number x[8];
          for (int l = 0; l < 8; l++) memcpy(x[l], table[t][c][e], 72), expect(allowed(x[l], table[t + 1][c][f + l]), "check of the tables", t);
          expect(right(two_words, x, table[t + 1][c] + f) && right(full, x, table[t + 1][c] + f) && right(limbs, x, table[t + 1][c] + f), "tables", t);
        }
  /* Words at their limits: the short form is right wherever allowed() passes, and wrong in some other cases. */
  int wrong = 0, passed = 0;
  for (int i = 0; i < 3000; i++) {
    number x[8], y[8];
    int all = 1;
    for (int l = 0; l < 8; l++) {
      for (int j = 0; j < 9; j++) {
        x[l][j] = j < 8 ? limb(i, INT64_MIN, INT64_MAX) ^ INT64_MIN : limb(i, 0, 511);
        y[l][j] = j < 8 ? limb(i % 2 ? 5 : i / 2, INT64_MIN, INT64_MAX) ^ INT64_MIN : limb(i, 0, 511);
      }
      int j = random_word() % 8, how = random_word() % 48;
      if (how < 6) y[l][j] = (how % 2 ? x[l][j] : ~x[l][j]) + how / 2 - 1;
      for (; how >= 46 && j < 8; j++) y[l][j] = how % 2 ? x[l][j] : ~x[l][j]; /* a run up to word 7 */
      all &= allowed(x[l], y[l]);
    }
    expect(right(full, x, y) && right(limbs, x, y), "full carries", i);
    if (all) passed++, expect(right(two_words, x, y), "two words", i);
    else wrong += !right(two_words, x, y);
  }
  expect(wrong > 100 && passed > 100, "cases of both kinds", wrong);
}

#define LOOP(f) static void loop_##f(void) { for (int i = 0; i < 1000; i++) f(); }
LOOP(limbs) LOOP(full) LOOP(two_words)
static void timing(void) {
  RACE("table carries", "P-521", "AVX-512", "sum and difference of eight pairs", {"carried on limbs", loop_limbs, 1000},
       {"full carries on words", loop_full, 1000}, {"carries from two words", loop_two_words, 1000});
}
