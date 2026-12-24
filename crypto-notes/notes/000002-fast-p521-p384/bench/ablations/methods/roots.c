// needs: x86_64 avx512ifma avx512vl
// flags: -mavx512f -mavx512vl -mavx512ifma -mbmi2
/* Square roots modulo p = 2^521 - 1 with IFMA, for public values: a^((p+1)/4) up to its sign, by 519 squarings.
 *
 * Ten limbs of 52 bits hold x < 2^520. As 2^520 = 1/2, a step x -> 2x^2 sums its low and high halves in one set of
 * columns, with no shift. A result with bit 520 set is replaced by its complement, which is its negative, and the next
 * squaring drops the sign. The steps leave a factor 2^260, which a rotation by 261 bits removes. Limbs are right in their
 * low 52 bits only, which are all that the multiplier reads. Columns stay below 40 * 2^52.
 *
 *   parallel  each column passes its carry to the next once. A carry out of a limb is lost, so a root has to be checked.
 *   ripple    the carry runs from limb 0 to limb 9, and is lost only if limb 9 passes 2^53.
 *   words     the same ripple, through limbs 5 to 9 in general registers (128 bits only).
 *   halves    x = A + 2^260 B, with the limbs of A and B in adjacent lanes: 60 multiply-adds for two elements in 256 bits.
 *   eleven    the baseline: eleven limbs of 47 or 48 bits in ring order, each below 2^w + 2^8; 66 limb products for 55.
 *             High and low sums are merged by a shift and an addition, or by a multiply-add (11 operations fewer).
 *   scalar    nine limbs of 58 bits in general registers, one root.
 * The file includes itself once for each width. */
#ifndef V
#include "check.h"
#include <immintrin.h>
#define FOR(i, from, to) _Pragma("GCC unroll 16") for (int i = from; i < (to); i++)
#define INLINE static inline __attribute__((always_inline))
#define MASK(w) (((uint64_t)1 << (w)) - 1)
#define M52 MASK(52)
#define AT(f) (379 * (f) % 521)                              /* the bit at which limb f of eleven stands */
#define UP(f) (((f) + 7) % 11)                               /* the next limb in bit order */
#define WIDTH(f) ((AT(UP(f)) - AT(f) + 521) % 521)
enum { PARALLEL, RIPPLE, IN_WORDS };
typedef uint64_t v2 __attribute__((vector_size(16))), v4 __attribute__((vector_size(32))), v8 __attribute__((vector_size(64)));
typedef int64_t s2 __attribute__((vector_size(16))), s4 __attribute__((vector_size(32))), s8 __attribute__((vector_size(64)));

#define V v2
#define S s2
#define N(name) name##2
#define MAD(half, a, x, y) (V) _mm_madd52##half##_epu64((__m128i)(a), (__m128i)(x), (__m128i)(y))
#include __FILE__
#define V v8
#define S s8
#define N(name) name##8
#define MAD(half, a, x, y) (V) _mm512_madd52##half##_epu64((__m512i)(a), (__m512i)(x), (__m512i)(y))
#include __FILE__
#define V v4
#define S s4
#define N(name) name##4
#define MAD(half, a, x, y) (V) _mm256_madd52##half##_epu64((__m256i)(a), (__m256i)(x), (__m256i)(y))
#include __FILE__

/* Register k holds limbs k and k + 5 of two elements. Its column takes limbs i and i + 5 (a register, or one with its
 * halves exchanged) times limb j in both lanes. Of the terms j, j + 5, i and i + 5 the last two repeat the first two.
 * A term counts twice if it is such a cross term, and twice again in a lane in which it does not pass limb 9. */
#define LANES(x, a, b) (v4) _mm256_shuffle_epi32((__m256i)(x), 0x44 + 0x0a * (a) + 0xa0 * (b))
#define MAD4(half, a, x, y) (v4) _mm256_madd52##half##_epu64((__m256i)(a), (__m256i)(x), (__m256i)(y))
static void halves(v4 x[5], int steps) {
  v4 r[5], c[5];
  FOR(k, 0, 5) r[k] = x[k];
  while (steps--) {
    v4 left[10], both[10];
    FOR(k, 0, 5) left[k] = r[k], left[k + 5] = LANES(r[k], 1, 0), both[k] = LANES(r[k], 0, 0), both[k + 5] = LANES(r[k], 1, 1);
    v4 even[5] = {0}, odd[5] = {0};                          /* odd: terms that count twice as much in the upper lane */
    FOR(level, 0, 3) {
      FOR(k, 0, 5) even[k] += even[k], odd[k] += odd[k];
      FOR(j, 0, 10) FOR(high, 0, 2) FOR(k, 0, 5) {
        int i = (k - high - j + 20) % 10, cross = i % 5 != j % 5, lower = cross + (k - high >= j), upper = cross + (k + 5 - high >= j);
        v4 *sum = lower == upper ? &even[k] : &odd[k];
        if (lower == 2 - level && !(cross && i % 5 < j % 5)) *sum = high ? MAD4(hi, *sum, left[i], both[j]) : MAD4(lo, *sum, left[i], both[j]);
      }
    }
    FOR(k, 0, 5) c[k] = even[k] + (odd[k] << (v4){0, !SPOIL(1), 0, 1});
    FOR(k, 1, 5) r[k] = c[k] + (c[k - 1] >> 52);
    v4 top = c[4] >> (v4){52, 53, 52, 53};
    r[0] = c[0] + LANES(top, 1, 0);
    v4 sign = (v4)((s4)(LANES(r[4], 1, 1) << 11) >> 63);
    FOR(k, 0, 5) r[k] ^= sign;
  }
  FOR(k, 0, 5) x[k] = r[k];
}

static void scalar(uint64_t r[9], int steps) {
  uint64_t x[9];
  FOR(k, 0, 9) x[k] = r[k];
  while (steps--) {
    u128 c[9] = {0};
    FOR(i, 0, 9) FOR(j, i, 9) c[(i + j) % 9] += (u128)(x[i] << (i + j >= 9)) * (x[j] << (i != j));
    uint64_t t[9];                                           /* two parallel carries; 2^522 = 2 */
    FOR(k, 0, 9) t[k] = ((uint64_t)c[k] & MASK(58)) + ((uint64_t)(c[(k + 8) % 9] >> 58) << !k);
    FOR(k, 0, 9) x[k] = (t[k] & MASK(58)) + (t[(k + 8) % 9] >> 58 << !k);
  }
  FOR(k, 0, 9) r[k] = x[k];
}

/* ---- tests */
static big P;
static big ten_value(const uint64_t *x, int stride) {
  big r = {{0}};
  for (int k = 0; k < 10; k++) r = big_add(r, big_of(x[k * stride] & M52, 52 * k));
  return r;
}
static int up_to_sign(big a, big b) { return congruent(a, b, P) || congruent(a, big_neg(b), P); }
/* run takes one of the forms through the steps, on eight elements x[limb][element] */
static const char *const forms[] = {"parallel 128", "ripple 128", "words 128", "parallel 256", "ripple 256", "parallel 512", "ripple 512", "halves"};
static void run(int form, uint64_t x[10][8], int steps) {
  int lanes = form < 3 ? 2 : form < 5 ? 4 : form < 7 ? 8 : 2;
  for (int e = 0; e < 8; e += lanes) {
    v2 a[10]; v4 b[10]; v8 c[10];
    for (int k = 0; k < 10; k++) for (int l = 0; l < lanes; l++) a[k][l % 2] = b[k][l % 4] = c[k][l] = x[k][e + l];
    for (int k = 0; form == 7 && k < 5; k++) b[k] = (v4){x[k][e], x[k + 5][e], x[k][e + 1], x[k + 5][e + 1]};
    if (form < 3) ten2(a, steps, form);
    else if (form < 5) ten4(b, steps, form - 3);
    else if (form < 7) ten8(c, steps, form - 5);
    else halves(b, steps);
    for (int k = 0; k < 10; k++) for (int l = 0; l < lanes; l++)
      x[k][e + l] = form < 3 ? a[k][l] : form < 5 ? b[k][l] : form < 7 ? c[k][l] : b[k % 5][2 * l + k / 5];
  }
}
/* loses says whether the step on x loses a carry, by the plain columns of 2x^2 */
static int loses(uint64_t x[10][8], int e, int ripple) {
  uint64_t c[10] = {0}, over, lost = 0;
  for (int i = 0; i < 10; i++) for (int j = 0; j < 10; j++) {
    u128 t = (u128)(x[i][e] & M52) * (x[j][e] & M52);
    c[(i + j) % 10] += (uint64_t)(t & M52) << (i + j < 10), c[(i + j + 1) % 10] += (uint64_t)(t >> 52) << (i + j + 1 < 10);
  }
  over = c[9] >> 53;
  for (int k = 0; k < 10; k++) {
    int w = k < 9 ? 52 : 53;
    if (k == 9 || !ripple) lost |= ((c[k] & ((1ull << w) - 1)) + over) >> w;
    over = (c[k] + (ripple ? over : 0)) >> 52;
  }
  return lost != 0;
}
static void test(void) {
  P = P521;
  int lost[2] = {0};
  for (int t = 0; t < 600; t++) {                            /* one step, limbs at their ends, with any bits above 52 */
    uint64_t x[10][8], y[10][8];
    for (int k = 0; k < 10; k++) for (int e = 0; e < 8; e++) x[k][e] = limb(t, 0, M52) | random_word() << 52;
    for (int form = 0; form < 8; form++) {
      int ripple = form == 1 || form == 2 || form == 4 || form == 6;
      memcpy(y, x, sizeof x), run(form, y, 1);
      for (int e = 0; e < 8; e++) {
        big a = ten_value(&x[0][e], 8);
        int right = up_to_sign(ten_value(&y[0][e], 8), big_mul(big_add(a, a), a));
        expect(right == !loses(x, e, ripple), forms[form], t);          /* wrong just where a carry is lost */
        lost[ripple] += !right;
      }
    }
    v8 z[11], in[11];
    uint64_t s[9];
    big a = {{0}}, b = {{0}}, c = {{0}}, d = {{0}};
    for (int f = 0; f < 11; f++) in[f] = z[f] = (v8){0} + limb(t, 0, (1ll << WIDTH(f)) + (1 << 8) - 1), a = big_add(a, big_of(z[f][0], AT(f)));
    eleven8(z, 1, t & 1);
    for (int f = 0; f < 11; f++) b = big_add(b, big_of(z[f][t % 8], AT(f))), expect(z[f][0] < (1ull << WIDTH(f)) + (1 << 8), "eleven, range", t);
    expect(congruent(b, big_mul(a, a), P), "eleven", t);
    v2 z2[11]; v4 z4[11];
    for (int f = 0; f < 11; f++) z2[f] = (v2){0} + in[f][0], z4[f] = (v4){0} + in[f][0];
    eleven2(z2, 1, t & 2), eleven4(z4, 1, t & 4);
    for (int f = 0; f < 11; f++) expect(z2[f][1] == z[f][0] && z4[f][3] == z[f][0], "eleven, narrow", t);
    for (int k = 0; k < 9; k++) s[k] = limb(t, 0, (1ll << 58) + (1 << 13)), c = big_add(c, big_of(s[k], 58 * k));
    scalar(s, 1);
    for (int k = 0; k < 9; k++) d = big_add(d, big_of(s[k], 58 * k)), expect(s[k] <= (1ull << 58) + (1 << 13), "scalar, range", t);
    expect(congruent(d, big_mul(c, c), P), "scalar", t);
  }
  expect(lost[0] > lost[1], "the cases reach lost carries", 0);
  for (int form = 0; form < 8; form++) {                     /* whole roots of squares */
    uint64_t x[10][8];
    big a[8];
    for (int e = 0; e < 8; e++) {
      for (int k = 0; k < 10; k++) x[k][e] = random_word();
      a[e] = ten_value(&x[0][e], 8), a[e] = big_mod(big_mul(a[e], a[e]), P);
      big small = big_bits(a[e], 520, 1) ? big_sub(P, a[e]) : a[e];
      for (int k = 0; k < 10; k++) x[k][e] = big_bits(small, 52 * k, 52);
    }
    run(form, x, 519);
    for (int e = 0; e < 8; e++) {
      big root = big_mod(big_mul(ten_value(&x[0][e], 8), big_of(1, 261)), P);
      expect(congruent(big_mul(root, root), a[e], P), forms[form], 1000 + e);
    }
  }
}

static v2 a2[11]; static v4 a4[11]; static v8 a8[11]; static uint64_t a1[9];
#define TIMED(name, call) static void name(void) { call; }
TIMED(t_scalar, scalar(a1, 519)) TIMED(t_halves, halves(a4, 519))
TIMED(t_e2, eleven2(a2, 519, 0)) TIMED(t_m2, eleven2(a2, 519, 1))
TIMED(t_p2, ten2(a2, 519, PARALLEL)) TIMED(t_r2, ten2(a2, 519, RIPPLE)) TIMED(t_w2, ten2(a2, 519, IN_WORDS))
TIMED(t_e4, eleven4(a4, 519, 0)) TIMED(t_m4, eleven4(a4, 519, 1))
TIMED(t_p4, ten4(a4, 519, PARALLEL)) TIMED(t_r4, ten4(a4, 519, RIPPLE))
TIMED(t_e8, eleven8(a8, 519, 0)) TIMED(t_m8, eleven8(a8, 519, 1))
TIMED(t_p8, ten8(a8, 519, PARALLEL)) TIMED(t_r8, ten8(a8, 519, RIPPLE))
static v2 many[8][10];
TIMED(t_ri, for (int n = 0; n < 400; n++) ten2(many[n % 8], 1, RIPPLE)) TIMED(t_wi, for (int n = 0; n < 400; n++) ten2(many[n % 8], 1, IN_WORDS))
static void timing(void) {
  for (int k = 0; k < 80; k++) many[k / 10][k % 10] = (v2){random_word(), random_word()};
  RACE("carries", "P-521", "IFMA-128", "two squarings, independent", {"ripple in vectors", t_ri, 400}, {"ripple in part in words", t_wi, 400});
  for (int f = 0; f < 11; f++) a1[f % 9] = random_word() >> 17, a2[f] += a1[f % 9], a4[f] += a1[f % 9], a8[f] += a1[f % 9];
  RACE("roots", "P-521", "IFMA-128", "519 squarings of two", {"eleven limbs", t_e2, 1}, {"eleven limbs, merge by multiply-add", t_m2, 1},
       {"ten limbs, parallel carry", t_p2, 1}, {"ten limbs, ripple", t_r2, 1},
       {"ten limbs, ripple in part in words", t_w2, 1});
  RACE("roots", "P-521", "IFMA-256", "519 squarings of four", {"eleven limbs", t_e4, 1}, {"eleven limbs, merge by multiply-add", t_m4, 1},
       {"ten limbs, parallel carry", t_p4, 1}, {"ten limbs, ripple", t_r4, 1});
  RACE("roots", "P-521", "IFMA-512", "519 squarings of eight", {"eleven limbs", t_e8, 1}, {"eleven limbs, merge by multiply-add", t_m8, 1},
       {"ten limbs, parallel carry", t_p8, 1}, {"ten limbs, ripple", t_r8, 1});
  RACE("two roots", "P-521", "IFMA", "time of a call", {"one in general registers", t_scalar, 1}, {"two, halves in 256 bits", t_halves, 1},
       {"two, ten limbs in 128 bits", t_p2, 1}, {"two, eleven limbs in 128 bits", t_e2, 1});
}

#else
INLINE void N(step)(V x[10], int carry) {
  V c[10] = {0};
  FOR(level, 0, 3) {                                         /* 4, 2 and 1 times: cross terms count twice, terms below limb 10 twice again */
    FOR(k, 0, 10) c[k] += c[k];
    FOR(i, 0, 10) {
      FOR(j, i, 10) if (level == (i == j) + (i + j > 9)) c[(i + j) % 10] = MAD(lo, c[(i + j) % 10], x[i], x[j]);
      FOR(j, i, 10) if (level == (i == j) + (i + j > 8)) c[(i + j + 1) % 10] = MAD(hi, c[(i + j + 1) % 10], x[i], x[j]);
    }
  }
  x[0] = c[0] + (c[9] >> (53 - SPOIL(2)));
  FOR(k, 1, 10) if (k < 5 || carry != IN_WORDS) x[k] = c[k] + ((carry == PARALLEL ? c[k - 1] : x[k - 1]) >> 52);
  if (carry == IN_WORDS && sizeof(V) == 16) {                /* out and back through memory */
    uint64_t w[6][2];
    FOR(k, 4, 10) memcpy(w[k - 4], k == 4 ? &x[4] : &c[k], 16);
    __asm__("" : "+m"(w));
    FOR(k, 1, 6) {
      FOR(l, 0, 2) {
        uint64_t t = w[k][l] + (w[k - 1][l] >> (52 + SPOIL(3)));
        __asm__("" : "+r"(t));
        w[k][l] = t;
      }
      v2 back;
      __asm__("vmovq %1, %0\n\tvmovhps %2, %0, %0" : "=v"(back) : "m"(w[k][0]), "m"(w[k][1]));
      memcpy(&x[k + 4], &back, 16);
    }
  }
  V sign = (V)((S)(x[9] << 11) >> 63);
  FOR(k, SPOIL(4), 10) x[k] ^= sign;
}
static __attribute__((noinline)) void N(ten)(V x[10], int steps, int carry) {
  V r[10];
  FOR(k, 0, 10) r[k] = x[k];
  if (carry == PARALLEL) while (steps--) N(step)(r, PARALLEL);
  else if (carry == RIPPLE) while (steps--) N(step)(r, RIPPLE);
  else while (steps--) N(step)(r, IN_WORDS);
  FOR(k, 0, 10) x[k] = r[k];
}
INLINE void N(eleven)(V x[11], int steps, int by_product) {
  V r[11], c[11];
  FOR(f, 0, 11) r[f] = x[f];
  while (steps--) {
    V twice[11];
    FOR(f, 0, 11) twice[f] = r[f] + r[f];
    FOR(f, 0, 11) {                                          /* column UP(f) takes the high halves of column f */
      V low = {0}, high = {0};
      FOR(i, 0, 11) {
        int j = (f - i + 11) % 11, k = (UP(f) - i + 11) % 11, e = (i != j) + (i + j > 10), g = (i != k) + (i + k > 10);
        if (i <= j) high = MAD(hi, high, e ? twice[i] : r[i], e > 1 ? twice[j] : r[j]);
        if (i <= k) low = MAD(lo, low, g ? twice[i] : r[i], g > 1 ? twice[k] : r[k]);
      }
      c[UP(f)] = by_product ? MAD(lo, low, high, (V){0} + ((uint64_t)1 << (52 - WIDTH(f)))) : low + (high << (52 - WIDTH(f)));
    }
    FOR(f, 0, 11) r[UP(f)] = (c[UP(f)] & MASK(WIDTH(UP(f)))) + (c[f] >> (WIDTH(f) + SPOIL(5)));
  }
  FOR(f, 0, 11) x[f] = r[f];
}
#undef V
#undef S
#undef N
#undef MAD
#endif
