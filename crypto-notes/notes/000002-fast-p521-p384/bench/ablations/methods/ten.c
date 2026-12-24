// needs: x86_64 avx512ifma
// flags: -mavx512f -mavx512ifma
/* P-521 with IFMA on ten limbs of 52 bits in sign and magnitude, eight elements in 512 bits. An element is held as its half,
 * +-A with A < 2^520, so that a product returns 2AB. Limbs are right in their low 52 bits only; the signs are in a mask.
 *
 *   normal  takes signed columns within +-2^62 to limbs and a sign, in two carry chains and 51 operations. The first chain
 *           finds q = floor((V + q0) / 2^521) from the guess q0 in the top column, the second the limbs of V + q modulo 2^521.
 *           Bit 520 is the sign, under which the limbs are complemented.
 *   shared  a sum of two products in one set of columns. Where their signs differ, one factor is complemented: with
 *           D = 2^520 - 1 - A, 2UD + U = -2UA modulo p.
 *   apart   the baseline: each product in columns of its own, added or subtracted under a mask. */
#include "check.h"
#include <immintrin.h>
#define FOR(i, from, to) _Pragma("GCC unroll 10") for (int i = from; i < (to); i++)
#define INLINE static inline __attribute__((always_inline))
#define CALLED static __attribute__((noinline))
#define M52 (((int64_t)1 << 52) - 1)
typedef __m512i V;
typedef struct { V x[10]; __mmask8 sign; } element;
#define add _mm512_add_epi64
#define down _mm512_srai_epi64
#define all _mm512_set1_epi64

INLINE void normal(element *r, const V c[10], __mmask8 sign) {
  V over = down(c[9], 53), x[10];
  FOR(k, 0, 9) over = down(add(c[k], over), 52);
  over = SPOIL(1) ? down(c[9], 53) : down(add(c[9], over), 53);
  FOR(k, 0, 10) x[k] = add(c[k], over), over = down(x[k], 52);
  __mmask8 top = _mm512_test_epi64_mask(x[9], all(M52 + 1));
  FOR(k, 0, 10) r->x[k] = _mm512_mask_xor_epi64(x[k], top, x[k], all(M52));
  r->sign = top ^ sign;
}
/* Halves of limb products that stay below limb 10 count twice. By rows: column i has all of these once the low halves of row i are in. */
INLINE void low(V c[10], const V *a, const V *b, int i) { FOR(j, 0, 10) c[(i + j) % 10] = _mm512_madd52lo_epu64(c[(i + j) % 10], a[i], b[j]); }
INLINE void high(V c[10], const V *a, const V *b, int i) { FOR(j, 0, 10) c[(i + j + 1) % 10] = _mm512_madd52hi_epu64(c[(i + j + 1) % 10], a[i], b[j]); }
INLINE void columns(V c[10], const V *a, const V *b) {
  FOR(k, 0, 10) c[k] = all(0);
  FOR(i, 0, 10) low(c, a, b, i), c[i] = add(c[i], c[i]), high(c, a, b, i);
}
CALLED void product(element *r, const element *a, const element *b) {
  V c[10];
  columns(c, a->x, b->x), normal(r, c, a->sign ^ b->sign);
}
CALLED void apart(element *r, const element *a, const element *b, const element *u, const element *v) {
  V c[10], d[10];
  __mmask8 sign = a->sign ^ b->sign, other = sign ^ u->sign ^ v->sign;
  columns(c, a->x, b->x), columns(d, u->x, v->x);
  FOR(k, 0, 10) c[k] = _mm512_mask_sub_epi64(add(c[k], d[k]), other, c[k], d[k]);
  normal(r, c, sign);
}
CALLED void shared(element *r, const element *a, const element *b, const element *u, const element *v) {
  V c[10], d[10];
  __mmask8 sign = a->sign ^ b->sign, other = sign ^ u->sign ^ v->sign;
  FOR(k, 0, 10) c[k] = all(0), d[k] = _mm512_mask_xor_epi64(v->x[k], other, v->x[k], all(M52));
  FOR(i, 0, 10) {
    low(c, a->x, b->x, i), low(c, u->x, d, i);
    c[i] = _mm512_mask_madd52lo_epu64(add(c[i], c[i]), other, u->x[i], all(!SPOIL(2)));
    high(c, a->x, b->x, i), high(c, u->x, d, i);
  }
  normal(r, c, SPOIL(3) ? a->sign : sign);
}
CALLED void normal_alone(element *r, const V c[10]) { normal(r, c, 0); }

static big value(const element *a, int lane) {
  big r = {{0}};
  for (int k = 0; k < 10; k++) r = big_add(r, big_of(a->x[k][lane] & M52, 52 * k));
  return a->sign >> lane & 1 ? big_neg(r) : r;
}
static void fill(element *a, int t) {
  for (int k = 0; k < 10; k++) for (int l = 0; l < 8; l++) a->x[k][l] = limb(t, 0, M52) | random_word() << 52;
  a->sign = random_word();
}
static void test(void) {
  for (int t = 0; t < 500; t++) {
    element a, b, u, v, r[4];
    fill(&a, t), fill(&b, t), fill(&u, t), fill(&v, t);
    product(r, &a, &b), apart(r + 1, &a, &b, &u, &v), shared(r + 2, &a, &b, &u, &v);
    V c[10];
    big want[8];
    for (int l = 0; l < 8; l++) {                            /* columns at their ends, or of a value near a multiple of 2^520 or of p with long ripples */
      big x = big_add(big_mul(big_of((int)(random_word() % 999) - 499, 0), t & 1 ? P521 : big_of(1, 520)), big_of((int)(random_word() % 5) - 2, 0));
      for (int k = 0; k < 10; k++) c[k][l] = k < 9 ? big_bits(x, 52 * k, 52) : big_bits(x, 468, 64);
      for (int k = 0; k < 9; k++) { int64_t m = (int)(random_word() % 401) - 200; c[k][l] += m * (M52 + 1), c[k + 1][l] -= m; }
      want[l] = big_of(0, 0);
      for (int k = 0; k < 10; k++) {
        if (t % 3 == 0) c[k][l] = limb(t / 3, -(1ll << 62), 1ll << 62);
        want[l] = big_add(want[l], big_of(c[k][l], 52 * k));
      }
    }
    normal_alone(r + 3, c);
    for (int l = 0; l < 8; l++) {
      big p = big_mul(value(&a, l), value(&b, l)), s = big_add(p, big_mul(value(&u, l), value(&v, l)));
      expect(congruent(value(r, l), big_add(p, p), P521), "product", t);
      expect(congruent(value(r + 1, l), big_add(s, s), P521), "apart", t);
      expect(congruent(value(r + 2, l), big_add(s, s), P521), "shared", t);
      expect(congruent(value(r + 3, l), want[l], P521), "normal", t);
    }
  }
}

static element x[9], z[8];
#define TIMED(name, call) static void name(void) { for (int n = 0; n < 400; n++) { int i = n % 6; call; } }
TIMED(t_apart, apart(z + i, x + i, x + i + 1, x + i + 2, x + i + 3)) TIMED(t_shared, shared(z + i, x + i, x + i + 1, x + i + 2, x + i + 3))
static void timing(void) {
  for (int i = 0; i < 9; i++) fill(x + i, 4);
  RACE("signs", "P-521", "IFMA-512", "eight sums of two products", {"columns apart", t_apart, 400}, {"shared columns", t_shared, 400});
}
