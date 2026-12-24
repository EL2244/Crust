/* Affine sums P + Q of many pairs of points around one inversion (chapters 3 and 5), on the portable field of P-521 of
 * the C implementation. Each form takes 5M + 1S for a sum. forward leaves the product c of all denominators, and
 * backward starts from u = 1/c. */
// flags: -DFASTP_NO_ASM -I../../../code/small/c ../../../code/small/c/machine.c ../../../code/small/c/modulus.c
#define limb split /* p521.c and check.h both have a function of this name */
#include "p521.c"
#undef limb
#include "check.h"

enum { PAIRS = 64 };
typedef uint64_t element[9];
static element px[PAIRS], py[PAIRS], qx[PAIRS], qy[PAIRS], prefix[PAIRS], c;

/* finish sets P to the sum, from the slope s and d = xQ - xP. */
static inline void finish(int j, const element s, const element d) {
  element x, t;
  sqr(x, s), add(t, px[j], px[j]), add(t, t, d), sub(x, x, t);
  sub(t, px[j], x), mul(t, t, s), sub(py[j], t, py[j]), copy(px[j], x);
}

/* The usual order: 1/d first, then the slope. From u to y lie four multiplications. */
static void usual_forward(void) {
  for (int j = 0; j < PAIRS; j++) sub(qx[j], qx[j], px[j]), copy(prefix[j], c), mul(c, c, qx[j]);
}
static void usual_backward(void) {
  element s, e;
  for (int j = PAIRS; j--;) mul(s, c, prefix[j]), mul(c, c, qx[j]), sub(e, qy[j], py[j]), mul(s, s, e), finish(j, s, qx[j]);
}

/* The numerator takes the prefix product in the forward pass: three multiplications from u to y, and no array. */
static void slope_forward(void) {
  for (int j = 0; j < PAIRS; j++) {
    sub(qx[j], qx[j], px[j]), sub(qy[j], qy[j], py[j]);
    if (SPOIL(1)) mul(c, c, qx[j]);
    mul(qy[j], qy[j], c), mul(c, c, qx[j]);
  }
}
static void slope_backward(void) {
  element s;
  for (int j = PAIRS; j--;) mul(s, c, qy[j]), mul(c, c, qx[j]), finish(j, s, qx[j]);
}

/* The usual forward pass reads no y. This backward pass gives -(P + Q), with a sum in place of the last difference, so
 * that y has weight 2. */
static void minus_backward(void) {
  element s, x, t;
  for (int j = PAIRS; j--;) {
    mul(s, c, prefix[j]), mul(c, c, qx[j]), sub(t, qy[j], py[j]), mul(s, s, t);
    sqr(x, s), add(t, px[j], px[j]), add(t, t, qx[j]), sub(x, x, t);
    sub(t, x, px[j]), mul(t, t, s), add(py[j], t, SPOIL(2) ? qy[j] : py[j]), copy(px[j], x);
  }
}

static big value(const element x) {
  big r = {{0}};
  for (int i = 0; i < 9; i++) r = big_add(r, big_of(x[i], 58 * i));
  return r;
}

static void test(void) {
  static const struct { void (*forward)(void), (*backward)(void); int sign; } forms[] = {
      {usual_forward, usual_backward, 1}, {slope_forward, slope_backward, 1}, {usual_forward, minus_backward, -1}};
  big p = P521;
  for (int i = 0; i < 60; i++) {
    big x1[PAIRS], y1[PAIRS], x2[PAIRS], y2[PAIRS];
    for (int j = 0; j < PAIRS; j++) { /* limbs of weight 1, up to their limits; any numbers serve, if xP and xQ differ */
      for (int l = 0; l < 9; l++) {
        int64_t top = ((1ll << 58) + (1 << 14)) >> (l == 8);
        px[j][l] = limb(i / 3, 0, top), py[j][l] = limb(i / 3, 0, top), qx[j][l] = limb(4, 0, top), qy[j][l] = limb(j, 0, top);
      }
      x1[j] = value(px[j]), y1[j] = value(py[j]), x2[j] = value(qx[j]), y2[j] = value(qy[j]);
    }
    element u = {1};
    copy(c, u);
    forms[i % 3].forward();
    for (int k = 520; k >= 0; k--) { /* u = c^(p - 2) */
      sqr(u, u);
      if (k != 1) mul(u, u, c);
    }
    copy(c, u);
    forms[i % 3].backward();
    for (int j = 0; j < PAIRS; j++) { /* (x3 + x1 + x2) d^2 = e^2 and (y3 + y1) d = e (x1 - x3) */
      big d = big_mod(big_sub(x2[j], x1[j]), p), e = big_sub(y2[j], y1[j]), x3 = value(px[j]), y3 = big_mul(big_of(forms[i % 3].sign, 0), value(py[j]));
      expect(congruent(big_mul(big_mod(big_mul(big_add(x3, big_add(x1[j], x2[j])), d), p), d), big_mul(e, e), p), "x", i);
      expect(congruent(big_mul(big_add(y3, y1[j]), d), big_mul(e, big_sub(x1[j], x3)), p), "y", i);
    }
  }
}

/* Both passes, without the inversion. The pairs overlap in the core, so this is throughput: the depth does not show. */
static void usual(void) { usual_forward(), usual_backward(); }
static void slope(void) { slope_forward(), slope_backward(); }
static void timing(void) { RACE("slopes", "P-521", "portable", "affine sum", {"inverse first", usual, PAIRS}, {"numerator in the forward pass", slope, PAIRS}); }
