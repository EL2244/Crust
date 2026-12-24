/* An element is a number modulo p = 2^521 − 1 in nine limbs at the bits 58i, so that 2^(58·9) = 2 (chapter 9).
 * An element of weight w has limbs of at most w·(2^58 + 2^14), the last half of that. */
#include "machine.h"

#define LIMBS 9
#define MASK58 (((uint64_t)1 << 58) - 1)

/* row multiplies a row of a 3×3 block, which has the diagonals d from right to left, by the vector x. */
static inline u128 row(const uint64_t *d, const uint64_t *x) {
  return (u128)x[0] * d[2] + (u128)x[1] * d[1] + (u128)x[2] * d[0];
}

/* limb writes the column c, below 17·7·24·2^116 < 2^128, and returns its carry. */
static inline u128 limb(uint64_t *z, u128 c) {
  *z = (uint64_t)c & MASK58;
  return c >> 58;
}

/* wrap writes the last column c. What lies above bit 521 is below 2^71 and returns to limbs 0 and 1. */
static inline void wrap(uint64_t *z, u128 c) {
  z[8] = (uint64_t)c & MASK58 >> 1;
  c = (c >> 57) + z[0];
  z[0] = (uint64_t)c & MASK58, z[1] += (uint64_t)(c >> 58);
}

/* mul sets z = a·b, of weight 1, for weights up to 7, in 54 word products (chapter 9).
 * The matrix has the diagonals d(l) = a[l] for l ≥ 0 and 2·a[9+l] below; T(k) is its block around
 * d(3k). The vector x is b plus 2p, written so that its thirds X0 ≥ X1 ≥ X2 step down limb by limb. Sums wrap modulo
 * 2^128. */
static __attribute__((noinline)) void mul(uint64_t *z, const uint64_t *a, const uint64_t *b) {
  const uint64_t m = MASK58, x[9] = {b[0] + 17 * m + 15, b[1] + 17 * m, b[2] + 17 * m, b[3] + 9 * m - 8, b[4] + 9 * m,
                                     b[5] + 9 * m,       b[6] + m - 8,  b[7] + m,      b[8] + m};
  uint64_t d[17], s[11]; /* d(l), and d(l) + d(l + 3) + d(l + 6), from l = −8 on */
  UNROLL for (int i = 0; i < 8; i++) d[i] = 2 * a[i + 1], d[8 + i] = a[i];
  d[16] = a[8];
  UNROLL for (int i = 0; i < 11; i++) s[i] = d[i] + d[i + 3] + d[i + 6];
  const uint64_t u[3] = {x[3] - x[6], x[4] - x[7], x[5] - x[8]}, v[3] = {x[0] - x[6], x[1] - x[7], x[2] - x[8]},
                 w[3] = {x[0] - x[3], x[1] - x[4], x[2] - x[5]};
  u128 c[9], carry = 0;
  UNROLL for (int i = 0; i < 3; i++) {
    u128 p = row(d + 3 + i, u);            /* T(−1)·(X1 − X2) */
    u128 q = row(d + 6 + i, v);            /* T(0)·(X0 − X2) */
    u128 r = row(d + 9 + i, w);            /* T(1)·(X0 − X1) */
    c[i] = p + q + row(s + i, x + 6);         /* (T(−2) + T(−1) + T(0))·X2 */
    c[3 + i] = r - p + row(s + 3 + i, x + 3); /* (T(−1) + T(0) + T(1))·X1 */
    c[6 + i] = row(s + 6 + i, x) - r - q;     /* (T(0) + T(1) + T(2))·X0 */
  }
  UNROLL for (int i = 0; i < 8; i++) carry = limb(z + i, c[i] + carry);
  wrap(z, c[8] + carry);
}

/* sqr sets z = a², in 45 word products: column k is the sum of a[i]·a[j] over i + j = k, and twice that over k + 9. */
static __attribute__((noinline)) void sqr(uint64_t *z, const uint64_t *x) {
  uint64_t a[9], a2[9], a4[9];
  UNROLL for (int i = 0; i < 9; i++) a[i] = x[i], a2[i] = 2 * x[i], a4[i] = 4 * x[i];
  u128 carry = 0;
  UNROLL for (int k = 0; k < 9; k++) {
    u128 c = 0;
    UNROLL for (int i = 0; 2 * i <= k; i++) c += (u128)a[i] * (2 * i < k ? a2 : a)[k - i];
    UNROLL for (int i = k + 1; 2 * i <= k + 9; i++) c += (u128)a[i] * (2 * i < k + 9 ? a4 : a2)[k + 9 - i];
    carry = k < 8 ? limb(z + k, c + carry) : c + carry;
  }
  wrap(z, carry);
}

/* add sets z = x + y. The weights add up. */
static inline void add(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  UNROLL for (int i = 0; i < 9; i++) z[i] = x[i] + y[i];
}

/* sub sets z = x + 8p − y, of weight 1, for weights up to 7. */
static inline void sub(uint64_t *z, const uint64_t *x, const uint64_t *y) {
  uint64_t t[9];
  UNROLL for (int i = 0; i < 9; i++) t[i] = x[i] + 8 * (MASK58 >> (i == 8)) - y[i];
  z[0] = (t[0] & MASK58) + (t[8] >> 57);
  UNROLL for (int i = 1; i < 9; i++) z[i] = (t[i] & MASK58 >> (i == 8)) + (t[i - 1] >> 58);
}

/* negate sets z to p − z if mask, which has passed opaque, is all ones, for limbs within their widths. */
static void negate(uint64_t *z, uint64_t mask) {
  UNROLL for (int i = 0; i < 9; i++) z[i] ^= mask & MASK58 >> (i == 8);
}

/* ripple sets z = x + c, carried from limb to limb, and returns what lies above bit 521. */
static uint64_t ripple(uint64_t *z, const uint64_t *x, uint64_t c) {
  UNROLL for (int i = 0; i < 9; i++) c += x[i], z[i] = c & MASK58 >> (i == 8), c >>= 58 - (i == 8);
  return c;
}

/* canonical gives the limbs of the residue below p, for weights up to 7. A first pass leaves r < 2^521 and a carry
 * c < 16, with x ≡ r + c. If r + c + 1 reaches 2^521, the residue is r + c − p, and else r + c. */
static void canonical(uint64_t *z, const uint64_t *x) {
  uint64_t over[9], c = ripple(z, x, 0);
  ripple(z, z, c + ripple(over, z, c + 1));
}

static void set(uint64_t *z, const uint64_t *w) {
  UNROLL for (int j = 0; j < 9; j++)
    z[j] = (w[58 * j / 64] >> 58 * j % 64 | w[58 * j / 64 + 1] << 1 << (63 - 58 * j % 64)) & MASK58;
}

static void get(uint64_t *w, const uint64_t *x) {
  uint64_t z[9];
  canonical(z, x);
  UNROLL for (int j = 0; j < 9; j++) w[j] = 0;
  UNROLL for (int j = 0; j < 9; j++)
    w[58 * j / 64] |= z[j] << 58 * j % 64, w[58 * j / 64 + 1] |= z[j] >> 1 >> (63 - 58 * j % 64);
}

#include "words.h"

const field fastp_field521 = {"portable", run, 9, 18, 4, TWICE, table, pick};
#ifdef FASTP_X86

/* The field for MULX has an element in twelve words: limb j is word 4·(j mod 3) + j/3, so that vectors hold the limbs
 * by their index modulo 3; each fourth word means nothing. Sums carry, and all units leave limbs of at most
 * 2^58 + 2^7, the last too (gen/mulx521.go checks it): an element of weight 2 for the functions above, whose tables
 * it shares. */
static uint64_t *limb_x(uint64_t *memory, int element, int j) {
  return memory + FIELD_AT + 12 * element + j % 3 * 4 + j / 3;
}

static void table_x(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  for (int i = 0; i < x.n; i++) {
    uint64_t e[18];
    for (int j = 0; j < 18; j++) e[j] = *limb_x(memory, (j < 9 ? x.at : n.at) + i, j % 9);
    put(t, e, first + i, 0, size, secret);
    put(t, e + 9, first + i, 9, size, secret);
  }
}

static void pick_x(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  for (int i = 0; i < x.n; i++) {
    uint64_t e[18];
    fetch(e, e + 9, t, size, digit(memory, first + i));
    flip(e + 9, digit(memory, first + i));
    for (int j = 0; j < 18; j++) *limb_x(memory, (j < 9 ? x.at : n.at) + i, j % 9) = e[j];
  }
}

machine fastp_run_mulx521;
const field fastp_mulx521 = {"mulx", IF_MULX(IF_ASM521(fastp_run_mulx521)), 12, 18, 4, STEP, table_x, pick_x};
#endif
