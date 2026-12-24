/* A doubling on P-521 whose factors and sums stay uncarried, on words that wrap modulo 2^64 as the lanes of a vector do.
 * The step is that of dbl2-slope-frame in the formula catalogue, without Z, with Y = 2V and w = −2Y²:
 *   V' = (U + ν + w)(w − U − ν) + U² + ν²,  ν' = 2((V' + ν)² − V'² − U² − ν²),  w' = −8V'²,  U' = 2(2w'(U + ν²) + ν'²).
 * A unit is 2^58 and a word holds 64. An open square T has up to 17 units a limb for a factor of one unit. The factors
 * E = V' + ν (two units) and Q = w + 2p − U − ν (three) are not carried. T(E) can pass 64 units, which the subtractions
 * take back. The high parts in the three terms of V' can have 48, 16 and 16 units, but not together: U and ν lower Q,
 * and their sum stays within 48. The low parts add 3 + 1 + 1 units and the bias 6, in all 59. Q is not negative because a carry leaves each limb of w above the excess of U and ν.
 * Limbs of w bits: U, ν and V up to 2^w + 127 (limb 0: 199), w from 340 (500) to 2^w + 700. */
#include "check.h"

#define INLINE static inline __attribute__((always_inline))
#define EACH _Pragma("GCC unroll 9") for (int i = 0; i < 9; i++)
#define WIDTH(i) (58 - ((i) == 8))
#define P(i) ((1ull << WIDTH(i)) - 1)                /* the limbs of p */
#define N(i) ((1ull << 58) - 1 - ((i) == 0))         /* 2p in limbs of one unit */
typedef struct { uint64_t l[9]; } limbs;

/* carried gives 2^s·x after one carry step; the limbs of x have to be true values. */
INLINE limbs carried(limbs x, int s) {
  limbs z;
  EACH z.l[i] = (x.l[i] << s & P(i)) + (x.l[(i + 8) % 9] >> (WIDTH((i + 8) % 9) - s));
  return z;
}
/* part adds k times the column 64·c at the limb 'at', its low 58 bits there and the rest one limb higher; t^9 = 2. */
INLINE void part(limbs *z, u128 c, int at, int k) {
  z->l[at % 9] += ((uint64_t)c >> 6) * k * (1 + at / 9), z->l[(at + 1) % 9] += (uint64_t)(c >> 64) * k * (1 + (at + 1) / 9);
}
static __attribute__((noinline)) limbs square(limbs a) {
  limbs z = {{0}};
  u128 c[9] = {0};
  EACH _Pragma("GCC unroll 9") for (int j = i; j < 9; j++)
    c[(i + j) % 9] += (u128)(a.l[i] << (3 + (i + j > 8))) * (a.l[j] << (3 + (i != j)));
  EACH part(&z, c[i], i, 1);
  return z;
}
/* product gives a·b + 6p by six small products on the tower (p521_tower.c), for a of one unit and b of up to three. */
static __attribute__((noinline)) limbs product(limbs a, limbs b) {
  static const int thirds[6][2] = {{0, 0}, {1, 1}, {2, 2}, {0, 1}, {1, 2}, {0, 2}};
  static const int sign[6][5] = {{1, -1, -1}, {0, -1, 1, -1}, {0, 0, -1, -1, 1}, {0, 1}, {0, 0, 0, 1}, {0, 0, 1}}; /* at t^0 to t^4 */
  limbs z;
  EACH z.l[i] = (SPOIL(5) ? 18 : SPOIL(6) ? 4 : 6) * P(i);
  _Pragma("GCC unroll 6") for (int k = 0; k < 6; k++) {
    uint64_t x[3], y[3];
    u128 c[3] = {0};
    EACH if (i < 3) {
      int u = 3 * i + thirds[k][0], v = 3 * i + thirds[k][1];
      x[i] = 8 * (a.l[u] + (k > 2 ? a.l[v] : 0)), y[i] = 8 * (b.l[u] + (k > 2 ? b.l[v] : 0));
    }
    EACH c[(i / 3 + i % 3) % 3] += (u128)(x[i / 3] << (i / 3 + i % 3 > 2)) * y[i % 3];
    _Pragma("GCC unroll 5") for (int e = 0; e < 5; e++) EACH if (i < 3 && sign[k][e]) part(&z, c[i], e + 3 * i, sign[k][e]);
  }
  return z;
}

enum { K = SPOIL(2) ? 16 : 24, MORE = SPOIL(3) ? 24 : 36 }; /* multiples of 2p and of p that are added */
typedef struct { limbs nu, u, w, m, v, uu; } state; /* m and uu are the open squares of ν and U */
#define SUM(expression) ({ limbs z_; EACH z_.l[i] = expression; z_; })

static void first_half(state *s) {
  limbs p = carried(SUM(s->u.l[i] + s->nu.l[i] + s->w.l[i]), 0);
  limbs q = SUM(s->w.l[i] + (SPOIL(1) ? N(i) : 2 * P(i)) - s->u.l[i] - s->nu.l[i]), pq = product(p, q);
  s->uu = square(s->u);
  s->v = carried(SUM(pq.l[i] + s->uu.l[i] + s->m.l[i]), 0);
}
static void second_half(state *s) {
  limbs vv = square(s->v), ee = square(SUM(s->v.l[i] + s->nu.l[i])), um = carried(SUM(s->u.l[i] + s->m.l[i]), 1);
  limbs less = SUM(K * N(i) - vv.l[i]);
  s->w = carried(SUM(less.l[i] + MORE * P(i)), 3);
  s->nu = carried(SUM(ee.l[i] + less.l[i] - s->uu.l[i] - s->m.l[i]), 1);
  s->m = square(s->nu);
  limbs wm = product(s->w, um);
  s->u = carried(SUM(wm.l[i] + s->m.l[i]), 1);
}

static big value(limbs a) {
  big r = {{0}};
  EACH r = big_add(r, big_of(a.l[i], 58 * i));
  return r;
}
static big times(int k, big a) { return big_mul(big_of(k, 0), a); }
#define TOP(i) (P(i) + (i ? 128 : 200))
#define LEAST(i) (SPOIL(4) ? 200 : (i) ? 340 : 500)
static void start(state *s, int test) {
  EACH s->nu.l[i] = limb(test, 0, TOP(i)), s->u.l[i] = limb(test, 0, TOP(i)), s->w.l[i] = limb(test, LEAST(i), P(i) + 701);
  if (test % 8 == 6) EACH s->nu.l[i] = test / 8 % 2 ? 0 : TOP(i), s->u.l[i] = test / 16 % 2 ? 0 : TOP(i);
  if (test % 8 == 7) EACH s->w.l[i] = P(i), s->u.l[i] = s->nu.l[i] = test / 8 % 3 ? test / 8 % 3 / 2 * P(i) : random_word() % P(i);
  s->m = square(s->nu);
}

static void test(void) {
  big p = P521;
  /* operands that make limb 0 of a product negative with 3p and limb 8 with 4p */
  const limbs hard[2][2] = {{{{0, 1, 0, 0, 0, 1}}, {{0, 0, 0, 0, 2, P(0), 0, P(0)}}}, {{{1, 0, 0, 0, 0, 1}}, {{0, 0, 0, 2, 0, P(0), P(0)}}}};
  for (int k = 0; k < 2; k++)
    expect(congruent(value(product(hard[k][0], hard[k][1])), big_mul(value(hard[k][0]), value(hard[k][1])), p), "bias", k);
  for (int k = 0; k < 1500; k++) {
    state s;
    start(&s, k);
    big nu = value(s.nu), u = value(s.u), w = value(s.w), t = big_add(u, nu), uu = big_mul(u, u), m = big_mul(nu, nu);
    first_half(&s);
    expect(congruent(value(s.v), big_add(big_mul(big_add(w, t), big_sub(w, t)), big_add(uu, m)), p), "first half", k);
    EACH expect(s.v.l[i] <= TOP(i), "range of V", k), s.v.l[i] = k % 16 < 8 ? limb(k / 32 % 5, 0, TOP(i)) : s.v.l[i];
    big v = value(s.v), nu2 = big_mod(big_sub(times(4, big_mul(v, nu)), times(2, uu)), p), w2 = big_mod(times(-8, big_mul(v, v)), p);
    big u2 = times(2, big_add(times(2, big_mul(w2, big_mod(big_add(u, m), p))), big_mul(nu2, nu2)));
    limbs vv = square(s.v);
    EACH expect((K * N(i) + MORE * P(i) - vv.l[i]) >> (WIDTH(i) - 3) >= LEAST((i + 1) % 9), "carries into w", k);
    second_half(&s);
    int within = 1;
    EACH within &= s.nu.l[i] <= TOP(i) && s.u.l[i] <= TOP(i) && LEAST(i) <= s.w.l[i] && s.w.l[i] <= P(i) + 701;
    expect(within && congruent(value(s.nu), nu2, p) && congruent(value(s.w), w2, p) && congruent(value(s.u), u2, p), "second half", k);
  }
}
static void timing(void) {} /* no gain is stated */
