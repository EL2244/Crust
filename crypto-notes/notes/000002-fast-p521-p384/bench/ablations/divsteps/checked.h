/* Inversion of a public number by a candidate and a check (chapter 7; proofs/NistP/Inversion/Vartime.lean). A binary
 * GCD in variable time decides on the top and bottom words alone, and can go wrong. One product checks its result. */
enum { HALVINGS = 62, BLOCKS = 18 };
typedef struct { const uint64_t *m; int size; uint64_t undo[BLOCKS + 1][9], one[9]; } checker;

/* prepare takes scale, the result of INVERT for 1. With R = 2^(64·size), undo[j] = scale·R·2^(64 − 62j), one = scale/R. */
static void prepare(checker *t, const uint64_t *m, int size, const uint64_t *scale) {
  uint64_t unit[9] = {1}, shift[9];
  t->m = m, t->size = size;
  memcpy(t->one, scale, 72), fastp_mul(t->one, unit, m, size);
  fastp_power_of_two(shift, 64 * size - HALVINGS, m);
  fastp_power_of_two(t->undo[0], 128 * size + 64, m), fastp_mul(t->undo[0], scale, m, size);
  for (int j = 1; j <= BLOCKS; j++) memcpy(t->undo[j], t->undo[j - 1], 72), fastp_mul(t->undo[j], shift, m, size);
}

/* block halves 62 times on the top words a1, b1 and the bottom words a0, b0, and gives the matrix (f0, g0, f1, g1). */
__attribute__((target("bmi,bmi2"), noinline)) static void block(uint64_t *t, uint64_t a1, uint64_t a0, uint64_t b1, uint64_t b0) {
  uint64_t f0 = 1, g0 = 0, f1 = 0, g1 = 1, stop = (uint64_t)1 << HALVINGS, k = __builtin_ctzll(a0 | stop);
  while (a0 >>= k, a1 >>= k, f1 <<= k, g1 <<= k, (stop >>= k) > 1) { /* a is odd: a, b = |a − b|, min(a, b) */
    uint64_t d0 = a0 - b0, e0 = b0 - a0, e1 = b1 - a1, d1 = a1, f = f0, g = g0;
    k = __builtin_ctzll(d0 | stop), f0 += f1, g0 += g1;
    __asm__("subq %[b1], %[d1]; cmovc %[a1], %[b1]; cmovc %[e1], %[d1]; cmovc %[a0], %[b0]; cmovc %[e0], %[d0]; cmovc %[f], %[f1]; cmovc %[g], %[g1]"
            : [d1] "+&r"(d1), [b1] "+&r"(b1), [d0] "+&r"(d0), [b0] "+&r"(b0), [f1] "+&r"(f1), [g1] "+&r"(g1)
            : [a1] "r"(a1), [e1] "r"(e1), [a0] "r"(a0), [e0] "r"(e0), [f] "r"(f), [g] "r"(g) : "cc");
    a0 = d0, a1 = d1;
  }
  t[0] = f0, t[1] = g0, t[2] = f1, t[3] = g1;
}

/* After k halvings a·2^k ≡ ±u·x and b·2^k ≡ ∓v·x, with u·b + v·a = m: while a, b > 0, u and v need no reduction. */
__attribute__((target("bmi,bmi2"))) static void candidate(uint64_t *z, const uint64_t *x, const checker *t) {
  uint64_t words[2][4][11] = {0}, (*now)[11] = words[0], (*next)[11] = words[1], minus = 0; /* a, b, u, v */
  int n = t->size, j;
  memcpy(now[0], x, 72), memcpy(now[1], t->m, 72), now[2][0] = 1;
  for (j = 0; j < BLOCKS; j++) {
    const uint64_t *a = now[0], *b = now[1];
    while (n > 1 && !(a[n - 1] | b[n - 1])) n--;
    if (n == 1 && !a[0]) break;
    int up = n > 1 ? __builtin_clzll(a[n - 1] | b[n - 1]) : 0, below = n > 1 ? n - 2 : 0;
    uint64_t a1 = a[n - 1] << up | a[below] >> 1 >> (63 - up), b1 = b[n - 1] << up | b[below] >> 1 >> (63 - up);
    uint64_t e[4];
    block(e, a1, a[0], b1, b[0]);
    uint64_t f0 = e[0], g0 = e[1], f1 = e[2], g1 = e[3], turned = (f0 * g1 - g0 * f1) >> 63; /* the determinant is ±2^62 */
    const uint64_t *y = now[turned], *w = now[!turned], p0 = e[turned], q0 = e[!turned], p1 = e[2 + !turned], q1 = e[2 + turned];
    __int128 s = (u128)p0 * y[0] - (u128)q0 * w[0], r = (u128)p1 * w[0] - (u128)q1 * y[0];
    for (int i = 1; i <= n; i++) { /* a, b = ±(f0·a − g0·b)/2^62, ±(g1·b − f1·a)/2^62; word n of a and b is 0 */
      uint64_t s0 = (uint64_t)s, r0 = (uint64_t)r;
      s = (s >> 64) + (u128)p0 * y[i] - (u128)q0 * w[i], r = (r >> 64) + (u128)p1 * w[i] - (u128)q1 * y[i];
      next[0][i - 1] = s0 >> HALVINGS | (uint64_t)s << (64 - HALVINGS), next[1][i - 1] = r0 >> HALVINGS | (uint64_t)r << (64 - HALVINGS);
    }
    next[0][n] = next[1][n] = 0;
    u128 u = 0, v = 0;
    for (int i = 0; i <= j && i <= t->size; i++, u >>= 64, v >>= 64) { /* u, v = f0·u + g0·v, f1·u + g1·v */
      next[2][i] = (uint64_t)(u += (u128)f0 * now[2][i] + (u128)g0 * now[3][i]);
      next[3][i] = (uint64_t)(v += (u128)f1 * now[2][i] + (u128)g1 * now[3][i]);
    }
    uint64_t (*old)[11] = now;
    now = next, next = old, minus ^= turned;
  }
  uint64_t *v = now[3], q = v[0] * t->m[9]; /* v ≤ 2^62·m, and (v + q·m)/2^64 < 2m */
  u128 c = ((u128)q * t->m[0] + v[0]) >> 64;
  for (int i = 1; i <= 9; i++, c >>= 64) v[i - 1] = (uint64_t)(c += (u128)q * (i < 9 ? t->m[i] : 0) + v[i]);
  fastp_reduce(z, v, t->m), fastp_mul(z, t->undo[j], t->m, t->size);
  if (!minus) fastp_sub(z, t->m, z);
}

/* accepted says whether z = scale/x. */
static int accepted(const uint64_t *z, const uint64_t *x, const checker *t) {
  uint64_t y[9];
  memcpy(y, z, 72), fastp_mul(y, x, t->m, t->size);
  return fastp_in_range(z, t->m) && !memcmp(y, t->one, 72);
}
