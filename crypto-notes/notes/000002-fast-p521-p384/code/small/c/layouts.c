/* The layouts of combs that are kept and read under secrets, and the joining of columns by two sums (chapters 5, 6). */
#include "comb.h"

/* Columns, tables, join and shift, by field for method 0 and by curve for the others. FASTP_COMB_START takes shapes in
 * curve.c. The argument there, with its c, t and T[i], covers tables and columns, and shows that 2R + T is odd and below n
 * in size. The rest depends on the join. After i < c columns, R is a sum of b[v]·2^(c·v) over the teeth, with each b[v]
 * odd and below 2^i in size. Such a sum with coefficients below 2^c in size is zero only if all of them are.
 * - FROM_TOP begins with R = T[c − 1], and a step fails for R = T. R − T is even and below 2n in size, so it has to be
 *   zero. Its coefficients d[v] are even and at most 2^(c−1) in size, and one of two things keeps them from all being zero.
 *   Without a shift, the places of the top tooth are bits − 1 or higher. There an odd number below 2^bits in size has a
 *   sign s at the top place and −s at the others. So the top b[v] stays s, and the top d[v] is 2s.
 *   With the shift c − 1, the last table has one more tooth 2^(c−1), which counts in t. It is added in T[c − 1] and taken
 *   off in the others. R keeps +2^(c−1) beside its sum, so R − T has 2^c more, and d[1] + 1 is odd.
 * - TWO_SUMS splits a column into A and B, by tables. The chords A + B, R + A, R + B and (R + A) + (R + B) fail for
 *   A = ±B, R = ±A, R = ±B and 2R + T = 0. A ± B is a sum over all teeth, as T is. R ± A has the odd coefficients b[v] at
 *   the teeth of B, so it is not zero, and with 4t < n it is below n/2 + 2t < n in size. The same holds for R ± B.
 * tests/program_test.c checks the conditions, and make check-layouts gives each layout to the checker of chapter 6. */
static const int best[][4] = {
    {4, 16, TWO_SUMS, 0}, {6, 15, TWO_SUMS, 0}, /* portable: P-384, P-521 */
    {4, 14, FROM_TOP, 3}, {8, 10, FROM_TOP, 0}, /* mulx */
    {8, 8, FROM_TOP, 7},  {8, 11, FROM_TOP, 0}, /* ifma */
    {8, 8, FROM_TOP, 7},  {8, 10, FROM_TOP, 0}, /* avx2 */
    {4, 16, FROM_TOP, 3}, {10, 8, FROM_TOP, 0}, /* neon */
    {4, 16, FROM_TOP, 3}, {10, 8, FROM_TOP, 0}, /* sve */
    {4, 14, FROM_TOP, 3}, {0},                  /* words */
    {8, 8, FROM_TOP, 7},  {8, 11, FROM_TOP, 0}, /* ifma128 */
};
static const int others[][2][4] = {
    {{8, 8, FROM_TOP, 7}, {8, 11, FROM_TOP, 0}},  /* FASTP_COMB_EIGHT */
    {{4, 16, FROM_TOP, 3}, {10, 8, FROM_TOP, 0}}, /* FASTP_COMB_TOP */
    {{4, 16, TWO_SUMS, 0}, {6, 15, TWO_SUMS, 0}}, /* FASTP_COMB_SUMS */
    {{14, 4, TWO_SUMS, 0}, {19, 4, TWO_SUMS, 0}}, /* FASTP_COMB_FOURS */
};

/* layout returns null for FASTP_COMB_START. */
const int *fastp_layout(const curve *c) {
  unsigned comb = (unsigned)c->method & FASTP_COMB;
  if (comb == FASTP_COMB_START) return 0;
  return comb ? others[(comb - FASTP_COMB_EIGHT) >> 8][c->bits == 521] : best[c->field];
}

/* meet ends k chords between points over F, as chords in formulas.c does: slope has the k products m·l and s the sums of
 * the x, each with one more element behind, in which s has Q. The sums (x, n) are over F·2Q. n is left out if it is
 * empty. It uses up slope, s and r. */
static void meet(frame f, vec x, vec n, vec slope, vec s, vec r) {
  int k = x.n;
  vec squares = take(&f, k + 1), y = slice(squares, 0, k);
  add(f, elem(slope, k), elem(s, k), elem(s, k));
  sqr(f, squares, slope);            /* m², W = 4Q² */
  if (!n.n) s = slice(s, 0, k);
  mul(f, s, s, elem(squares, k));    /* W·s, C = W·Q */
  sub(f, x, y, slice(s, 0, k));      /* X = m² − W·s */
  if (!n.n) return;
  mul(f, r, r, elem(s, k));
  sub(f, y, x, slice(s, 0, k));
  add(f, y, y, x);
  mul(f, y, y, slice(slope, 0, k));
  sub(f, n, y, r);                   /* N = m·(2X − W·s) − C·r */
}

/* two_sums joins c ≥ 3 columns of four points T0 to T3 without a doubling. From the last column down it makes A = T0 + T2
 * and B = T1 + T3, and sets R ← (R + A) + (R + B) = 2R + A + B, or R = A + B at first (catalogue,
 * column-4-prepared-31m8s). The rows of xs and ns have Ti of all columns; those of column j are over D[j], or over 1 if
 * D is empty. For the differences h0 and h1 of x in its two pairs, a column has p = h0·h1 and g = 2D·p. If z is the
 * denominator so far, A and B come over F = g·z, and the last chord of the column before has brought R there: its
 * cofactor was g. r gets (X, N, F², F³), N only if both. F is zero if a chord has met equal x. It uses up the points. */
void fastp_two_sums(frame f, vec xs, vec ns, int c, vec D, vec r, int both) {
  vec h = take(&f, 2 * c), m = take(&f, 2 * c), p = take(&f, c), g = take(&f, c);
  vec first = take(&f, 4), F = elem(first, 3), slope = take(&f, 3), s = take(&f, 3), sums = take(&f, 2);
  vec x = take(&f, 2), n = take(&f, 2), e = take(&f, 2), X = take(&f, 2), N = take(&f, 2), last = take(&f, 4);
  vec z = elem(r, 3), low[2] = {slice(xs, 0, 2 * c), slice(ns, 0, 2 * c)};
  vec high[2] = {slice(xs, 2 * c, 4 * c), slice(ns, 2 * c, 4 * c)};
  sub(f, h, low[0], high[0]);
  sub(f, m, high[1], low[1]);
  add(f, low[0], low[0], high[0]);
  add(f, low[1], low[1], high[1]);
  mul(f, p, slice(h, 0, c), slice(h, c, 2 * c));
  mul(f, slice(m, 0, c), slice(m, 0, c), slice(h, c, 2 * c)); /* the cofactors are h1·z and h0·z */
  mul(f, slice(m, c, 2 * c), slice(m, c, 2 * c), slice(h, 0, c));
  add(f, g, p, p);
  if (D.n) mul(f, g, g, D);
  for (int part = 0; part < 3; part++) { /* the last column, a loop over those down to column 1, and column 0 */
    int top = part == 0, loop = part == 1, end = part == 2, j = top ? c - 1 : loop;
    if (loop) fastp_emit(f.p, REPEAT, c - 2, 0, 0, 0);
    for (int i = 0; i < 2; i++) {
      fetch(f, elem(first, i), elem(m, i * c + j), loop);
      fetch(f, elem(s, i), elem(xs, i * c + j), loop);
      fetch(f, elem(sums, i), elem(ns, i * c + j), loop);
    }
    fetch(f, elem(first, 2), elem(p, j), loop);
    if (D.n) fetch(f, F, elem(g, j), loop);
    if (!top) mul(f, slice(first, 0, 3 + !!D.n), slice(first, 0, 3 + !!D.n), z);
    if (!D.n) add(f, F, elem(first, 2), elem(first, 2));
    mov(f, elem(s, 2), elem(first, 2));
    meet(f, x, n, slice(first, 0, 3), s, sums); /* A, B */

    if (!top) {
      sub(f, e, X, x);
      add(f, slice(s, 0, 2), X, x);
      add(f, sums, N, n);
      sub(f, n, n, N);
      add(f, F, F, F);
      mul(f, elem(s, 2), elem(e, 0), elem(e, 1));
      mul(f, elem(slope, 0), elem(n, 0), elem(e, 1));
      mul(f, elem(slope, 1), elem(n, 1), elem(e, 0));
      mul(f, F, F, elem(s, 2));
      meet(f, x, n, slope, s, sums); /* R + A, R + B */
    }

    vec s3 = slice(last, 0, 2), Qm = slice(last, 1, 3), m3 = slice(last, 2, 4); /* s, Q, m, 2Q */
    vec y = slice(r, 1, end ? 1 + both : 2);
    add(f, elem(last, 0), elem(x, 0), elem(x, 1));
    sub(f, elem(last, 1), elem(x, 0), elem(x, 1));
    sub(f, elem(last, 2), elem(n, 1), elem(n, 0));
    if (y.n) add(f, elem(sums, 0), elem(n, 0), elem(n, 1));
    add(f, F, F, F);
    mul(f, z, F, elem(last, 1));
    if (!end) {
      fetch(f, F, elem(g, j - 1), loop);
      mul(f, Qm, Qm, F);
    }
    meet(f, elem(r, 0), y, m3, s3, elem(sums, 0));
    if (!end) {
      mov(f, X, elem(r, 0));
      mov(f, N, elem(r, 1));
    }
    if (loop) fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  }
  sqr(f, elem(r, 2), z);
  mul(f, z, z, elem(r, 2));
}
