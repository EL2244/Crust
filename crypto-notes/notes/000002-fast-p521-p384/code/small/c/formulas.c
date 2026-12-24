/* The group law, written once for both curves on runs of field elements. A point (x, y) "over F" is stored as (X, N) =
 * (x·F², 2y·F³): points over one F are affine points of an isomorphic curve, and the chord formula, which reads no
 * coefficient, adds them there (note, chapter 3). This file needs the types and macros of comb.h, and the four
 * functions behind mul, sqr, add, sub, mov and take. Those of comb.c write a program; examples/direct.c has four that
 * compute at once. mul repeats a shorter b and mov a shorter a, runs may be empty, and up to seven terms are added
 * before a product or a difference. */
#include "comb.h"

/* cofactors takes the h[i] with the same i modulo q.n as a group. It sets q to the products of the groups, and l[i] to
 * the product of the others in the group of h[i], in 3m − 5 products for m ≥ 2 elements: Montgomery's trick without its
 * inversion (chapter 3). */
void cofactors(frame f, vec l, vec q, vec h) {
  int k = h.n / (2 * q.n) * q.n, rest = h.n - k; /* the elements from k to rest are left over */
  vec lo = slice(h, 0, k), hi = slice(h, rest, h.n);
  if (h.n == 2 * q.n) {
    mul(f, q, lo, hi);
    mov(f, slice(l, 0, k), hi);
    mov(f, slice(l, k, h.n), lo);
    return;
  }
  vec pairs = take(&f, rest), others = take(&f, rest);
  mul(f, slice(pairs, 0, k), lo, hi);
  mov(f, slice(pairs, k, rest), slice(h, k, rest));
  cofactors(f, others, q, pairs);
  mul(f, slice(l, 0, k), slice(others, 0, k), hi);
  mov(f, slice(l, k, rest), slice(others, k, rest));
  mul(f, slice(l, rest, h.n), slice(others, 0, k), lo);
}

/* common takes two or more points as plane_leave leaves them, (x[i], n[i]·z[i]²) over z[i]/3. It brings them over F,
 * the product of the z[i], and sets q = (F², F³). It uses up z. */
void fastp_common(frame f, vec x, vec n, vec z, vec q) {
  vec l = take(&f, x.n), F2 = elem(q, 0), F3 = elem(q, 1), k = elem(z, 0);
  cofactors(f, l, F3, z);
  add(f, z, l, l);
  add(f, l, l, z); /* l = F/(z/3) */
  sqr(f, F2, F3);
  mul(f, F3, F3, F2);
  sqr(f, z, l);
  mul(f, x, x, z);
  mul(f, n, n, l);
  add(f, k, F2, F2);
  add(f, k, k, F2);
  sub(f, k, k, zero); /* carries */
  add(f, elem(l, 0), k, k);
  add(f, k, k, elem(l, 0)); /* (z·l)² = 9F² */
  mul(f, n, n, k);
}

/* chords is level and last_level, the latter if over is not empty. It is the chord from its midpoint for inputs that
 * hold 2y (chapter 3, sum and tree-4): for one pair, with h = x1 − x2, m = n2 − n1, W = 4h² and s = x1 + x2, the sum is
 * X = m² − W·s and N = m·(2X − W·s) − W·h·(n1 + n2), over F·2h. g divides the lengths of all runs. Single products
 * stand behind the runs that have a factor in common with them, so that a field with lanes makes them in the same
 * call. */
static vec chords(frame f, vec x1, vec n1, vec x2, vec n2, vec zx, vec zn, int g, vec over, vec z) {
  int k = x2.n, w = x1.n, e = zx.n, fused = fastp_chords(f) && w == k && k % 4 == 0 && (g == 1 || g % 4 == 0);
  vec mD = take(&f, w + g), sQZ = take(&f, k + g + e), rZ = take(&f, fused ? 0 : w + e);
  vec m = slice(mD, 0, w), d = slice(mD, w, w + g), s = slice(sQZ, 0, k), q = slice(sQZ, k, k + g), r = slice(rZ, 0, w);
  vec h = slice(m, 0, k), l = s;
  /* Q is the product of the differences h in a group, and l that of the others, so that m·l is minus the slope over
   * D = 2Q. In a last level F is the product of all over[i]·2h[i], and l that of the others. */
  fastp_linear(f, LESS, h, slice(x1, 0, k), x2);
  if (over.n) {
    mul(f, over, over, h);
    add(f, over, over, over);
    cofactors(f, l, elem(z, 1), over);
    mul(f, q, h, l);
    sqr(f, elem(z, 0), elem(z, 1));
    mul(f, elem(z, 1), elem(z, 1), elem(z, 0));
  } else if (k > g) {
    cofactors(f, l, q, h);
  } else {
    mov(f, q, h);
  }
  add(f, d, q, q);
  enum code sum = over.n || k > g ? PLUS : ADD, difference = sum + 1; /* m is squared: with a cofactor, or carried */
  fastp_linear(f, difference, slice(m, 0, k), n2, slice(n1, 0, k));
  if (!fused) fastp_linear(f, sum, slice(r, 0, k), slice(n1, 0, k), n2);
  if (w > k) { /* the same for −n2 */
    fastp_linear(f, MINUS, slice(r, k, w), slice(n1, 0, k), n2);
    mov(f, slice(m, k, w), zero);
    fastp_linear(f, difference, slice(m, k, w), slice(m, k, w), slice(r, 0, k));
  }
  if (over.n || k > g) mul(f, m, m, l);
  if (fused) { /* CHORD makes s, r and what follows from them */
    vec W = take(&f, g);
    sqr(f, W, d);
    mul(f, q, q, W);
    mul(f, zx, zx, W);
    add(f, zn, zn, zn);
    mul(f, zn, zn, q);
    fastp_chord(f, x1, n1, x2, n2, m, W, q);
    return d;
  }
  fastp_linear(f, PLUS, s, slice(x1, 0, k), x2);
  mov(f, slice(sQZ, k + g, k + g + e), zx);
  add(f, slice(rZ, w, w + e), zn, zn);
  vec mW = take(&f, w + g);
  sqr(f, mW, mD);                        /* m², W = D² */
  mul(f, sQZ, sQZ, slice(mW, w, w + g)); /* W·s, C = W·Q, F²·D² */
  mul(f, rZ, rZ, q);                     /* C·r, F³·D³, since C took the place of Q */
  for (int i = 0; i < w; i += k) {
    sub(f, slice(x1, i, i + k), slice(mW, i, i + k), s); /* X = m² − W·s */
    fastp_linear(f, LESS, slice(mW, i, i + k), slice(x1, i, i + k), s);
  }
  fastp_linear(f, PLUS, slice(mW, 0, w), slice(mW, 0, w), x1);
  mul(f, m, slice(mW, 0, w), m);
  sub(f, n1, m, r); /* N = m·(2X − W·s) − C·r */
  mov(f, zx, slice(sQZ, k + g, k + g + e));
  mov(f, zn, slice(rZ, w, w + e));
  return d;
}

/* level adds the points (x2[i], n2[i]) to (x1[i], n1[i]), and uses up x2 and n2. If x1 and n1 are twice as long, their
 * second halves get the differences. The pairs with the same i modulo g are a group. If those of group j are over F,
 * their sums are over F·d[j] for the d returned, which lasts until f hands out elements again. If a pair has equal x,
 * d[j] is zero. Further points (zx[i], zn[i]) of the groups, or (F², F³), are brought over F·d too. */
vec fastp_level(frame f, vec x1, vec n1, vec x2, vec n2, vec zx, vec zn, int g) {
  return chords(f, x1, n1, x2, n2, zx, zn, g, none, none);
}

/* last_level adds two or more pairs, each over its own over[i]. The sums are over one F, and z = (F², F³). It uses up
 * over. */
void fastp_last_level(frame f, vec x1, vec n1, vec x2, vec n2, vec over, vec z) {
  chords(f, x1, n1, x2, n2, none, none, x2.n, over, z);
}

/* grow adds and subtracts teeth: (x, n) begins with g points, and (tx, tn) with rows of g teeth. Row v doubles the
 * points, so that those from place g·j on have taken off row v if j has bit v, and else added it. All points are over
 * one F, and what stands behind the rows, points or (F², F³), follows it. It uses up the rows. */
void fastp_grow(frame f, vec x, vec n, vec tx, vec tn, int g, int rows) {
  vec x2 = take(&f, x.n / 2), n2 = take(&f, x.n / 2);
  for (int v = 0; v < rows; v++) {
    int k = g << v, next = g * (v + 1);
    mov(f, slice(x2, 0, k), slice(tx, g * v, next));
    mov(f, slice(n2, 0, k), slice(tn, g * v, next));
    level(f, slice(x, 0, 2 * k), slice(n, 0, 2 * k), slice(x2, 0, k), slice(n2, 0, k), slice(tx, next, tx.n),
        slice(tn, next, tn.n), 1);
  }
}

/* step sets R ← 2R + T by the parabola through R, R and T (catalogue, step-5r4). STEP in lanes makes its 17 products
 * in five rounds of up to four; this order suits products in twos and threes. R = (X, N) is over F, then over F·E, and
 * T = (x, n) over 1. The state s is (F², F³, X, w, b), where b = x·F² looks ahead to T, and N = w − m·F³ still lacks
 * its term in the n of the step before, m. t holds x, n, m and v, the x of the next step. If R = T or 2R = −T, F
 * becomes zero. */
void fastp_step(frame f, vec s, vec t) {
  vec z = elem(s, 0), e = elem(s, 1), X = elem(s, 2), w = elem(s, 3), b = elem(s, 4);
  vec x = elem(t, 0), n = elem(t, 1), m = elem(t, 2), v = elem(t, 3);
  vec h = take(&f, 1), H = take(&f, 1), N = take(&f, 1), r = take(&f, 1), I = take(&f, 1), E = take(&f, 1);
  vec EE = take(&f, 1), d = take(&f, 1), j = take(&f, 1), k = take(&f, 1);
  sub(f, h, b, X);
  add(f, H, b, X);
  add(f, H, H, X); /* H = h + 3X */

  mul(f, N, m, e);
  mul(f, r, n, e);
  sqr(f, I, h);
  sub(f, N, w, N);
  sub(f, r, r, N);
  add(f, I, I, I); /* I = 2h² */

  mul(f, H, H, I);
  mul(f, d, N, h);
  sqr(f, E, r);
  add(f, H, H, H);
  sub(f, E, E, H); /* E = r² − 4h²·(h + 3X), zero for R = T (h = r = 0) and for R + T = −R */
  add(f, d, d, d); /* d = 2N·h */

  mul(f, k, r, E);
  mul(f, j, d, I);
  sqr(f, EE, E);
  add(f, k, k, j); /* k = r·E + d·I */
  add(f, j, j, k); /* j = k + d·I */
  add(f, k, k, k);

  mul(f, j, j, N);
  mul(f, z, z, EE);
  add(f, j, j, j);
  add(f, j, j, EE);

  mul(f, w, k, j); /* w = 2k·(2j·N + E²) */
  mul(f, d, k, d);
  mul(f, E, E, EE);
  mul(f, X, x, z);
  mul(f, e, e, E);
  mul(f, b, v, z);
  add(f, X, X, d); /* X = x·F² + 2k·d, over the new F */
}

/* plane_double doubles the state p = (σ, η, t, H) in the slope plane, where w = H − σ and e = w − t, in two rounds of
 * four products (chapter 2, plane-dbl-w-4m4s). For the x-coordinates x0, x1, x2 of P, 2P, 4P and the sum s of the
 * slopes at P and 2P, (σ : t : e) = (s² : x0 − x1 : x1 − x2), and η keeps track of the common factor. The four elements
 * behind p are scratch. */
void fastp_plane_double(frame f, vec p) {
  vec s = elem(p, 0), eta = elem(p, 1), t = elem(p, 2), h = elem(p, 3);
  vec ee = elem(p, 4), g = elem(p, 5), u = elem(p, 6), tt = elem(p, 7);
  sub(f, u, h, s);
  sub(f, ee, u, t);
  sqr(f, tt, t);
  sqr(f, u, u);
  mul(f, g, s, ee); /* G = σ·e */
  sqr(f, ee, ee);
  sub(f, u, g, u); /* G − w² */
  mul(f, h, tt, u);
  mul(f, s, ee, g);
  mul(f, eta, eta, u);
  sqr(f, t, u);
}

/* plane_enter sets p, four elements, to the state of the affine point xn = (x, n) for a = −3 (plane-entry-6m5s), with
 * η six times as large, in four rounds of products. It sets off = n² − 4·(x³ − 3x), which is 4b on the curve. */
void fastp_plane_enter(frame f, vec p, vec xn, vec off) {
  vec x = elem(xn, 0), n = elem(xn, 1), u = take(&f, 4), v = take(&f, 4), LD = take(&f, 2);
  vec u0 = elem(u, 0), u1 = elem(u, 1), u2 = elem(u, 2), u3 = elem(u, 3);
  vec v0 = elem(v, 0), v1 = elem(v, 1), v2 = elem(v, 2), v3 = elem(v, 3), L = elem(LD, 0), D = elem(LD, 1);
  sqr(f, slice(u, 0, 2), slice(xn, 0, 2)); /* x², g = n² */

  sub(f, u0, u0, one);
  add(f, u2, u0, u0);
  add(f, u2, u2, u0); /* L = 3x² − 3 */
  sub(f, u0, u0, one);
  sub(f, u0, u0, one);
  mov(f, u3, u1);
  mov(f, off, u1);
  mov(f, L, u2);
  mov(f, slice(v, 0, 3), slice(u, 0, 3));
  mov(f, v0, x);
  add(f, v3, x, x);
  add(f, v3, v3, x);
  mul(f, u, u, v); /* x³ − 3x, g², L², 3g·x */

  add(f, u0, u0, u0);
  sub(f, off, off, u0);
  sub(f, off, off, u0);
  sub(f, D, u3, u2); /* D = 3g·x − L² */
  mov(f, v0, D);
  mul(f, LD, LD, v0); /* L·D, D² */

  add(f, L, L, L);
  sub(f, v2, L, u1); /* r = 2L·D − g² */
  mov(f, v3, v2);
  add(f, v1, v2, v2);
  mov(f, u3, u1);
  mov(f, u0, D);
  add(f, u1, n, n);
  add(f, u1, u1, n);
  mov(f, u2, v2);
  mul(f, p, u, v); /* D³, 6n·r, r², H = g²·r */
}

/* plane_leave turns the states (σ, η, t, H) = (n[i], z[i], x[i], h[i]) into points (x[i], n[i]·z[i]²) over z[i]/3, for
 * a = −3 (chapter 2, plane-exit-point-7m4s, with the factors 3 and 216 moved). */
void fastp_plane_leave(frame f, vec x, vec n, vec z, vec h) {
  vec l = take(&f, x.n);
  add(f, l, h, x); /* l = σ + e + 2t = H + t */
  mul(f, x, x, n);
  mul(f, n, n, z);
  sqr(f, z, z);
  mul(f, z, z, n); /* Z = η³·σ */
  add(f, x, x, x);
  add(f, x, x, x); /* v = 4σ·t */
  mul(f, n, h, x); /* b = v·H */
  sqr(f, h, l);
  add(f, x, x, h); /* u = l² + v */
  mul(f, l, l, n);
  add(f, h, l, l);
  add(f, l, h, l);
  add(f, l, l, l);
  sqr(f, h, x);
  sub(f, h, h, l);
  mul(f, h, h, x);
  add(f, x, h, h);
  add(f, x, x, h); /* X = 3u·(u² − 6l·b) */
  add(f, n, n, n); /* N = 2b·Z², of which common makes the last product */
}
