/* Other programs for the sum of [k]G, in the terms of code/small/c/comb.h. */

/* Additions in sequence. A running sum is (X, Y) = (x·F², y·F³), and the tables hold (x, n) = (x, 2y). Jacobian sums
 * keep Z = F/2, the others FF = F² and G = F³/2. In nine multiplications Y holds H, of which y·F³ is H − n·G for the
 * entry added last. Each name is a run of elements, one for each sum. */
typedef struct { vec X, Y, Z, FF, G, rh, squares, V, J; } running;
static int sequence(void) { return form == JACOBIAN_SUMS || form == XYZZ_SUMS || form == NINE_SUMS; }

#define PARTS(s)                                                                                                   \
  int c = s.X.n;                                                                                                   \
  vec X = s.X, Y = s.Y, Z = s.Z, FF = s.FF, G = s.G, V = s.V, J = s.J, r = slice(s.rh, 0, c), h = slice(s.rh, c, 2 * c); \
  vec rr = slice(s.squares, 0, c), hh = slice(s.squares, c, 2 * c);                                                \
  (void)Z, (void)J

/* products writes d = a·b and e = x·y, as one instruction if single elements stand side by side. */
static void products(frame f, vec d, vec a, vec b, vec e, vec x, vec y) {
  if (d.n == 1 && e.at == d.at + 1 && x.at == a.at + 1 && (y.at == b.at || y.at == b.at + 1)) {
    mul(f, ((vec){d.at, 2}), ((vec){a.at, 2}), ((vec){b.at, 1 + y.at - b.at}));
  } else {
    mul(f, d, a, b);
    mul(f, e, x, y);
  }
}

/* chord ends an addition, given r, r², h³, Y·h³ in Y and V = X·h² or, in nine, V = U·h² for the entry's U = X + h. */
static void chord(frame f, running s, vec cube) {
  PARTS(s);
  (void)FF, (void)G, (void)h, (void)hh;
  add(f, X, V, V);
  if (form == NINE_SUMS) {
    sub(f, X, X, cube);
    sub(f, X, rr, X);
    last_sub(f, V, V, X);
    mul(f, Y, V, r);
    return;
  }
  add(f, X, X, cube);
  sub(f, X, rr, X);
  sub(f, V, V, X);
  mul(f, V, V, r);
  last_sub(f, Y, V, Y);
}

/* start_sum adds (x, n) to the affine points in X and Y, over F = 2·(x − X): 4M + 2S, or chain-start-3m2s. */
static void start_sum(frame f, running s, vec x, vec n) {
  PARTS(s);
  (void)rr;
  sub(f, Z, x, X);
  sub(f, r, n, Y);
  add(f, h, Z, Z);
  sqr(f, s.squares, s.rh);
  mul(f, V, form == NINE_SUMS ? x : X, hh);
  mul(f, G, Z, hh);
  if (form != JACOBIAN_SUMS) mov(f, FF, hh);
  if (form != NINE_SUMS) mul(f, Y, Y, G);
  chord(f, s, G);
}

/* powers sets FF and G of Jacobian sums, and J = F. */
static void powers(frame f, running s) {
  if (form != JACOBIAN_SUMS) return;
  add(f, s.J, s.Z, s.Z);
  sqr(f, s.FF, s.J);
  mul(f, s.G, s.FF, s.Z);
}

/* next_sum adds (x, n), and uses them up: 8M + 3S, 8M + 2S or chain-add-7m2s, for which n has that of the entry before
 * added to it. */
static void next_sum(frame f, running s, vec x, vec n) {
  PARTS(s);
  (void)rr;
  powers(f, s);
  products(f, x, x, FF, n, n, G);
  sub(f, h, x, X);
  sub(f, r, n, Y);
  sqr(f, s.squares, s.rh);
  products(f, J, h, hh, V, form == NINE_SUMS ? x : X, hh);
  if (form == JACOBIAN_SUMS) {
    mul(f, Z, Z, h);
    mul(f, Y, Y, J);
  } else {
    mul(f, FF, FF, hh);
    if (form == NINE_SUMS) mul(f, G, G, J);
    else products(f, G, G, J, Y, Y, J);
  }
  chord(f, s, J);
}

/* end_sum forms Y of the sums in nine; n is that of the entry added last. */
static void end_sum(frame f, running s, vec n) {
  if (form != NINE_SUMS) return;
  mul(f, s.V, n, s.G);
  sub(f, s.Y, s.Y, s.V);
}

/* side_by_side does what tree does in comb.c: it adds the rows in sequence, all columns at once. The last addition also
 * brings the columns over one F. */
static void side_by_side(frame f, vec xs, vec ns, int columns, int n, vec z) {
  running s = {slice(xs, 0, columns), slice(ns, 0, columns), take(&f, columns), take(&f, columns), take(&f, columns),
      take(&f, 2 * columns), take(&f, 2 * columns), take(&f, columns), take(&f, columns)};
  PARTS(s);
#define ROW_OF(v, i) slice(v, (i) * c, (i) * c + c)
  vec kept = take(&f, c), U = ROW_OF(xs, n - 1), S = ROW_OF(ns, n - 1);
  start_sum(f, s, ROW_OF(xs, 1), ROW_OF(ns, 1));
  if (form == NINE_SUMS) {
    mov(f, kept, ROW_OF(ns, n - 2));
    for (int i = n - 2; i > 1; i--) add(f, ROW_OF(ns, i), ROW_OF(ns, i), ROW_OF(ns, i - 1));
  }
  for (int i = 2; i < n - 1; i++) next_sum(f, s, ROW_OF(xs, i), ROW_OF(ns, i));
  end_sum(f, s, kept);
  powers(f, s);
  mul(f, U, U, FF);
  mul(f, S, S, G);
  if (form == JACOBIAN_SUMS) {
    add(f, Y, Y, Y);
    add(f, S, S, S);
    fastp_last_level(f, X, Y, U, S, J, z);
    return;
  }
  /* As last_level, over twice the product of all G·h: h and r take the factor F² times the other G·h. */
  sub(f, h, U, X);
  sub(f, r, S, Y);
  add(f, U, U, X);
  add(f, S, S, Y);
  mul(f, G, G, h);
  cofactors(f, J, elem(z, 1), G);
  mul(f, J, J, FF);
  mul(f, s.rh, s.rh, J);
  add(f, elem(z, 1), elem(z, 1), elem(z, 1));
  sqr(f, elem(z, 0), elem(z, 1));
  mul(f, elem(z, 1), elem(z, 1), elem(z, 0));
  sqr(f, s.squares, s.rh);
  mul(f, U, U, hh);
  mul(f, h, h, hh);
  mul(f, S, S, h);
  sub(f, X, rr, U);
  add(f, V, X, X);
  sub(f, U, U, V);
  mul(f, U, U, r);
  sub(f, Y, U, S); /* 2y·F³ */
}

/* doubling doubles a running sum for a = −3: 4M + 4S in Jacobian coordinates, else 7M + 2S. */
static void doubling(frame f, running s) {
  PARTS(s);
  if (form == JACOBIAN_SUMS) {
    add(f, J, Z, Z);
    sqr(f, FF, J);
  }
  sub(f, V, X, FF);
  add(f, J, X, FF);
  add(f, r, J, J);
  add(f, J, J, r);
  mul(f, r, V, J); /* 3(X − F²)(X + F²) */
  add(f, h, Y, Y);
  if (form == JACOBIAN_SUMS) {
    mul(f, Z, Z, h);
    sqr(f, h, Y);
    add(f, h, h, h);
    add(f, J, h, h);
    mul(f, V, X, J);
    sqr(f, s.squares, s.rh);
    add(f, Y, hh, hh); /* 8Y⁴ */
  } else {
    sqr(f, s.squares, s.rh);
    products(f, J, h, hh, V, X, hh);
    mul(f, FF, FF, hh);
    products(f, G, G, J, Y, Y, J);
  }
  add(f, X, V, V);
  sub(f, X, rr, X);
  sub(f, V, V, X);
  mul(f, V, V, r);
  sub(f, Y, V, Y);
}

/* in_sequence joins c columns of four rows by a doubling and four additions each. */
static void in_sequence(frame f, vec xs, vec ns, int c, vec r) {
  vec w = take(&f, 13), top = take(&f, c); /* in an order that lets products share instructions */
  int nine = form == NINE_SUMS;
  vec X = elem(w, nine ? 4 : 2), x = elem(w, 3 - nine), n = elem(w, 4 - nine), Y = elem(w, 7);
  running s = {X, Y, elem(w, 8), elem(w, 5), elem(w, 6), slice(w, 0, 2), slice(w, 9, 11), elem(w, 12), elem(w, 11)};
  mov(f, X, elem(xs, c - 1));
  mov(f, Y, elem(ns, c - 1));
  start_sum(f, s, elem(xs, 2 * c - 1), elem(ns, 2 * c - 1));
  if (form == NINE_SUMS) {
    mov(f, top, ROW_OF(ns, 3));
    for (int i = 3; i > 0; i--) add(f, ROW_OF(ns, i), ROW_OF(ns, i), ROW_OF(ns, i - 1));
  }
  for (int i = 2; i < 4; i++) next_sum(f, s, elem(xs, i * c + c - 1), elem(ns, i * c + c - 1));
  end_sum(f, s, elem(top, c - 1));
  fastp_emit(f.p, REPEAT, c - 1, 0, 0, 0);
  doubling(f, s);
  for (int i = 0; i < 4; i++) {
    fetch(f, x, elem(xs, i * c), 1);
    fetch(f, n, elem(ns, i * c), 1);
    next_sum(f, s, x, n);
  }
  if (form == NINE_SUMS) fetch(f, n, elem(top, 0), 1);
  end_sum(f, s, n);
  fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  powers(f, s);
  mov(f, elem(r, 0), X);
  add(f, elem(r, 1), Y, Y);
  mov(f, elem(r, 2), s.FF);
  add(f, elem(r, 3), s.G, s.G);
}

/* in_levels is fastp_two_sums of layouts.c with one part exchanged. A column has two sums A and B and a factor g. The
 * last chord of the column before has brought R over F = g·z, for its own denominator z.
 * IN_LEVEL:     A and B over F as in the code, then a level of A + B and 2R (column-4-level-doubling-40).
 * THEN_TREE:    A and B of all columns first, over D; g is the denominator of A + B, which follows 2R to its scale
 *               (column-4-doubling-tree-41).
 * THREE_POINTS: five rows; A = T0 + T2 + T4 by one parabola over F (three-points-onto-6m1s4d), then as in the code. */
static void in_levels(frame f, vec xs, vec ns, int c, vec r, int both) {
  vec h = take(&f, 2 * c), m = take(&f, 2 * c), p = take(&f, c), g = take(&f, c), D = take(&f, c);
  vec first = take(&f, 5), slope = take(&f, 3), s = take(&f, 4), sums = take(&f, 2), squares = take(&f, 3);
  vec x = take(&f, 2), n = take(&f, 2), e = take(&f, 2), X = take(&f, 2), N = take(&f, 2), last = take(&f, 4);
  vec F = take(&f, 1), z = elem(r, 3), X0 = elem(X, 0), N0 = elem(N, 0), t = elem(e, 0), u = elem(e, 1);
  if (form == IN_LEVEL) {
    sub(f, h, slice(xs, 0, 2 * c), slice(xs, 2 * c, 4 * c));
    sub(f, m, slice(ns, 2 * c, 4 * c), slice(ns, 0, 2 * c));
    add(f, slice(xs, 0, 2 * c), slice(xs, 0, 2 * c), slice(xs, 2 * c, 4 * c));
    add(f, slice(ns, 0, 2 * c), slice(ns, 0, 2 * c), slice(ns, 2 * c, 4 * c));
    mul(f, p, ROW_OF(h, 0), ROW_OF(h, 1));
    mul(f, ROW_OF(m, 0), ROW_OF(m, 0), ROW_OF(h, 1));
    mul(f, ROW_OF(m, 1), ROW_OF(m, 1), ROW_OF(h, 0));
    add(f, g, p, p);
  } else if (form == THEN_TREE) {
    mov(f, D, level(f, slice(xs, 0, 2 * c), slice(ns, 0, 2 * c), slice(xs, 2 * c, 4 * c), slice(ns, 2 * c, 4 * c), none, none, c));
    sub(f, p, ROW_OF(xs, 0), ROW_OF(xs, 1));
    add(f, g, D, D);
    mul(f, g, g, p);
    sub(f, ROW_OF(m, 0), ROW_OF(ns, 1), ROW_OF(ns, 0));
    add(f, ROW_OF(xs, 2), ROW_OF(xs, 0), ROW_OF(xs, 1));
    add(f, ROW_OF(ns, 2), ROW_OF(ns, 0), ROW_OF(ns, 1));
  } else { /* all but the factor z: the pair's m·l and the formula's w in the rows of m, r12·k/F in D, and F/2 in p */
    vec a = ROW_OF(h, 0), b = ROW_OF(h, 1), pair = take(&f, c), k = take(&f, c);
    sub(f, pair, ROW_OF(xs, 1), ROW_OF(xs, 3));
    sub(f, ROW_OF(m, 0), ROW_OF(ns, 3), ROW_OF(ns, 1));
    add(f, ROW_OF(xs, 1), ROW_OF(xs, 1), ROW_OF(xs, 3));
    add(f, ROW_OF(ns, 1), ROW_OF(ns, 1), ROW_OF(ns, 3));
    sub(f, a, ROW_OF(xs, 2), ROW_OF(xs, 0)); /* d12 */
    sub(f, b, ROW_OF(xs, 4), ROW_OF(xs, 2)); /* d23 */
    sub(f, D, ROW_OF(ns, 2), ROW_OF(ns, 0)); /* r12 */
    sub(f, p, ROW_OF(ns, 4), ROW_OF(ns, 2));
    mul(f, p, p, a);
    mul(f, g, D, b);
    last_sub(f, p, p, g);              /* the denominator of the parabola */
    add(f, k, a, b);
    mul(f, k, k, b);
    add(f, g, pair, pair);
    mul(f, k, k, g);                   /* 2·d13·d23·h */
    mul(f, D, D, k);
    add(f, a, a, a);
    mul(f, ROW_OF(m, 1), a, k);
    mul(f, ROW_OF(m, 0), ROW_OF(m, 0), p);
    mul(f, p, p, pair);
    add(f, g, p, p);
    add(f, ROW_OF(xs, 0), ROW_OF(xs, 0), ROW_OF(xs, 2));
    sub(f, ROW_OF(xs, 2), ROW_OF(xs, 0), ROW_OF(xs, 4));
    add(f, ROW_OF(ns, 0), ROW_OF(ns, 0), ROW_OF(ns, 2));
    add(f, ROW_OF(ns, 0), ROW_OF(ns, 0), ROW_OF(ns, 4));
  }
  for (int part = 0; part < 3; part++) { /* the last column, a loop over those down to column 1, and column 0 */
    int top = part == 0, loop = part == 1, end = part == 2, j = top ? c - 1 : loop;
#define OF(v, i) elem(v, (i) * c + j)
    if (loop) fastp_emit(f.p, REPEAT, c - 2, 0, 0, 0);
    if (form == THEN_TREE && top) {
      for (int i = 0; i < 2; i++) mov(f, elem(x, i), OF(xs, i)), mov(f, elem(n, i), OF(ns, i));
      mov(f, F, elem(D, j));
    } else if (form == THEN_TREE) {
      fetch(f, elem(first, 0), OF(m, 0), loop);
      fetch(f, elem(first, 1), OF(p, 0), loop);
      fetch(f, elem(s, 0), OF(xs, 2), loop);
      fetch(f, elem(sums, 0), OF(ns, 2), loop);
      fetch(f, F, OF(g, 0), loop);
      mul(f, F, F, z);
      mul(f, z, z, N0);
      mul(f, slice(first, 0, 2), slice(first, 0, 2), z);
      mov(f, elem(s, 1), elem(first, 1));
      meet(f, elem(x, 0), elem(n, 0), slice(first, 0, 2), slice(s, 0, 2), elem(sums, 0)); /* A + B */
      sqr(f, t, F);
      mul(f, F, F, N0);
      add(f, u, X0, t);
      sub(f, t, X0, t);
      add(f, elem(slope, 0), u, u);
      add(f, u, u, elem(slope, 0));
      mul(f, elem(slope, 0), t, u); /* L = 3(X − F²)(X + F²) */
      mov(f, elem(slope, 1), N0);
      sqr(f, slice(squares, 0, 2), slice(slope, 0, 2));
      mul(f, t, X0, elem(squares, 1));
      add(f, u, t, t);
      sub(f, elem(x, 1), elem(squares, 0), u); /* X ← L² − 2X·N² */
      last_sub(f, t, t, elem(x, 1));
      add(f, t, t, t);
      mul(f, t, t, elem(slope, 0));
      sqr(f, u, elem(squares, 1));
      sub(f, elem(n, 1), t, u); /* N ← 2L·(X·N² − X) − N⁴ */
    } else if (form == IN_LEVEL) {
      for (int i = 0; i < 2; i++) {
        fetch(f, elem(first, i), OF(m, i), loop);
        fetch(f, elem(s, i), OF(xs, i), loop);
        fetch(f, elem(sums, i), OF(ns, i), loop);
      }
      fetch(f, elem(first, 2), OF(p, 0), loop);
      if (!top) mul(f, slice(first, 0, 3), slice(first, 0, 3), z);
      add(f, F, elem(first, 2), elem(first, 2));
      mov(f, elem(s, 2), elem(first, 2));
      frame past = f;
      vec W = elem(take(&past, 3), 2); /* where meet leaves F² */
      meet(f, x, n, slice(first, 0, 3), slice(s, 0, 3), sums);
      if (!top) { /* the tangent is the chord with h = N and m = −2L */
        add(f, u, W, X0);
        last_sub(f, t, W, X0);
        add(f, elem(slope, 0), u, u);
        add(f, u, u, elem(slope, 0));
        add(f, t, t, t);
        mul(f, elem(slope, 1), t, u);
        sub(f, t, elem(x, 0), elem(x, 1));
        sub(f, u, elem(n, 1), elem(n, 0));
        add(f, elem(s, 0), elem(x, 0), elem(x, 1));
        add(f, elem(s, 1), X0, X0);
        add(f, elem(sums, 0), elem(n, 0), elem(n, 1));
        add(f, elem(sums, 1), N0, N0);
        add(f, F, F, F);
        mul(f, elem(s, 2), t, N0);
        mul(f, elem(slope, 0), u, N0);
        mul(f, elem(slope, 1), elem(slope, 1), t);
        mul(f, F, F, elem(s, 2));
        meet(f, x, n, slope, slice(s, 0, 3), sums);
      }
    } else {
      vec w = elem(first, 1), v = elem(first, 4);
      for (int i = 0; i < 2; i++) fetch(f, elem(first, i), OF(m, i), loop), fetch(f, elem(sums, i), OF(ns, i), loop);
      for (int i = 0; i < 3; i++) fetch(f, elem(s, i), OF(xs, i), loop);
      fetch(f, elem(first, 3), OF(p, 0), loop);
      fetch(f, v, OF(D, 0), loop);
      if (!top) mul(f, slice(first, 0, 2), slice(first, 0, 2), z), mul(f, slice(first, 3, 5), slice(first, 3, 5), z);
      add(f, elem(first, 2), elem(first, 3), elem(first, 3));
      mov(f, F, elem(first, 2));
      mov(f, elem(s, 3), elem(first, 3));
      sqr(f, squares, slice(first, 0, 3)); /* m², w², W = F² */
      mul(f, s, s, elem(squares, 2));      /* W·(x0 + x2), W·(x1 + x3), W·(x0 + x2 − x4), C = W·Q */
      mul(f, v, v, F);
      mul(f, sums, sums, elem(s, 3));
      sub(f, elem(x, 1), elem(squares, 0), elem(s, 1)); /* B, as in meet */
      sub(f, t, elem(x, 1), elem(s, 1));
      add(f, t, t, elem(x, 1));
      mul(f, t, t, elem(first, 0));
      sub(f, elem(n, 1), t, elem(sums, 1));
      add(f, t, v, v);
      sub(f, t, t, elem(s, 2));
      sub(f, elem(x, 0), elem(squares, 1), t); /* X = w² − 2v + W·(x0 + x2 − x4) */
      sub(f, t, v, elem(s, 0));
      add(f, u, t, t);
      add(f, t, t, u);
      sub(f, t, t, elem(squares, 1));
      add(f, u, w, w);
      mul(f, t, t, u);
      add(f, t, t, elem(sums, 0));
      add(f, elem(n, 0), t, elem(sums, 0)); /* N = 2w·(3(v − W·(x0 + x2)) − w²) + 2C·(n0 + n2 + n4) */
      if (!top) { /* R + A, R + B */
        sub(f, e, X, x);
        add(f, slice(s, 0, 2), X, x);
        add(f, sums, N, n);
        sub(f, n, n, N);
        add(f, F, F, F);
        mul(f, elem(s, 2), elem(e, 0), elem(e, 1));
        mul(f, elem(slope, 0), elem(n, 0), elem(e, 1));
        mul(f, elem(slope, 1), elem(n, 1), elem(e, 0));
        mul(f, F, F, elem(s, 2));
        meet(f, x, n, slope, slice(s, 0, 3), sums);
      }
    }

    vec s3 = slice(last, 0, 2), Qm = slice(last, 1, 3), m3 = slice(last, 2, 4), y = slice(r, 1, end ? 1 + both : 2);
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

/* other_sum is fastp_sum for one kept comb under a secret scalar. */
static int other_sum(program *p, const shape *s, int ua, int ub, vec r, int both, const shape *key) {
  if (form == CODE || form >= PLANE || !s->secret || s->once) return fastp_sum(p, s, ua, ub, r, both, key);
  frame f = {p, POINTS};
  int c = s->columns, all = c * rows(s);
  vec points = take(&f, 2 * all), xs = slice(points, 0, all), ns = slice(points, all, 2 * all), z = slice(r, 2, 4);
  vec R = take(&f, 4);
  look_up(f, s, ua, ub, 1, xs, ns, r);
  if (s->join == TWO_SUMS) {
    if (sequence()) in_sequence(f, xs, ns, c, r);
    else in_levels(f, xs, ns, c, r, both);
    return 0;
  }
  side_by_side(f, xs, ns, c, rows(s), z); /* the join is FROM_TOP */
  mov(f, elem(R, 0), elem(xs, c - 1));
  mov(f, elem(R, 1), elem(ns, c - 1));
  mov(f, slice(R, 2, 4), one);
  fastp_join(f, R, slice(xs, 0, c - 1), slice(ns, 0, c - 1), 0, both);
  mul(f, z, z, slice(R, 2, 4));
  mov(f, slice(r, 0, 2), slice(R, 0, 2));
  return 0;
}
