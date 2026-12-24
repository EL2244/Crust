/* Other programs for the bases of [k]P, in the terms of code/small/c/comb.h.
 * The doublings that make the bases of the run-time comb are loops of bytecode on the sixteen elements w[i] of
 * plane. For backends with lanes each round of multiplications is one instruction, and the elements are placed so that
 * few moves gather its factors. */
#define w(i) elem(plane, i)
#define ws(i, n) slice(plane, i, (i) + (n))

/* (t, H, σ, η) in w[0] to w[3] with lanes; else as comb.c writes the loop. */
static void plane_double(frame f) {
  if (!lanes(f)) {
    fastp_plane_double(f, ws(4, 8));
    if (broken) add(f, w(7), w(7), one);
    return;
  }
  mov(f, w(15), w(3));
  sub(f, w(3), w(1), w(2)); /* u = H − σ */
  mov(f, w(4), w(0));
  sub(f, w(5), w(3), w(0)); /* e = u − t */
  mov(f, ws(6, 3), ws(3, 3));
  mul(f, ws(11, 4), ws(2, 4), ws(5, 4)); /* (σ, u, t, e)·(e, u, t, e) = (G, u², t², e²) */
  last_sub(f, w(12), w(11), w(12));      /* v = G − u² */
  mov(f, ws(9, 2), w(12));
  mul(f, ws(0, 4), ws(12, 4), ws(9, 4)); /* (v, t², e², η)·(v, v, G, v) */
}

/* The doubling for a = −3 in 4M + 4S, with N = 2Y and δ = Z² made a round ahead, which leaves three rounds:
 * α = 3(X − δ)(X + δ), γ = N², Z ← N·Z; β = 2X·γ, α², Z², γ²; X ← α² − β, N ← α·(β − 2X) − γ².
 * w[0] = 2X, w[4] = X − δ, w[5] = Z, w[6] = N, w[7] = 3(X + δ), w[11] = X; with lanes w[8] = w[9] = N and w[15] = 3. */
static void jacobian_double(frame f) {
  if (lanes(f)) {
    mul(f, ws(1, 3), ws(4, 3), ws(7, 3)); /* (α, Z, γ) */
    mov(f, ws(4, 3), ws(1, 3));
    mul(f, ws(10, 4), ws(0, 4), ws(3, 4)); /* (β, α², δ, γ²) */
  } else {
    sqr(f, w(3), w(6));
    mul(f, w(1), w(4), w(7));
    mul(f, w(5), w(5), w(6));
    mul(f, w(10), w(0), w(3));
    sqr(f, w(11), w(1));
    sqr(f, w(12), w(5));
    sqr(f, w(13), w(3));
  }
  sub(f, w(11), w(11), w(10));
  add(f, w(0), w(11), w(11));
  sub(f, w(14), w(10), w(0));
  add(f, w(2), w(11), w(12));
  sub(f, w(4), w(11), w(12));
  if (lanes(f)) {
    mul(f, ws(6, 2), ws(1, 2), ws(14, 2)); /* (α, X + δ)·(β − 2X, 3) */
  } else {
    mul(f, w(6), w(1), w(14));
    add(f, w(7), w(2), w(2));
    add(f, w(7), w(7), w(2));
  }
  last_sub(f, w(6), w(6), w(13));
  if (lanes(f)) mov(f, ws(8, 2), w(6));
}

/* dbl-tangent-4m4s and dbl-tangent-tripled-4m3s of the formula catalogue, in three rounds. Each gives minus the double.
 * w[0] = 3X, w[4] = Z, w[6] = N, and L = w[11] + w[5]·N. */
static void tangent_double(frame f) {
  if (lanes(f)) {
    mul(f, ws(1, 3), ws(4, 3), w(6)); /* (Z, L − E, g) */
    add(f, w(2), w(2), w(11));
    mov(f, ws(4, 3), ws(1, 3));
    mul(f, ws(7, 4), ws(0, 4), ws(3, 4)); /* (3X·g, unused, A = L², g²) */
    last_sub(f, w(1), w(9), w(7));        /* D = A − 3X·g */
    mul(f, ws(11, 2), ws(1, 2), w(1));    /* (E = D², L·D) */
  } else {
    sqr(f, w(3), w(6));
    mul(f, ws(4, 2), ws(4, 2), w(6));
    mul(f, w(7), w(0), w(3));
    add(f, w(5), w(5), w(11));
    sqr(f, w(9), w(5));
    if (form == TANGENT) sqr(f, w(10), w(3));
    last_sub(f, w(1), w(9), w(7));
    sqr(f, w(11), w(1));
    if (form == TANGENT) mul(f, w(12), w(5), w(1));
  }
  add(f, w(0), w(9), w(1));
  add(f, w(0), w(0), w(1)); /* 3X ← A + 2D */
  if (form == TANGENT) {
    add(f, w(6), w(10), w(12));
    add(f, w(6), w(6), w(12)); /* N ← g² + 2L·D */
    return;
  }
  sub(f, w(2), w(5), w(1));
  add(f, w(7), w(3), w(2));
  sub(f, w(8), w(3), w(2));
  mul(f, w(7), w(7), w(8));
  add(f, w(6), w(9), w(11));
  add(f, w(6), w(6), w(7)); /* N ← (g + L − D)(g − L + D) + A + E */
}

static void doublings(frame f, int n) {
  if (form < PLANE) {
    twice(f, n);
    return;
  }
  fastp_emit(f.p, REPEAT, n, 0, 0, 0);
  (form == PLANE ? plane_double : form == JACOBIAN ? jacobian_double : tangent_double)(f);
  fastp_emit(f.p, NEXT, 0, 0, 0, 0);
}

/* other_enter sets off as fastp_plane_enter does, and the state of the form. */
static void other_enter(frame f, vec p, vec xn, vec off) {
  if (form <= PLANE) {
    fastp_plane_enter(f, p, xn, off);
    return;
  }
  vec x = elem(xn, 0), n = elem(xn, 1), u = take(&f, 2), t = elem(u, 0);
  sqr(f, u, slice(xn, 0, 2));
  add(f, w(15), one, one);
  add(f, w(15), w(15), one);
  if (form == JACOBIAN) {
    add(f, w(0), x, x);
    sub(f, w(4), x, one);
    mov(f, w(5), one);
    mov(f, w(6), n);
    add(f, w(7), w(0), x);
    add(f, w(7), w(7), w(15));
    mov(f, ws(8, 2), n);
    mov(f, w(11), x);
  } else {
    add(f, w(0), x, x);
    add(f, w(0), w(0), x);
    mov(f, w(4), one);
    mov(f, w(5), zero);
    mov(f, w(6), n);
    sub(f, w(1), t, one);
    add(f, w(11), w(1), w(1));
    add(f, w(11), w(11), w(1)); /* L = 3x² − 3 */
  }
  sub(f, t, t, w(15));
  mul(f, t, t, x);
  add(f, t, t, t);
  sub(f, off, elem(u, 1), t);
  sub(f, off, off, t);
}

/* other_common brings the points (x[i], n[i]) over z[i] over one F, and sets q = (F², F³). In tangent coordinates x
 * holds 3X, and F is three times the product of the z[i]. */
static void other_common(frame f, vec x, vec n, vec z, vec q) {
  vec l = take(&f, x.n), F = elem(q, 1);
  cofactors(f, l, F, z);
  if (form != JACOBIAN) {
    mul(f, x, x, l);
    add(f, z, l, l);
    add(f, l, l, z);
    mul(f, x, x, l);
    add(f, elem(q, 0), F, F);
    add(f, F, F, elem(q, 0));
  }
  sqr(f, z, l);
  if (form == JACOBIAN) mul(f, x, x, z);
  mul(f, z, z, l);
  mul(f, n, n, z);
  sqr(f, elem(q, 0), F);
  mul(f, F, F, elem(q, 0));
}

/* other_comb is fastp_new_comb with the doublings of the form for a point seen once. */
static int other_comb(program *p, const shape *s, uint64_t *tables, int blind) {
  static const int state[FORMS][4] = {[PLANE] = {0, 2, 3, 1}, {11, 6, 5}, {0, 6, 4}, {0, 6, 4}}, plain[4] = {6, 4, 5, 7};
  frame f = {p, plane.at + plane.n};
  if (!s->once && form > PLANE) fastp_plane_enter(f, ws(4, 4), result, elem(result, 2));
  if (!s->once || form < PLANE) return fastp_new_comb(p, s, tables, blind);
  vec over = take(&f, 2), kept[4] = {take(&f, 8), take(&f, 8), take(&f, 8), take(&f, 8)};
  vec x = kept[0], n = kept[1], z = kept[2], h = kept[3];
  const int *from = form == PLANE && !lanes(f) ? plain : state[form];
  for (int i = 0; i < 4 && form == PLANE && lanes(f); i++) mov(f, w(from[i]), w(plain[i]));
  for (int v = 0, done = 0; v < 7; v++) { /* P, 2P, then the teeth above */
    int to = v < 2 ? v : s->columns * (v - 1), place = v == 1 ? 6 : once_place[v - (v > 1)];
    if (to > done) doublings(f, to - done);
    done = to;
    for (int i = 0; i < (form == PLANE ? 4 : 3); i++) mov(f, elem(kept[i], place), w(from[i]));
    if (form >= TANGENT && done % 2) sub(f, elem(n, place), zero, elem(n, place));
  }
  if (form == PLANE) fastp_plane_leave(f, slice(x, 0, 7), slice(n, 0, 7), slice(z, 0, 7), slice(h, 0, 7));
  mov(f, elem(x, 7), zero);
  mov(f, elem(n, 7), zero);
  fastp_set(f, elem(z, 7), T2);
  (form == PLANE ? fastp_common : other_common)(f, x, n, z, over);
  mov(f, elem(x, 7), elem(over, 0));
  mov(f, elem(n, 7), elem(over, 1));
  return once_table(f, x, n);
}
#undef w
#undef ws
