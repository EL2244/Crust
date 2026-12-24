/* [a]G + [b]P for secret scalars 0 <= a, b < n, as one bytecode program in the terms of code/small/c/curve.c, which has
 * to be included first. The two multiples are made apart, by the combs or routines of key generation and ECDH, and one
 * addition joins them (chapters 4 and 6). */
enum join {
  COMPLETE,   /* xyzz-complete-13m2s */
  UNIFIED,    /* jac-add-unified: zero scalars are replaced by 1, and the denominator is never zero */
  INCOMPLETE, /* the chord alone, which fails for equal points and zero scalars */
  JOINS
};
static int broken; /* the control: the tangent is never selected */

/* The programs, a copy of the tables of G, and behind it the table of P, since a program reads from one place. */
typedef struct {
  uint64_t tables[10368 + ONCE_WORDS], point[JOINS][2048], sum[JOINS][2048];
  int at;
} __attribute__((aligned(64))) pair;

enum { ABOVE_P = WORK + 3 }; /* the slot of p + 1, of which REDUCE reads no more than the number */

/* nonzero sets m to 0 if v is zero and else to 1: (v + p) mod (p + 1) mod p is 0 or v − 1. */
static void nonzero(frame f, vec m, vec v) {
  fastp_get(f, T3, v);
  word_op(f.p, WADD, 0, T3, T3, P);
  word_op(f.p, REDUCE, 0, T3, T3, ABOVE_P);
  word_op(f.p, REDUCE, 0, T3, T3, P);
  fastp_set(f, m, T3);
  sub(f, m, v, m);
}

/* pick sets d = a if m is 1, and leaves it if m is 0. It uses up a. */
static void pick(frame f, vec d, vec a, vec m) {
  sub(f, a, a, d);
  mul(f, a, a, m);
  add(f, d, d, a);
}

/* The AArch64 assembly keeps addresses apart from places that hold secrets (gen/a64.go). A second routine in one run
 * would save its addresses where the first has left secrets, so the comb then multiplies G. */
static int chosen(const curve *c, enum code code) {
#ifdef __aarch64__
  if (code == BASE && routine(c, TIMES)) return 0;
#endif
  return routine(c, code);
}

/* summand sets r = (X, N, F², F³) to the multiple of G (BASE) or P (TIMES) by the scalar in slot k, or by twice it if
 * halved. If given is not empty, 1 takes the place of a zero scalar, and given becomes 0 for zero and else 1. Otherwise
 * zero gives F = 0: in a comb the last step reaches [−n]P, and a routine gets 1 and has its F masked. */
static void summand(frame f, enum code code, const shape *s, int k, int halved, vec r, vec given) {
  const curve *c = f.p->c;
  int by = chosen(c, code);
  vec m = given.n ? given : take(&f, 1), t = take(&f, 1);
  if (by || given.n) {
    fastp_set(f, t, k);
    nonzero(f, m, t);
    add(f, t, t, one);
    sub(f, t, t, m);
    fastp_get(f, k, t);
  }
  if (by && halved) {
    word_op(f.p, WADD, 0, k, k, k);
    word_op(f.p, REDUCE, 0, k, k, N);
  }
  if (!by && !halved) word_op(f.p, WMUL, c->words, k, HALF, N);
  if (!by) {
    fastp_sum(f.p, s, k, k, r, 1, 0);
    return;
  }
  projective(f, by_routine(f, code, k, slice(r, 0, 3)), r);
  if (!given.n) mul(f, slice(r, 2, 4), slice(r, 2, 4), m);
}

/* differences brings result and second over the product of their denominators, as u = (U1, 2·S1) and (U2, 2·S2). It
 * sets hr = (U2 − U1, 2·(S2 − S1)), and masks says which of the two are not zero. */
static void differences(frame f, vec u, vec hr, vec masks) {
  vec v = take(&f, 2);
  mul(f, u, slice(result, 0, 2), slice(second, 2, 4));
  mul(f, v, slice(second, 0, 2), slice(result, 2, 4));
  sub(f, hr, v, u);
  nonzero(f, elem(masks, 0), elem(hr, 0));
  nonzero(f, elem(masks, 1), elem(hr, 1));
}

/* gR = (g, R) comes as the hr of differences, and R/2g is the slope of the chord over the product of the denominators,
 * whose square is T. If same is 1, slopes puts the tangent in its place. */
static void slopes(frame f, vec gR, vec u, vec T, vec same) {
  vec t = take(&f, 2), d = elem(t, 1);
  sub(f, elem(t, 0), elem(u, 0), T);
  add(f, d, elem(u, 0), T);
  mul(f, d, d, elem(t, 0));
  add(f, elem(t, 0), d, d);
  add(f, d, d, elem(t, 0));
  add(f, d, d, d); /* 6·(U1 − T)·(U1 + T) */
  mov(f, elem(t, 0), elem(u, 1));
  pick(f, gR, t, broken ? zero : same);
}

/* complete sets result to result + second for all pairs of points; F = 0 stands for the point at infinity. With N = 2Y
 * in place of Y, the H and R of the catalogue are 2g and R here, both twice as large. J is 2K for K = g·H², and
 * the J in the line for X, which stands for (U2 − U1)·H², is K. */
static void complete(frame f) {
  vec u = take(&f, 2), gR = take(&f, 2), m = take(&f, 4), sum = take(&f, 4), T = slice(sum, 2, 4);
  vec squares = take(&f, 2), KV = take(&f, 2), t = take(&f, 2), HH = elem(squares, 0), K = elem(KV, 0), V = elem(KV, 1);
  mul(f, T, slice(result, 2, 4), slice(second, 2, 4));
  differences(f, u, gR, m);
  sub(f, elem(t, 0), one, elem(m, 0));
  sub(f, elem(t, 1), one, elem(m, 1));
  mul(f, elem(m, 1), elem(t, 0), elem(t, 1)); /* h = r = 0 */
  slopes(f, gR, u, elem(T, 0), elem(m, 1));
  nonzero(f, elem(m, 2), elem(result, 2));
  nonzero(f, elem(m, 3), elem(second, 2));
  sqr(f, squares, gR);
  add(f, HH, HH, HH);
  add(f, HH, HH, HH);
  mul(f, K, elem(gR, 0), HH);
  mul(f, V, elem(u, 0), HH);
  mul(f, elem(T, 0), elem(T, 0), HH);
  mul(f, elem(t, 0), K, elem(m, 0)); /* K for a chord, 0 for a tangent */
  add(f, elem(t, 0), elem(t, 0), V);
  add(f, elem(t, 0), elem(t, 0), V);
  sub(f, elem(sum, 0), elem(squares, 1), elem(t, 0)); /* X = R² − 2V − c·K */
  sub(f, V, V, elem(sum, 0));
  mul(f, V, V, elem(gR, 1));
  mul(f, elem(t, 0), elem(u, 1), K);
  mul(f, elem(T, 1), elem(T, 1), K);
  sub(f, V, V, elem(t, 0));
  add(f, elem(sum, 1), V, V); /* N = 2·(R·(V − X) − 2·S1·K) */
  add(f, elem(T, 1), elem(T, 1), elem(T, 1));
  pick(f, result, sum, elem(m, 3));
  pick(f, second, result, elem(m, 2));
  mov(f, result, second);
}

/* unified does the same in Jacobian coordinates, with Z = F², for finite points. Those with 0 in given stand in
 * for a zero scalar and are left out. Opposite points give a double. The program fails if the sum is the point at infinity. */
static void unified(frame f, vec given) {
  vec u = take(&f, 2), gR = take(&f, 2), m = take(&f, 2), Z = take(&f, 3), sum = take(&f, 4), squares = take(&f, 2);
  vec t = take(&f, 2), s = take(&f, 1), T = take(&f, 1), HH = elem(squares, 0), points[2] = {result, second};
  for (int i = 0; i < 2; i++) {
    mul(f, slice(points[i], 0, 2), slice(points[i], 0, 2), slice(points[i], 2, 4));
    mov(f, elem(Z, i), elem(points[i], 2));
    sqr(f, elem(points[i], 2), elem(Z, i));
    mul(f, elem(points[i], 3), elem(points[i], 2), elem(Z, i));
  }
  mul(f, elem(Z, 2), elem(Z, 0), elem(Z, 1));
  sqr(f, T, elem(Z, 2));
  differences(f, u, gR, m);
  add(f, s, elem(u, 0), elem(u, 0));
  add(f, s, s, elem(gR, 0)); /* U1 + U2 */
  sub(f, elem(m, 0), one, elem(m, 0));
  slopes(f, gR, u, T, elem(m, 0));
  add(f, elem(t, 0), elem(gR, 0), elem(gR, 0));
  mul(f, elem(sum, 2), elem(Z, 2), elem(t, 0));
  sqr(f, HH, elem(t, 0));
  sqr(f, elem(squares, 1), elem(gR, 1));
  mul(f, elem(t, 0), elem(t, 0), HH);
  mul(f, s, s, HH);
  mul(f, elem(t, 1), elem(u, 0), HH);
  sub(f, elem(sum, 0), elem(squares, 1), s);
  sub(f, elem(t, 1), elem(t, 1), elem(sum, 0));
  mul(f, elem(t, 1), elem(t, 1), elem(gR, 1));
  mul(f, elem(t, 0), elem(t, 0), elem(u, 1));
  add(f, elem(t, 1), elem(t, 1), elem(t, 1));
  sub(f, elem(sum, 1), elem(t, 1), elem(t, 0));
  for (int i = 0; i < 2; i++) mov(f, elem(points[i], 2), elem(Z, i)); /* (X, N, Z) */
  pick(f, slice(result, 0, 3), slice(sum, 0, 3), elem(given, 1));
  pick(f, slice(second, 0, 3), slice(result, 0, 3), elem(given, 0));
  mov(f, result, second);
  sqr(f, elem(result, 3), elem(second, 2));
  mov(f, elem(result, 2), elem(result, 3));
  mul(f, elem(result, 3), elem(result, 3), elem(second, 2));
  /* With g0 and g1 for given, g0 + g1 − 2·g0·g1·[opposite] is zero if both are, or if the points are opposite. */
  mul(f, elem(m, 0), elem(m, 0), elem(m, 1));
  mul(f, s, elem(given, 0), elem(given, 1));
  mul(f, s, s, elem(m, 0));
  add(f, s, s, s);
  add(f, T, elem(given, 0), elem(given, 1));
  sub(f, s, T, s);
  fastp_get(f, T3, s);
  word_op(f.p, CHECK, 0, 0, T3, P);
}

/* both leaves the sum in result, for the scalars in T2 (of G) and T1. P comes first: a routine finds it where the
 * digits for G go. */
static void both(program *p, const pair *to, enum join join, int halved) {
  const curve *c = p->c;
  frame f = {p, POINTS};
  vec given = join == UNIFIED ? start : none; /* free once the sum for P has read it */
  shape once = c->shapes[ONCE];
  once.at[0] += to->at, once.at[1] += to->at;
  word_op(p, WADD, 0, ABOVE_P, P, ONE);
  summand(f, TIMES, &once, T1, halved, result, given.n ? elem(second, 0) : none);
  if (given.n) mov(f, elem(given, 0), elem(second, 0));
  summand(f, BASE, &c->shapes[SECRET], T2, halved, second, given.n ? elem(given, 1) : none);
  if (join == COMPLETE) complete(f);
  if (join == UNIFIED) unified(f, given);
  if (join != INCOMPLETE) return;
  vec raised = take(&f, 2);
  mul(f, raised, slice(second, 0, 2), slice(result, 2, 4));
  mul(f, slice(result, 0, 2), slice(result, 0, 2), slice(second, 2, 4));
  mul(f, slice(result, 2, 4), slice(result, 2, 4), slice(second, 2, 4));
  level(f, elem(result, 0), elem(result, 1), elem(raised, 0), elem(raised, 1), elem(result, 2), elem(result, 3), 1);
}

/* written ends a program with the affine point in result. */
static void written(frame f, int public) {
  int size = f.p->c->size;
  add(f, slice(result, 2, 4), slice(result, 2, 4), slice(result, 2, 4));
  fastp_affine(f, elem(result, 0), elem(result, 1), slice(result, 2, 4), public);
  fastp_get(f, T0, elem(result, 0));
  fastp_get(f, T1, elem(result, 1));
  mov(f, ((vec){1, 8}), zero);
  fastp_emit(f.p, STORE, size, 0, SLOT * T0, 0);
  fastp_emit(f.p, STORE, size, size, SLOT * T1, 0);
}

static void new_pair(const curve *c, pair *to) {
  const shape *s = &c->shapes[SECRET];
  to->at = (s->at[s->count + 1] + 7) & ~7;
  memcpy(to->tables, c->store + c->base[SECRET], 8 * (size_t)s->at[s->count + 1]);
  for (enum join j = COMPLETE; j < JOINS; j++) {
    program p = {c, to->point[j], 0, 0, 0};
    frame f = begin(&p);
    if (routine(c, TIMES)) scale_point(f);
    word_op(&p, WADD, 0, T0, N, ONE);
    for (int i = 0; i < 2; i++) { /* 0 < k + 1 < n + 1 */
      fastp_emit(&p, LOAD, c->size, SLOT * (T2 - i), i, 0);
      word_op(&p, WADD, 0, T3, T2 - i, ONE);
      word_op(&p, CHECK, 0, 0, T3, T0);
    }
    both(&p, to, j, 0);
    int end = (p.top + 6) & ~3; /* as in multiple */
    for (int i = 8; i < end; i += 248) mov(f, ((vec){i, end - i < 248 ? end - i : 248}), zero);
    written(f, 0);
    /* No set of routines has a deeper stack for BASE than for TIMES. */
    fastp_emit(&p, END, routine(c, TIMES) ? pages(TIMES) : routine(c, BASE) ? pages(BASE) : 1, 0, 0, 0);

    program q = {c, to->sum[j], 0, 0, 0}; /* behind SCALARS, for COMPARE */
    both(&q, to, j, 1);
    fastp_emit(&q, END, 0, 0, 0, 0);
  }
}

/* entered checks P, and makes its table unless a routine does. */
static int entered(const curve *c, memory *m, pair *with, const uint8_t *point, const uint8_t *seed) {
  return comb_of_bytes(c, m, routine(c, TIMES) ? 0 : &c->shapes[ONCE], with->tables + with->at, point, seed) ||
         run_if(routine(c, TIMES), c, POINT_CHECK, m);
}

/* double_base writes [a]G + [b]point, and fails if that is the point at infinity. seed is as for fastp_ecdh, and can be
 * recovered from the table that stays in with. The curve comes from fastp_init. */
static int double_base(const curve *c, pair *with, enum join join, fastp_work *w, uint8_t *out, const uint8_t *a,
    const uint8_t *b, const uint8_t *point, const uint8_t *seed) {
  drain();
  memory *m = memory_of(c, w);
  if (seed && !entered(c, m, with, point, seed)) return execute(c, with->point[join], m, with->tables, a, b, out);
  clear(c, m);
  memset(out, 0, 2 * (size_t)c->size);
  return 1;
}

/* verify_by is fastp_verify with that sum, which leaves no case to a second path. */
static int verify_by(const curve *c, pair *with, enum join join, fastp_work *w, const uint8_t *point,
    const uint8_t *digest, size_t length, const uint8_t *signature) {
  memory *m = memory_of(c, w);
  return entered(c, m, with, point, 0) || scalars(c, m, digest, length, signature) ||
         execute(c, with->sum[join], m, with->tables, 0, 0, 0) || compare(c, m);
}
