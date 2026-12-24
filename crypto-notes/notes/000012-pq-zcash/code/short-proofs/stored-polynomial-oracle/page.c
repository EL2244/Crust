// Pages at profile P1 and full size. "page" runs the tests and counts the verifier's work; "page time" measures the work outside the circuit.
#include <malloc.h>
#include "page.h"

static u64 seed = 1;   // the tests draw their vectors from this fixed seed
static u64 rnd(void) { u64 z = seed += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static E re(void) { E r = {{rnd(), rnd(), rnd(), rnd()}}; return r; }
static E *vec(size_t n) { E *v = malloc(32 * n); for (size_t i = 0; i < n; i++) v[i] = re(); return v; }
static E *copy(const E *v, size_t n) { return memcpy(malloc(32 * n), v, 32 * n); }
static void times_root(E *p, int deg, E z) { for (int i = deg + 1; i >= 0; i--) p[i] = eadd(i ? p[i - 1] : E0, i <= deg ? emul0(p[i], z) : E0); }   // p *= Z - z
static int failures;
static void expect(const char *what, int got, int want) { printf("%-74s %s\n", what, got ? "accepted" : "refused"); if (got != want) failures++, printf("  UNEXPECTED\n"); }
static void check(const char *what, int ok) { printf("%-74s %s\n", what, ok ? "ok" : "FAILED"); failures += !ok; }

#define K 8192
static const Shape MAIN = {10, 3, 14, 7, 0, 34, 24}, CANONICAL = {10, 3, 14, 7, 0, 34, 46}, EX = {11, 2, 15, 7, 0, 34, 0},
  JOHNSON = {11, 2, 15, 8, 2, 68, 1}, PUBLIC = {10, 3, 14, 7, 0, 0, 1};
static Proof pf, pf2; static D X, out[SLOTS];
static int run(int type, Shape p, Input in) { Index ix = {1, 0, {{type, p}}}; prove(&ix, X, &in, &pf); return verify(&ix, &pf, out); }
static void count(const char *name, int type, Shape p, Input in) {
  Index ix = {1, 0, {{type, p}}}; prove(&ix, X, &in, &pf); memset(calls, 0, sizeof calls); products = 0;
  int ok = verify(&ix, &pf, out); long sum = 0; for (int i = 0; i < BASE; i++) sum += calls[i];
  printf("%-16s calls %4ld = rows %ld + paths %ld + cap %ld + handle %ld + pins %ld + positions %ld + absorb %ld; products %ld", name, sum,
         calls[ROWS], calls[PATHS], calls[CAPS], calls[HANDLE], calls[PINS], calls[POSITIONS], calls[ABSORB], products);
  if (opens(type)) printf("; bytes %ld", opening_bytes(type, &p));
  printf("\n"); failures += !ok;
}

static void arithmetic(void) {
  u32 o[16], z[16] = {0}; b3c(B3IV, z, 0, 0, B3S | B3E | B3R, o);
  check("BLAKE3 of the empty input begins af1349b9 f5f9a1a6", __builtin_bswap32(o[0]) == 0xaf1349b9 && __builtin_bswap32(o[1]) == 0xf5f9a1a6);
  E y = {{0, 1}}, a = y; for (int i = 0; i < 128; i++) a = esqr(a);
  E d = eadd(a, y), b = d, inv = E1; for (int i = 1; i < 256; i++) b = esqr(b), inv = emul0(inv, b);
  for (int i = 0; i < 128; i++) a = esqr(a);
  check("the quartic is irreducible: y^(2^256) = y, and y^(2^128) - y is a unit", eeq(a, y) && eeq(emul0(inv, d), E1));
  E *u = vec(8), *v = vec(8), w[8]; int ok = 1; vstore(w, vmul(vload(u), vload(v)));
  for (int i = 0; i < 8; i++) ok &= eeq(w[i], emul0(u[i], v[i]));
  check("vector products equal scalar products", ok);
}
static void encoding(const char *what, const Tree *t, const E *w) {   // a row from the definition, with each s_b computed by squaring
  int ok = 1;
  for (int n = 0; n < 3; n++) {
    u32 i = rnd() % (1u << t->p.h); u64 s[20]; s[0] = omega(i); for (int b = 1; b < t->p.lk; b++) s[b] = kmul(s[b - 1], s[b - 1]) ^ s[b - 1];
    for (int j = 0; j < 1 << t->p.lm; j++) {
      E a = E0;
      for (u32 r = 0; r < 1u << t->p.lk; r++) { u64 B = 1; for (int b = 0; b < t->p.lk; b++) if (r >> b & 1) B = kmul(B, s[b]); a = eadd(a, emul0(w[(r << t->p.lm) + j], ek(B))); }
      ok &= eeq(a, t->rows[((size_t)i << t->p.lm) + j]);
    }
  }
  check(what, ok);
}

// Forgeries. Each is built for a verifier without one check or one absorbed message, and returns 1 if it wins the game of Section E.
static E *w, *w2; static Tree t, t2, te, scratch; static Handle h; static D hd;   // h is an honest page of w in the tree t, and hd its handle
static const Index ST = {1, 0, {{STORE, MAIN}}}, LD = {1, 0, {{LOAD, MAIN}}}, XL = {1, 0, {{EXACT, EX}}};
static E einv(E a) { E r = E1; for (int i = 1; i < 256; i++) a = esqr(a), r = emul0(r, a); return r; }
static E at(const E *v, E z) { E a = E0; for (int i = K; i--;) a = eadd(emul0(a, z), v[i]); return a; }
// v plus a nonzero vector, in column 0, that vanishes at the s points z and on the rows I
static E *shifted(const E *v, const Shape *p, const E *z, int s, const u32 *I, int rows) {
  static E M[64][64]; int n = s + rows; E *o = copy(v, K);
  for (int r = 0; r <= n; r++) {
    for (int j = 0; j < s; j++) { E x = z[j]; for (int b = 0; b < p->lm; b++) x = esqr(x); M[j][r] = r ? emul0(M[j][r - 1], x) : E1; }
    for (int j = 0; j < rows; j++) { u64 B = 1; for (int b = 0; b < 6; b++) if (r >> b & 1) B = kmul(B, omega(I[j] >> b)); M[s + j][r] = ek(B); }
  }
  int col = 0;   // eliminate until a column has no pivot
  for (;; col++) {
    int q = col; while (q < n && eeq(M[q][col], E0)) q++;
    if (q == n) break;
    E inv = einv(M[q][col]); for (int c = 0; c <= n; c++) { E x = M[q][c]; M[q][c] = M[col][c]; M[col][c] = emul0(x, inv); }
    for (int i = 0; i < n; i++) if (i != col) { E f = M[i][col]; for (int c = col; c <= n; c++) M[i][c] = eadd(M[i][c], emul0(f, M[col][c])); }
  }
  for (int r = 0; r <= col; r++) o[r << p->lm] = eadd(o[r << p->lm], r < col ? M[r][col] : E1);
  return o;
}
static D early(const Index *ix, D digest, D com) { pf2.x = X; pf2.sp[0].digest = digest; pf2.com = com; return omega_state(ix, &pf2); }   // omega, before the missing part is chosen
static int loads(const E *v, const Tree *tr, Handle *c, D name) { return run(LOAD, MAIN, (Input){v, tr, .hd = c}) && deq(pf.sp[0].digest, name); }
static E *fits_pins(const E *v, D om) { Handle c = {.om = om}; E z[MAXS]; pin_points(STORE, &MAIN, &c, z); return shifted(v, &MAIN, z, MAIN.s, 0, 0); }
static int other_contents(void) { run(STORE, MAIN, (Input){w2, 0, t2.root}); Handle c = pf.sp[0].hd; return run(LOAD, MAIN, (Input){w2, &t2, .hd = &c, .digest = &hd}); }
static int other_cap(void) { E *v = fits_pins(w, h.om); tree_build(&scratch, v); return loads(v, &scratch, &h, hd); }
static int other_cap_exact(void) { Tree x = tree_alloc(EX); tree_build(&x, w2); return run(EXACT, EX, (Input){w2, &x, .digest = &te.root}); }
static int other_rows(void) { other_cap(); for (u32 j = 0; j < 1u << MAIN.c; j++) pf.sp[0].cap[j] = label(&t, MAIN.c, j); return verify(&LD, &pf, out); }
static int case1(void) { E *v = fits_pins(w, early(&ST, t.root, X)); if (!run(STORE, MAIN, (Input){v, 0, t.root})) return 0; Handle c = pf.sp[0].hd; return loads(w, &t, &c, out[0]); }
static int case2(void) {
  Input in = {w}; D com = commit(&ST, &in); E *v = fits_pins(w, early(&ST, X, com)); tree_build(&scratch, v); in.rt = scratch.root;
  prove_from(&ST, X, com, &in, &pf); if (!verify(&ST, &pf, out)) return 0;
  Handle c = pf.sp[0].hd; return loads(v, &scratch, &c, out[0]);
}
static int case3(void) { E z[MAXS]; u32 I[MAXT]; pin_points(LOAD, &MAIN, &h, z); positions(&MAIN, 0, early(&LD, hd, X), I); return loads(shifted(w, &MAIN, z, MAIN.s, I, MAIN.t), &t, &h, hd); }
static int case4(void) {
  Input in = {w}; D com = commit(&XL, &in); u32 I[MAXT]; positions(&EX, 0, early(&XL, X, com), I);
  Tree x = tree_alloc(EX); tree_build(&x, shifted(w, &EX, 0, 0, I, EX.t)); in.tree = &x; prove_from(&XL, X, com, &in, &pf); return verify(&XL, &pf, out);
}
static E pins_gap(const E *a, const E *y, D om, E eta) {   // the batched error of the values y as pin values of a
  Handle c = {.om = om}; E z[MAXS], g = E0; pin_points(STORE, &MAIN, &c, z);
  for (int j = MAIN.s; j--;) g = emul0(eadd(g, eadd(y[j], at(a, z[j]))), eta);
  return g;
}
static int case10_handles(void) {
  Index two = {2, 0, {{STORE, MAIN}, {STORE, MAIN}}}; Input in[2] = {{w, 0, t2.root}, {w, 0, t.root}}; prove(&two, X, in, &pf); verify(&two, &pf, out);
  Handle *c = &pf.sp[0].hd; E z[MAXS]; D st = first_message(&two, &pf, c->om, out); E eta = coin(st, 0), gam = coin(st, 2);
  pin_points(STORE, &MAIN, c, z); for (int j = 0; j < MAIN.s; j++) c->y[j] = at(w2, z[j]);
  pf.sp[1].hd.y[0] = eadd(pf.sp[1].hd.y[0], emul0(pins_gap(w, c->y, c->om, eta), einv(emul0(eta, gam))));
  if (!verify(&two, &pf, out)) return 0;
  Handle k = *c; return loads(w2, &t2, &k, out[0]);
}
static int product(int solve) {   // three stores with w w2 = w as the identity
  Index ix = {3, 1, {{STORE, MAIN}, {STORE, MAIN}, {STORE, MAIN}}}; Input in[3] = {{w, 0, t.root}, {w2, 0, t2.root}, {w, 0, t.root}}; D em[SLOTS]; prove(&ix, X, in, &pf);
  for (int i = 0; i < 3; i++) em[i] = handle(STORE, &MAIN, &pf.sp[i].hd);
  E g = coin(first_message(&ix, &pf, pf.sp[0].hd.om, em), 2), *e = pf.e;
  if (solve) e[1] = emul0(eadd(e[1], emul0(g, e[2])), einv(eadd(E1, emul0(g, e[0])))), e[2] = emul0(e[0], e[1]);
  return verify(&ix, &pf, out);
}
static int false_product(void) { return product(0); }
static int case10_values(void) { return product(1); }
static int known_coin(void) {   // load w2 under the pins of w, and hide the error in the first sumcheck message
  run(STORE, MAIN, (Input){w, 0, t2.root}); Handle c = pf.sp[0].hd; prove(&LD, X, &(Input){w2, &t2, .hd = &c}, &pf);
  D st = first_message(&LD, &pf, omega_state(&LD, &pf), out); E r = coin(absorb(st, ABS, 100, unless(ABS_ROUND, pf.round[0]), 64), 0);
  pf.round[0][0] = eadd(pf.round[0][0], emul0(r, pins_gap(w2, c.y, c.om, coin(st, 0)))); return verify(&LD, &pf, out);
}
static void forgeries(void) {
  struct { const char *name; int off, (*f)(void); } L[] = {
    {"handle check: another page's contents under the handle", HANDLE_CHECK, other_contents}, {"cap check: the tree of a vector that fits the pins", CAP_CHECK, other_cap},
    {"cap check: exact load of another vector from its own tree", CAP_CHECK, other_cap_exact}, {"path check: the honest cap, rows of a vector that fits the pins", PATH_CHECK, other_rows},
    {"identity check: a false product", IDENTITY, false_product}, {"commitment absorbed: case 1", ABS_COM, case1}, {"root absorbed: case 2", ABS_DIGEST, case2},
    {"commitment absorbed: case 3", ABS_COM, case3}, {"root absorbed: case 4", ABS_DIGEST, case4}, {"emitted handles absorbed: case 10", ABS_EMITTED, case10_handles},
    {"values e_i absorbed: case 10", ABS_E, case10_values}, {"sumcheck messages absorbed: a false pin value", ABS_ROUND, known_coin}};
  printf("\nForgeries, without one step of the verifier and with it (cases are those of Proposition 1)\n");
  for (int i = 0; i < 12; i++) {
    off = L[i].off; int a = L[i].f(); off = NONE; int b = L[i].f();
    printf("%-74s %s, %s\n", L[i].name, a ? "accepted" : "refused", b ? "accepted" : "refused"); if (!a || b) failures++, printf("  UNEXPECTED\n");
  }
}

static int tests(void) {
  arithmetic();
  w = vec(K); w2 = vec(K); t = tree_alloc(MAIN); t2 = tree_alloc(MAIN); te = tree_alloc(EX); scratch = tree_alloc(MAIN); Tree tj = tree_alloc(JOHNSON);
  tree_build(&t, w); tree_build(&t2, w2); tree_build(&te, w); tree_build(&tj, w); 
  encoding("the transform gives the rows of Section A, k = 1024, m = 8", &t, w); encoding("the transform gives the rows of Section A, k = 2048, m = 4", &te, w);
  static Handle h2, hj;
  printf("\nThe verifier's work\n");
  count("store", STORE, MAIN, (Input){w, 0, t.root}); h = pf.sp[0].hd; hd = out[0];
  count("load", LOAD, MAIN, (Input){w, &t, .hd = &h}); check("the load consumes the handle that the store emitted", deq(hd, pf.sp[0].digest));
  count("store, Johnson", STORE, JOHNSON, (Input){w, 0, tj.root}); hj = pf.sp[0].hd;
  count("load, Johnson", LOAD, JOHNSON, (Input){w, &tj, .hd = &hj});
  count("exact load", EXACT, EX, (Input){w, &te});
  count("canonical", CANON, CANONICAL, (Input){w, &t}); D can = pf.sp[0].digest; h2 = pf.sp[0].hd;
  count("public store", PUBSTORE, PUBLIC, (Input){w, 0, pub(w, K)});
  printf("tree: %ld bytes\n", 32L * ((1 << 17) + (2 << 14) - (1 << 7)));

  printf("\nFalse vectors\n");
  E *v = copy(w, K); v[5].w[0] ^= 1;
  expect("load of a vector that differs in one bit", run(LOAD, MAIN, (Input){v, &t, .hd = &h}), 0);
  expect("exact load of it", run(EXACT, EX, (Input){v, &te}), 0);
  expect("canonical slot for it, under the honest handle", run(CANON, CANONICAL, (Input){v, &t, .hd = &h2}), 0);
  E z[MAXS], *q = calloc(K, 32); pin_points(STORE, &MAIN, &h, z); q[0] = E1; for (int j = 0; j < MAIN.s; j++) times_root(q, j, z[j]);
  for (int i = 0; i < K; i++) v[i] = eadd(w[i], q[i]);
  E8 *vl = lanes(v, K); E y[MAXS]; values(vl, K, z, MAIN.s, y); check("w + prod (Z - z_j) fits the pins", !memcmp(y, h.y, 32 * MAIN.s));
  expect("load of it, which only the copy test can stop", run(LOAD, MAIN, (Input){v, &t, .hd = &h}), 0);
  expect("store of w under the root of another vector", run(STORE, MAIN, (Input){w, 0, t2.root}), 1); h2 = pf.sp[0].hd; D hd2 = out[0];
  expect("load of that other vector, which only the pins can stop", run(LOAD, MAIN, (Input){w2, &t2, .hd = &h2}), 0);
  expect("load of w from that page", run(LOAD, MAIN, (Input){w, &t2, .hd = &h2}), 0);
  expect("export of w from that page", export(STORE, &MAIN, hd2, &h2, w, &scratch), 0);
  expect("export of the other vector from it", export(STORE, &MAIN, hd2, &h2, w2, &scratch), 0);
  expect("export of w from it, with the contents of the honest page", export(STORE, &MAIN, hd2, &h, w, &scratch), 0);
  expect("export of w from the honest page", export(STORE, &MAIN, hd, &h, w, &scratch), 1);
  run(CANON, CANONICAL, (Input){w, &t}); check("a second canonical proof of w has the same handle", deq(can, pf.sp[0].digest));
  expect("public store of w", run(PUBSTORE, PUBLIC, (Input){w, 0, pub(w, K)}) && export(PUBSTORE, &PUBLIC, out[0], &pf.sp[0].hd, w, 0), 1);
  expect("public store of another vector under Pub(w), then export of w", run(PUBSTORE, PUBLIC, (Input){w2, 0, pub(w, K)}) && export(PUBSTORE, &PUBLIC, out[0], &pf.sp[0].hd, w, 0), 0);
  expect("public store of w under the hash of another vector, then export of w", run(PUBSTORE, PUBLIC, (Input){w, 0, pub(w2, K)}) && export(PUBSTORE, &PUBLIC, out[0], &pf.sp[0].hd, w, 0), 0);
  Shape fewer = MAIN; fewer.t = 2; check("the handle depends on the shape", !deq(handle(STORE, &fewer, &h), hd));

  printf("\nA tree that mixes two encodings, half the rows from each\n");
  for (size_t i = 0; i < 1 << 14; i++) memcpy(scratch.rows + 8 * i, (i & 1 ? t.rows : t2.rows) + 8 * i, 256);
  tree_hash(&scratch); expect("store of w", run(STORE, MAIN, (Input){w, 0, scratch.root}), 1); h2 = pf.sp[0].hd;
  expect("load of w", run(LOAD, MAIN, (Input){w, &scratch, .hd = &h2}), 0);
  expect("load of the other vector", run(LOAD, MAIN, (Input){w2, &scratch, .hd = &h2}), 0);

  printf("\nOne bit changed in an honest load\n");
  Index ld = {1, 0, {{LOAD, MAIN}}}; prove(&ld, X, &(Input){w, &t, .hd = &h}, &pf); SlotProof *s = pf2.sp;
  struct { const char *name; void *at; } F_[] = {{"statement", &pf2.x}, {"commitment", &pf2.com}, {"handle", &s->digest}, {"root", &s->hd.rt}, {"storer's state", &s->hd.om},
    {"first pin value", s->hd.y}, {"last pin value", s->hd.y + 23}, {"cap label", s->cap + 77}, {"opened row", s->row[33] + 7}, {"sibling", s->sib[9] + 6}, {"sumcheck message", pf2.round[12]}};
  for (int i = 0; i < 11; i++) { pf2 = pf; *(u8 *)F_[i].at ^= 1; expect(F_[i].name, verify(&ld, &pf2, out), 0); }
  forgeries();

  printf("\nA union: two loads, one store and the identity Y1 Y2 = Y3, for sets of 300 and 200 elements\n");
  E *a = calloc(K, 32), *b = calloc(K, 32), *c = calloc(K, 32); a[0] = b[0] = c[0] = E1; static Handle ha, hb;
  for (int i = 0; i < 500; i++) { E e = re(); times_root(c, i, e); if (i < 300) times_root(a, i, e); else times_root(b, i - 300, e); }
  tree_build(&t, a); run(STORE, MAIN, (Input){a, 0, t.root}); ha = pf.sp[0].hd;
  tree_build(&t2, b); run(STORE, MAIN, (Input){b, 0, t2.root}); hb = pf.sp[0].hd;
  tree_build(&scratch, c); Index un = {3, 1, {{LOAD, MAIN}, {LOAD, MAIN}, {STORE, MAIN}}};
  Input in[3] = {{a, &t, .hd = &ha}, {b, &t2, .hd = &hb}, {c, 0, scratch.root}};
  prove(&un, X, in, &pf); expect("the union", verify(&un, &pf, out), 1);
  times_root(c, 500, re()); prove(&un, X, in, &pf); expect("the union with one element more", verify(&un, &pf, out), 0);
  pf.e[2] = emul0(pf.e[0], pf.e[1]); expect("the same, with e_3 set to e_1 e_2", verify(&un, &pf, out), 0);
  printf("\n%d failures\n", failures); return failures;
}

static int cmp(const void *a, const void *b) { return *(double *)a > *(double *)b ? 1 : -1; }
#define MEDIAN(res, n, body) { double T_[n]; for (int r_ = 0; r_ < n; r_++) { double t_ = now(); body; T_[r_] = now() - t_; } qsort(T_, n, 8, cmp); res = T_[n / 2]; }
static void timing(void) {
  mallopt(M_MMAP_THRESHOLD, 1 << 30); mallopt(M_TRIM_THRESHOLD, 1 << 30);   // keep the heap warm between repetitions
  double t; u32 o[16] = {0}; V m[16], cv[8];
  MEDIAN(t, 9, for (int i = 0; i < 1 << 16; i++) b3c(o, o, i, 64, 0, o); asm volatile("" : : "r"(o) : "memory")); printf("compression ns %.1f\n", t * 1e6 / 65536);
  for (int i = 0; i < 16; i++) m[i] = IOTA16; memcpy(cv, m, sizeof cv);
  MEDIAN(t, 9, for (int i = 0; i < 1 << 12; i++) b3c16(cv, m, IOTA16, 64, 0, m, 0); asm volatile("" : : "r"(m) : "memory")); printf("batch_compression ns %.2f\n", t * 1e6 / 65536);
  for (int l = 13; l <= 17; l += 4) {
    size_t n = (size_t)1 << l; E *w = vec(n), *z = vec(24), y[24]; E8 *wl = lanes(w, n); u32 I[34]; Shape p = {l - 3, 3, l + 1, 7, 0, 34, 24};
    MEDIAN(t, 9, values(wl, n, z, 24, y)); printf("values lK %d ns %.2f\n", l, t * 1e6 / 24 / n);
    MEDIAN(t, 9, point_weights(wl, n, z, y, 24)); printf("point_weights lK %d ns %.2f\n", l, t * 1e6 / 24 / n);
    E *c = vec(34); for (int i = 0; i < 34; i++) I[i] = rnd() % (2 * n);
    double t0; MEDIAN(t, 9, row_weights(wl, &p, I, c, z[0])); p.t = 0; MEDIAN(t0, 9, row_weights(wl, &p, I, c, z[0]));
    printf("row_weights lK %d ns %.2f\n", l, (t - t0) * 1e6 / 34 / (n / 8));
  }
  for (int l = 9; l <= 18; l++) for (int lm = 1; lm <= 7 && l - lm >= 4; lm++) {
    Shape p = {l - lm, lm, l - lm + 4, 7}; Tree tr = tree_alloc(p); E *w = vec((size_t)1 << l);
    MEDIAN(t, 7, tree_build(&tr, w)); printf("tree lK %d lm %d ms %.3f\n", l, lm, t);
    free(w); munmap(tr.rows, (size_t)32 << (p.h + lm)); for (int e = p.c; e <= p.h; e++) munmap(tr.lab[e], (size_t)32 << e);
  }
  struct { const char *name; int type; Shape p; } R[] = {{"store", STORE, MAIN}, {"load", LOAD, MAIN}, {"store_johnson", STORE, JOHNSON}, {"load_johnson", LOAD, JOHNSON}, {"exact", EXACT, EX}, {"canonical", CANON, CANONICAL}};
  E *w = vec(K); static Handle h;
  for (int i = 0; i < 6; i++) {
    Tree tr = tree_alloc(R[i].p); Index ix = {1, 0, {{R[i].type, R[i].p}}}; double a[21], b[21];
    for (int r = 0; r < 21; r++) {
      double t0 = now(); tree_build(&tr, w); a[r] = now() - t0;
      prove(&ix, X, &(Input){w, &tr, .hd = R[i].type == LOAD ? &h : 0}, &pf); a[r] += page_ms;
      if (!verify(&ix, &pf, out)) abort();
      b[r] = verify_ms;
    }
    h = pf.sp[0].hd; qsort(a, 21, 8, cmp); qsort(b, 21, 8, cmp); printf("%s prover ms %.3f verifier ms %.3f\n", R[i].name, a[10], b[10]);
  }
  MEDIAN(t, 9, pub(w, K)); printf("plain_hash ms %.3f\n", t);
}
int main(int c, char **v) { field_init(); if (c > 1) return timing(), 0; return tests(); }
