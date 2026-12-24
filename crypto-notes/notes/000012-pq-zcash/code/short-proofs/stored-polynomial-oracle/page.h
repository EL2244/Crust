// Section D: store, load, exact load, canonical slot, public store, export and the identity Y1 Y2 = Y3.
// The base IOP is reduced to what the pages use. Its commitment is ideal: a table from names to vectors, in which the verifier reads
// the multilinear extension of each slot's vector at one point. The claims are batched and proved by a sumcheck, as in Lemma 7.
#include "claims.h"

enum { STORE, LOAD, EXACT, CANON, PUBSTORE };
#define MAXS 200
#define MAXT 140
#define SLOTS 3
typedef struct { D rt, om; E y[MAXS]; } Handle;                       // a handle's contents
typedef struct { int type; Shape p; } Slot;
typedef struct { int n, identity; Slot slot[SLOTS]; } Index;          // all slots have the same length K
typedef struct { D digest; Handle hd; D cap[512], sib[MAXT][24]; E row[MAXT][128]; } SlotProof;
typedef struct { D x, com; SlotProof sp[SLOTS]; E e[SLOTS], round[20][2]; } Proof;
// The vector, and a tree, a root or a stored handle. A cheating prover also picks the slot's digest.
typedef struct { const E *w; const Tree *tree; D rt; const Handle *hd; const D *digest; } Input;
// The tests can drop one check of the verifier, or absorb zeros in place of one message.
enum { NONE, IDENTITY, HANDLE_CHECK, CAP_CHECK, PATH_CHECK, ABS_DIGEST, ABS_COM, ABS_EMITTED, ABS_E, ABS_ROUND };
static int off; static const u8 zeros[64];
AI const void *unless(int what, const void *p) { return off == what ? zeros : p; }

AI int opens(int type) { return type == LOAD || type == EXACT || type == CANON; }
AI int emits(int type) { return type == STORE || type == PUBSTORE; }
AI int logK(const Shape *p) { return p->lk + p->lm; }
static D handle(int type, const Shape *p, const Handle *h) {
  static E in[MAXS + 2]; int n = 0; counter = HANDLE;
  memcpy(in + n++, &h->rt, 32);
  if (type != CANON) memcpy(in + n++, &h->om, 32);
  memcpy(in + n, h->y, 32 * p->s);
  if (type == PUBSTORE) return chain(HDP, 1u << logK(p), 0, in, 32 * (n + p->s));
  return chain(type == CANON ? CAN : HD, code_id(p), page_id(p), in, 32 * (n + p->s));
}
static void pin_points(int type, const Shape *p, const Handle *h, E *z) {
  counter = PINS;
  if (type == CANON) squeeze(G_CAN, 0, h->rt, z, 32 * p->s); else squeeze(G_PIN, 0, h->om, z, 32 * p->s);
}
// One group for each binary digit of t, and one uniform position in each of the group's equal intervals.
static void positions(const Shape *p, int slot, D om, u32 *I) {
  u8 b[512]; int bits = 0, at = 0, n = 0; counter = POSITIONS;
  for (int e = 7; e >= 0; e--) if (p->t >> e & 1) bits += (p->h - e) << e;
  squeeze(G_POS, slot, om, b, (bits + 7) / 8);
  for (int e = 7; e >= 0; e--) if (p->t >> e & 1)
    for (u32 u = 0; u < 1u << e; u++) {
      u32 x = 0; for (int i = 0; i < p->h - e; i++, at++) x |= (u32)(b[at >> 3] >> (at & 7) & 1) << i;
      I[n++] = u << (p->h - e) | x;
    }
}
static D index_id(const Index *ix) {
  u32 v[2 + 3 * SLOTS] = {ix->n, ix->identity}; counter = BASE;
  for (int i = 0; i < ix->n; i++) v[2 + 3 * i] = ix->slot[i].type, v[3 + 3 * i] = code_id(&ix->slot[i].p), v[4 + 3 * i] = page_id(&ix->slot[i].p);
  return chain(INIT, 0, 1, v, sizeof v);
}
static D omega_state(const Index *ix, const Proof *pf) {   // steps 1 and 2
  D st = absorb(index_id(ix), INIT, 0, &pf->x, 32);
  counter = ABSORB; for (int i = 0; i < ix->n; i++) st = absorb(st, INIT, i + 1, unless(ABS_DIGEST, &pf->sp[i].digest), 32);
  counter = BASE; return absorb(st, ABS, 0, unless(ABS_COM, &pf->com), 32);
}
static D first_message(const Index *ix, const Proof *pf, D st, const D *emitted) {   // step 5
  int step = 1; counter = ABSORB;
  for (int i = 0; i < ix->n; i++) if (emits(ix->slot[i].type)) st = absorb(st, ABS, step++, unless(ABS_EMITTED, emitted + i), 32);
  counter = BASE; if (ix->identity) for (int i = 0; i < ix->n; i++) st = absorb(st, ABS, step++, unless(ABS_E, pf->e + i), 32);
  return absorb(st, ABS, step, "", 0);
}
static E coin(D st, int i) { E c[3]; counter = BASE; squeeze(G_COIN, 0, st, c, 96); return c[i]; }
static E extension(const E *w, int l, const E *r) {
  size_t n = (size_t)1 << l; E *a = malloc(32 * n); memcpy(a, w, 32 * n);
  for (int b = 0; b < l; b++) { n /= 2; for (size_t i = 0; i < n; i++) a[i] = eadd(a[2 * i], emul0(r[b], eadd(a[2 * i], a[2 * i + 1]))); }
  E o = a[0]; free(a); return o;
}

// The ideal commitment keeps the last eight commitments, with the length of their vectors.
static struct { D com; int l; E *w[SLOTS]; } table[8];
static D commit(const Index *ix, const Input *in) {
  static u64 nonce; size_t bytes = (size_t)32 << logK(&ix->slot[0].p); int at = ++nonce % 8; counter = BASE;
  table[at].l = logK(&ix->slot[0].p);
  for (int i = 0; i < SLOTS; i++) free(table[at].w[i]), table[at].w[i] = i < ix->n ? memcpy(malloc(bytes), in[i].w, bytes) : 0;
  return table[at].com = chain(WIT, 0, 0, &nonce, 8);
}
static E **committed(D com, int l) { for (int i = 0; i < 8; i++) if (table[i].w[0] && table[i].l == l && deq(table[i].com, com)) return table[i].w; return 0; }

static double page_ms;   // time in prove() on values, openings and weights, without the tree and the stand-in for the base IOP
static void prove_from(const Index *ix, D x, D com, const Input *in, Proof *pf) {
  int l = logK(&ix->slot[0].p); size_t K = (size_t)1 << l;
  static E z[SLOTS][MAXS + 1], c[MAXS + MAXT + 1]; static u32 I[SLOTS][MAXT]; D emitted[SLOTS]; E8 *wl[SLOTS]; E *g[SLOTS], *w[SLOTS];
  pf->x = x; pf->com = com;
  double t0 = now();
  for (int i = 0; i < ix->n; i++) {
    int ty = ix->slot[i].type; const Shape *p = &ix->slot[i].p; SlotProof *s = pf->sp + i;
    wl[i] = emits(ty) || ty == CANON || ix->identity ? lanes(in[i].w, K) : 0;
    if (in[i].hd) s->hd = *in[i].hd; else s->hd.rt = in[i].tree ? in[i].tree->root : in[i].rt;
    if (ty == CANON && !in[i].hd) pin_points(ty, p, &s->hd, z[i]), values(wl[i], K, z[i], p->s, s->hd.y);
    s->digest = in[i].digest ? *in[i].digest : ty == LOAD || ty == CANON ? handle(ty, p, &s->hd) : s->hd.rt;
  }
  D om = omega_state(ix, pf); E zeta; counter = BASE; squeeze(G_ID, 0, om, &zeta, 32);
  for (int i = 0; i < ix->n; i++) {
    int ty = ix->slot[i].type; const Shape *p = &ix->slot[i].p; SlotProof *s = pf->sp + i;
    if (emits(ty)) s->hd.om = om;
    pin_points(ty, p, &s->hd, z[i]);
    if (emits(ty)) values(wl[i], K, z[i], p->s, s->hd.y), emitted[i] = handle(ty, p, &s->hd);
    if (ix->identity) values(wl[i], K, &zeta, 1, pf->e + i), z[i][p->s] = zeta;
    free(wl[i]);
    if (!opens(ty)) continue;
    positions(p, i, om, I[i]);
    for (u32 j = 0; j < 1u << p->c; j++) s->cap[j] = label(in[i].tree, p->c, j);
    for (int j = 0; j < p->t; j++) {
      memcpy(s->row[j], in[i].tree->rows + ((size_t)I[i][j] << p->lm), 32 << p->lm);
      for (int e = p->h; e > p->c; e--) s->sib[j][p->h - e] = label(in[i].tree, e, (I[i][j] >> (p->h - e)) ^ 1);
    }
  }
  D st = first_message(ix, pf, om, emitted); E eta = coin(st, 0), nu = coin(st, 1), gam = coin(st, 2), gi = E1;
  for (int i = 0; i < ix->n; i++, gi = emul0(gi, gam)) {   // claim number j of slot i has the coefficient gamma^i eta^(j+1), times nu^column
    const Shape *p = &ix->slot[i].p; int s = p->s + ix->identity, t = opens(ix->slot[i].type) ? p->t : 0;
    E8 *gl = aligned_alloc(64, 32 * K); memset(gl, 0, 32 * K);
    c[0] = emul0(gi, eta); for (int j = 1; j < s + t; j++) c[j] = emul0(c[j - 1], eta);
    point_weights(gl, K, z[i], c, s);
    if (t) row_weights(gl, p, I[i], c + s, nu);
    g[i] = malloc(32 * K); for (size_t j = 0; j < K / 8; j++) vstore(g[i] + 8 * j, gl[j]);
    free(gl);
  }
  page_ms = now() - t0;
  for (int i = 0; i < ix->n; i++) w[i] = malloc(32 * K), memcpy(w[i], in[i].w, 32 * K);
  for (int b = 0; b < l; b++) {
    E h0 = E0, h2 = E0; size_t n = K >> (b + 1);
    for (int i = 0; i < ix->n; i++) for (size_t j = 0; j < n; j++)
      h0 = eadd(h0, emul0(g[i][2 * j], w[i][2 * j])), h2 = eadd(h2, emul0(eadd(g[i][2 * j], g[i][2 * j + 1]), eadd(w[i][2 * j], w[i][2 * j + 1])));
    pf->round[b][0] = h0; pf->round[b][1] = h2; counter = BASE; st = absorb(st, ABS, 100 + b, unless(ABS_ROUND, pf->round[b]), 64); E r = coin(st, 0);
    for (int i = 0; i < ix->n; i++) for (size_t j = 0; j < n; j++)
      g[i][j] = eadd(g[i][2 * j], emul0(r, eadd(g[i][2 * j], g[i][2 * j + 1]))), w[i][j] = eadd(w[i][2 * j], emul0(r, eadd(w[i][2 * j], w[i][2 * j + 1])));
  }
  for (int i = 0; i < ix->n; i++) free(g[i]), free(w[i]);
}
static void prove(const Index *ix, D x, const Input *in, Proof *pf) { prove_from(ix, x, commit(ix, in), in, pf); }

// The extension at r of the table of products of the f_b over the bits of its index.
static E tensor_at(const E *r, const E *f, int l) {
  E o = E1;
  for (int b = 0; b < l; b++) { E x = eadd(E1, emul(r[b], eadd(E1, f[b]))); o = b ? emul(o, x) : x; }
  return o;
}
static double verify_ms;   // time in verify() up to the reading of the ideal commitment
// Returns 1 if the proof is accepted, and writes the handles that it emits.
static int verify(const Index *ix, const Proof *pf, D *emitted) {
  int l = logK(&ix->slot[0].p); static E z[SLOTS][MAXS + 1]; static u32 I[SLOTS][MAXT]; E r[20], f[20], T = E0, G = E0, wt[SLOTS];
  double t0 = now(); D om = omega_state(ix, pf); E zeta = E0;
  if (ix->identity) { counter = BASE; squeeze(G_ID, 0, om, &zeta, 32); if (!eeq(emul0(pf->e[0], pf->e[1]), pf->e[2]) && off != IDENTITY) return 0; }
  for (int i = 0; i < ix->n; i++) {
    int ty = ix->slot[i].type; const Shape *p = &ix->slot[i].p; const SlotProof *s = pf->sp + i; static Handle h;
    h = s->hd;
    if (ty == LOAD || ty == CANON) { if (!deq(handle(ty, p, &h), s->digest) && off != HANDLE_CHECK) return 0; } else h.rt = s->digest;
    if (emits(ty)) h.om = om, emitted[i] = handle(ty, p, &h);
    pin_points(ty, p, &h, z[i]); z[i][p->s] = zeta;
    if (!opens(ty)) continue;
    positions(p, i, om, I[i]);
    counter = CAPS; if (!deq(chain(CAP, code_id(p), 0, s->cap, 32 << p->c), h.rt) && off != CAP_CHECK) return 0;
    for (int j = 0; j < p->t; j++) {
      u32 at = I[i][j]; counter = ROWS; D d = leaf(p, at, s->row[j]); counter = PATHS;
      for (int e = p->h - 1; e >= p->c; e--, at >>= 1) { D o = s->sib[j][p->h - 1 - e]; d = at & 1 ? node(p, e, at >> 1, o, d) : node(p, e, at >> 1, d, o); }
      if (!deq(d, s->cap[at]) && off != PATH_CHECK) return 0;
    }
  }
  D st = first_message(ix, pf, om, emitted); E eta = coin(st, 0), nu = coin(st, 1), gam = coin(st, 2);
  for (int i = ix->n; i--;) {   // the batched value, by Horner's rule
    const Shape *p = &ix->slot[i].p; const SlotProof *s = pf->sp + i; E a = E0;
    for (int j = opens(ix->slot[i].type) ? p->t : 0; j--;) {
      E u = s->row[j][(1 << p->lm) - 1]; for (int c = (1 << p->lm) - 1; c--;) u = eadd(emul(u, nu), s->row[j][c]);
      a = emul(eadd(a, u), eta);
    }
    if (ix->identity) a = emul0(eadd(a, pf->e[i]), eta);
    for (int j = p->s; j--;) a = emul(eadd(a, s->hd.y[j]), eta);
    T = eadd(emul0(T, gam), a);
  }
  for (int b = 0; b < l; b++) {
    counter = BASE; st = absorb(st, ABS, 100 + b, unless(ABS_ROUND, pf->round[b]), 64); r[b] = coin(st, 0);
    E h0 = pf->round[b][0], h2 = pf->round[b][1];
    T = eadd(h0, emul0(r[b], eadd(eadd(T, h2), emul0(r[b], h2))));
  }
  for (int i = ix->n; i--;) {   // the extension of the batched weights at r, claim by claim
    const Shape *p = &ix->slot[i].p; E a = E0;
    if (opens(ix->slot[i].type)) {
      for (int j = p->t; j--;) { for (int b = 0; b < p->lk; b++) f[b] = ek(omega(I[i][j] >> b)); a = emul(eadd(a, tensor_at(r + p->lm, f, p->lk)), eta); }
      f[0] = nu; for (int b = 1; b < p->lm; b++) f[b] = esqr(f[b - 1]);
      a = emul(a, tensor_at(r, f, p->lm));
    }
    for (int j = p->s + ix->identity; j--;) { f[0] = z[i][j]; for (int b = 1; b < l; b++) f[b] = esqr(f[b - 1]); a = emul(eadd(a, tensor_at(r, f, l)), eta); }
    wt[i] = a;
  }
  verify_ms = now() - t0;
  E **w = committed(pf->com, l); if (!w || !w[ix->n - 1]) return 0;
  for (int i = ix->n; i--;) G = eadd(emul0(G, gam), emul0(wt[i], extension(w[i], l, r)));
  return eeq(T, G);
}
// Outside any circuit: are these the contents of the handle hd, and does the page hold v?
static int export(int type, const Shape *p, D hd, const Handle *h, const E *v, Tree *scratch) {
  size_t K = (size_t)1 << logK(p); static E z[MAXS], y[MAXS];
  if (!deq(handle(type, p, h), hd)) return 0;
  if (type == PUBSTORE) { if (!deq(pub(v, K), h->rt)) return 0; } else { tree_build(scratch, v); if (!deq(scratch->root, h->rt)) return 0; }
  E8 *vl = lanes(v, K); pin_points(type, p, h, z); values(vl, K, z, p->s, y); free(vl);
  return !memcmp(y, h->y, 32 * p->s);
}
static long opening_bytes(int type, const Shape *p) {
  return 32L * ((1 << p->c) + p->t * (p->h - p->c) + (p->t << p->lm) + (type == LOAD ? 2 : type == CANON) + p->s);
}
