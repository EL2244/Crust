// The library, as one translation unit: load, prove and verify.
#include "hash.c"
#include "format.c"
#include "keys.c"
#include "open.c"
#include "kernels.h"
#include "image.c"
#include "longform.c"
#include "layers.c"
#include "witness.c"
#include "front.c"
double PT[16];   // processor time by phase (elapsed time if WALL is set)
static double tick(void) { static double last; struct timespec t; clock_gettime(getenv("WALL") ? CLOCK_MONOTONIC : CLOCK_PROCESS_CPUTIME_ID, &t); double x = t.tv_sec + t.tv_nsec * 1e-9, d = x - last; last = x; return d; }
static void seal_start(void) { seal_init(); encode_init(); kernels_init(); layers_init(); }
static int seal_load(Image *I, const u8 *m, size_t n) { if (!load_image(I, m, n)) return 0; front_load(I); return 1; }
static int run(Tr *t, const Image *I, const List *L, Prover *v) {
  static Claim c; static F h[2][8192], X[2][128][32]; Weight w = {.h = {h[0], h[1]}}; Commit *volatile m = 0; int ok = 0;
  c.v = F0; c.j = c.n = c.ns = 0; c.pi = v ? v->tab.pi : 0;
  if (!setjmp(t->out)) { m = commit0(t, L->f, v ? &v->tab : 0); if (v) PHASE(1);
    front(t, I, L, v, &c, &w, X); opening(t, L->f, m, &c, &w, v ? X : 0); if (v) PHASE(6);
    ok = v || t->pos == t->len; }
  if (m) commit_free(m);
  return ok;
}
static int seal_verify(const Image *I, const List *L, const u8 *b, size_t n) {
  if (n < 32 + 8192 || n >= 32 + (1 << 18)) return 0;
  Tr t = {.b = (u8 *)b + 32, .len = n - 32}; tr_start(&t, session(I, L, b)); return run(&t, I, L, 0);
}
static void prover_free(Prover *v) {
  void *p[] = {v->tab.f, v->tab.pi, v->WT, v->OT, v->FW, v->G, v->B, v->A1, v->B1, v->S, v->U, v->Wt[0], v->Wt[1], v->Ut[0], v->Ut[1], v->w[0], v->w[1], v->u[0], v->u[1]};
  for (unsigned i = 0; i < sizeof p / 8; i++) free(p[i]);
  layers_end(&v->Y);
}
// Up to four attempts, each on its own 56 random bytes; returns the length of the seal, or 0
static size_t seal_prove(const Image *I, const List *L, const u64 *W, const u8 salt[32], u8 o[4][56], const u8 secret[32], Dg code, u8 *out) {
  Dg sid = session(I, L, salt); memcpy(out, salt, 32);
  for (int a = 0; a < 4; a++) { Prover v = {.W = W}; u64 k1[8], k2[8]; Tr t = {.prover = 1, .b = out + 32, .len = (1 << 18) - 1, .budget = grind_budget(L->f)};
    tick(); witness(&v, I, L); key1(k1, a, o[a], secret, code); key2(k2, k1, sid, v.dg); masks(L->f, &v.tab, k2, sid); PHASE(0);
    tr_start(&t, sid); int ok = run(&t, I, L, &v);
    prover_free(&v);
    if (ok) { ok = seal_verify(I, L, out, 32 + t.pos); PHASE(7); return ok ? 32 + t.pos : 0; }
    if (!t.stop) return 0;   // a check failed: W is not a witness
  }
  return 0;
}
