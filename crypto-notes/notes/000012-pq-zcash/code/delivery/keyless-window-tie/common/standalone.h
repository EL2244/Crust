// Native checking of a verifier that no step has to prove: the program is built in memory, written, loaded and run.
#pragma once
extern "C" {
void *gk_px(const Pg *);
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
}
struct Checker {
  Pg *P;
  F *w, er[128];
  Checker(const char *fn) {
    P = pg_load(fn);
    gk_px(P);
    w = (F *)aligned_alloc(64, 16L * (P->nword + P->nform + 64 & -4));
  }
  long run(const u8 *in) { return gk_run(P, in, w, w + P->nword, -1, er, -1); } // the number of false rows
  F out(int i) {
    for (u32 k = 0; k < P->nword; k++)
      if ((P->loc[k] & 4095) == 53 + i) return w[k];
    abort();
  }
};
static Fm foreign_format(const u32 *fd, int rank) {
  Fm f = {};
  memcpy(f.fd, fd, 32);
  f.rank = rank;
  return f;
}
