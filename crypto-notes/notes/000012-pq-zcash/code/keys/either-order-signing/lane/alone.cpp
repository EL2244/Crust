// The lane alone: real rows as lane words, a BLAKE3 transcript, and the last claim checked directly on the words.
// alone plain|top L [test]
#include <immintrin.h>
#include <algorithm>
#include <functional>
extern "C" {
#include "field.h"
#include "field8.h"
typedef uint32_t u32;
#include "blake3.h"
#include "shifted_keys.h"
}
#include "native.h"
#include "rows.h"
using namespace sig;
struct Script : Channel { // messages, and coins hashed from all of them; the grinding bits are counted and not ground
  vector<u128> pf;
  size_t at = 0;
  bool proving;
  u32 st[16] = {1};
  Script(bool p) : proving(p) {}
  void mix(u128 a, u128 b) { u32 m[16] = {}; memcpy(m, &a, 16), memcpy(m + 4, &b, 16); b3c(st, m, 0, 64, 0, st); }
  void message(u128 *m, long n) { for (long i = 0; i < n; i++) { if (proving) pf.push_back(m[i]); else m[i] = at < pf.size() ? pf[at] : 0, at++; mix(m[i], 0); } }
  void draw(int g, u128 *o, long n) { for (long i = 0; i < n; i++) mix(g, 1), memcpy(o + i, st + 8, 16); }
};
static Matrix A;
static Form form;
static int L;
// the claim that the base would prove
static bool last_claim(Text<Native> &t, Prover &P) {
  vector<u128> e(1l << L);
  F r[16];
  for (int i = 0; i < L; i++) r[i] = uf(t.rc[i]);
  eqt(r, L, (F *)&e[0]);
  LM *m = new LM;
  F c[128] = {};
  for (int i = 0; i < 64; i++) c[i] = uf(t.bit[i]);
  lm_make(m, c);
  F s = F0;
  for (long w = 0; w < (long)t.word.size(); w++) { F y = F0; if (file_word(form, w) >= 0) for (long j = 0; j < 1l << L; j++) y ^= fm(uf(e[j]), lm_ap(m, uf(P.W[(w << L) + j]))); s ^= fm(y, uf(t.word[w])); }
  delete m;
  return fu(s) == t.v0;
}
static const char *verify(const vector<u128> &pf, Prover &P, const char *skip = 0, double *ms = 0) {
  Script s(false);
  s.pf = pf;
  Native b(s, false);
  b.skip = skip;
  Text<Native> t(b, form, A, L);
  u64 q = nanos();
  t.run(14);
  if (ms) *ms = (nanos() - q) / 1e6;
  return s.at != pf.size() ? "length" : b.failed ? b.first : last_claim(t, P) ? "accepted" : "last claim";
}
static vector<u128> prove(Prover &P, long forged = -1, bool show = false) {
  Script s(true);
  Native b(s, true);
  b.forged = forged;
  Text<Native> t(b, form, A, L);
  u64 q = nanos();
  P.attach(t), t.run(14);
  if (forged >= b.powers) abort();
  if (show) { fprintf(stderr, "prover %.3f ms a slot\n", (nanos() - q) / 1e6 / (1 << L)); printf("rounds %ld words %ld instances %ld powers %ld\n", b.rounds, b.words, (long)t.inst.size(), b.powers); }
  return s.pf;
}
int main(int c, char **a) {
  f_init();
  form = *a[1] == 't' ? TOP : PLAIN, L = atoi(a[2]);
  Rows rows(64);
  A = rows.A;
  printf("%s form, %d slots, matrix %s\n", a[1], 1 << L, A.fits(form) ? "fits" : "does not fit");
  Prover P(form, A, L);
  auto load = [&] { for (int i = 0; i < LAY[form].words; i++) if (int f = file_word(form, i); f >= 0) for (long j = 0; j < 1l << L; j++) P.W[((long)i << L) + j] = rows.words[(2 * j + f / FILE_ROW) % 64 * FILE_ROW + f % FILE_ROW]; };
  load();
  prove(P);
  auto pf = prove(P, -1, true);
  double ms;
  printf("honest: %s\n", verify(pf, P, 0, &ms));
  fprintf(stderr, "verifier %.1f ms\n", ms);
  if (c < 4) return 0;
  const Layout &y = LAY[form];
  struct { const char *n; long bit; } flips[] =
#ifdef MANY
    {{"z1", y.x(0, 3, 7, 2)}, {"rho", y.x(1, 15, 255, 17)}, {"w1", y.w1(0, 2, 100, 3)}, {"t1", y.t1(1, 5, 31, 13)}, {"z0", y.z0(0, 77, 1)}, {"sign of z0", y.z0(1, 200, 3)},
     {"form", y.s(0, 1, 130, 4)}, {"top weight of a form", y.s(1, 0, 3, 17)}, {"slack of the norm", y.slack(0, 9)}, {"top bit of the slack", y.slack(1, 63)}};
#else
    {{"z", y.z(0, 3, 7, 2)}, {"top weight of z", y.z(1, 6, 255, 19)}, {"u", y.u(1, 0, 0, 0)}, {"top weight of u", y.u(0, 7, 9, 19)}, {"w1", y.w1(0, 2, 100, 3)}, {"t1", y.t1(1, 5, 31, 9)}, {"c", y.ch(0, 77, 1)}};
#endif
  for (auto &f : flips) {
    u64 *w = &P.W[(f.bit >> 6 << L) + 5];
    *w ^= 1ul << (f.bit & 63);
    printf("false row (%s): %s; ", f.n, verify(prove(P), P));
    printf("true proof on the changed words: %s\n", verify(pf, P));
    *w ^= 1ul << (f.bit & 63);
  }
  { u64 *w = &P.W[9]; *w ^= 1; auto p = prove(P); *w ^= 1; printf("control, false row with the check that refuses it left out and the words as proved: "); *w ^= 1; puts(verify(p, P, form == TOP ? "round" : "rows")); *w ^= 1; }
  if (form == TOP) for (long k : {0, 100, 400, 700, 1000}) { auto p = prove(P, k); printf("false power %ld: %s\n", k, verify(p, P)); }
  long acc = 0, n = 200;
  for (long i = 0; i < n; i++) { auto p = pf; p[(i * 7919 + 13) % p.size()] ^= (u128)1 << i * 37 % 128; acc += !strcmp(verify(p, P), "accepted"); }
  printf("flipped bits accepted %ld/%ld\n", acc, n);
  for (int d : {-1, 1}) { auto p = pf; p.resize(p.size() + d); printf("a proof %s by a word: %s\n", d < 0 ? "cut" : "extended", verify(p, P)); }
}
