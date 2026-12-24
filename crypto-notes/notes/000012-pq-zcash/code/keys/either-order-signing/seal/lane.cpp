// The signature lane in the clear, behind the three calls that shared/masked-seal makes with -DWITH_LANE.
#include <immintrin.h>
#include <algorithm>
#include <functional>
#include <malloc.h>
extern "C" {
#include "seal.h"
}
#include "native.h"
using namespace sig;
static Matrix A;
static std::unique_ptr<Prover> P;
struct Stopped {};
struct Transcript : Channel {
  Tr *t;
  int X;
  Transcript(Tr *t, int X) : t(t), X(X) {}
  template <class T> void guard(T f) { // the transcript leaves by longjmp, which must not cross C++ frames
    jmp_buf outer;
    memcpy(outer, t->out, sizeof outer);
    bool stopped = setjmp(t->out);
    if (!stopped) f();
    memcpy(t->out, outer, sizeof outer);
    if (stopped) throw Stopped();
  }
  void message(u128 *m, long n) { guard([=] { tr_words(t, (F *)m, n); }); }
  void draw(int g, u128 *o, long n) { guard([=] { tr_draw(t, g + X, (F *)o, n); }); }
};
int lane_load(const u8 *b, size_t len, const u32 **lanes) {
  const u32 *s = (const u32 *)b;
  f_init();
  if (len != LANES_AT + 8 * FILE_ROW * ROWS || s[0] != LAYOUT || s[1] != ROWS) return 0;
  A.read(s), *lanes = s + LANES_AT / 4;
  return A.fits(PLAIN) ? FILE_ROW * ROWS : 0;
}
V *lane_words(int LN) {
  if (!P || P->L != LN) {
#pragma omp critical
    if (!P || P->L != LN) P.reset(new Prover(PLAIN, A, LN));
  }
  return (V *)P->W;
}
int lane_draw(Tr *t, int LN, int n, int X, F *w, F *v, F *weight, F *bit, E *totals) try {
  Transcript ch(t, X);
  Native b(ch, t->prover);
  Text<Native> x(b, PLAIN, A, LN);
#ifdef HOOKS // tests: the prover goes on after a failed check, or runs the lane on a changed word; the verifier leaves out a check
  if (const char *s = getenv("WORD"); s && t->prover) P->W[atol(s) << LN] ^= 2;
  if (!t->prover) b.skip = getenv("SKIP");
#endif
  if (t->prover) P->attach(x);
  x.run(n);
  memcpy(w, &x.rc[0], 16 * LN), memcpy(w + LN, &x.nu[0], 16 * n), memcpy(weight, &x.word[0], 16 * x.word.size()), memcpy(bit, &x.bit[0], 1024);
  *v = uf(x.v0);
  if (totals) { // the claim, slot by slot
    E nibble[16][2];
    for (int i = 0; i < 256; i++) { u128 s = 0; for (int k = 0; k < 4; k++) if (i >> k & 1) s ^= x.bit[i / 16 * 4 + k]; ep(&nibble[i / 16][i / 8 % 2], i % 8, uf(s)); }
    long G = 1l << LN - 3;
    vector<Ac> sum(G, A0);
    for (long i = 0; i < (long)x.word.size(); i++) for (long g = 0; g < G; g++) {
      E s = E0;
      for (int c = 0; c < 16; c++) { V y = _mm512_srli_epi64(((V *)P->W)[i * G + g], 4 * c); s = ex(s, (E){_mm512_permutex2var_epi64(nibble[c][0].l, y, nibble[c][1].l), _mm512_permutex2var_epi64(nibble[c][0].h, y, nibble[c][1].h)}); }
      mac(&sum[g], s, eb(weight[i]));
    }
    for (long g = 0; g < G; g++) totals[g] = red(sum[g]);
  }
#ifdef HOOKS
  if (t->prover && getenv("FORCE")) return 1;
#endif
  return !b.failed;
} catch (Stopped) { return 0; }
