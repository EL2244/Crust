// Runs the lane's text on values: as the prover, which computes and sends each message, or as the verifier, which reads it.
#pragma once
#include "text.h"
#include <malloc.h>
namespace sig {
struct Channel {
  virtual void message(u128 *m, long n) = 0;        // send or read
  virtual void draw(int bits, u128 *o, long n) = 0; // coins under bits + 4 grinding bits
};
struct Native {
  typedef u128 V;
  static const bool native = true;
  Channel &ch;
  bool proving;
  long failed = 0, rounds = 0, words = 0;
  vector<int> bits_drawn;
  const char *skip = 0, *first = 0; // tests: a check to leave out; the first check that failed
  long forged = -1, powers = 0;     // tests: the number of a power that the prover gets wrong
  Native(Channel &c, bool proving) : ch(c), proving(proving) {}
  u128 val(V a) { return a; }
  V con(u128 c) { return c; }
  V add(V a, V b) { return a ^ b; }
  V can(V a) { return kcan(a); }
  V keep(V a) { return a; }
  V frob(V a, int j) { // by tables, as the negative powers are long chains of squarings
    static LM *t[127];
    j = (j % 127 + 127) % 127;
    if (j < 4) return kfrob(kcan(a), j);
    if (!t[j]) { F c[128]; for (int i = 0; i < 128; i++) c[i] = uf(kfrob(kcan((u128)1 << i), j)); lm_make(t[j] = new LM, c); }
    return fu(lm_ap(t[j], uf(a)));
  }
  V high(V a, int from) { return a >> from; }
  V kdot(const vector<std::pair<V, V>> &p) { V s = 0; for (auto &x : p) s ^= kmul(kcan(x.first), kcan(x.second)); return s; }
  V bits(V a, const V *w, int off, int st, int n) { V s = 0; for (int i = 0; i < n; i++) s ^= w[i] & -(a >> off + st * i & 1); return s; }
  vector<V> tensor(const V *r, int k, long n) { KV c(r, r + k); for (auto &x : c) x = kcan(x); c = keq(&c[0], k); c.resize(n); return c; }
  void zero(V a, const char *check) { if (a && !(skip && !strcmp(skip, check)) && !failed++) first = check; }
  u128 forge(u128 x, const char *) { return powers++ == forged ? kmul(x, 2) : x; }
  template <class T> vector<V> recv(long n, T f) { vector<V> m(n); if (proving) f(&m[0]); ch.message(&m[0], n); words += n; return m; }
  vector<V> coins(int g, long n) { vector<V> o(n); ch.draw(g, &o[0], n); rounds++, bits_drawn.push_back(g); return o; }
  V coin(int g) { return coins(g, 1)[0]; }
  static u128 fmul(u128 a, u128 b) { return fu(fm(uf(a), uf(b))); }
  void cross(Text<Native> &t, V th, const KV &P, const KV &r, const KV &ez, const KV &el, const KV &eh) {
    u128 p[128] = {1}, v = 0, la = t.nu.back();
    t.nu.pop_back();
    for (int i = 1; i < 128; i++) p[i] = fmul(p[i - 1], th);
    for (int i = P.size(); i--;) v = fmul(v, fmul(p[127], th)) ^ lift_at(P[i], p);
    for (auto &x : r) t.rc.push_back(lift_at(kcan(x), p));
    for (auto &x : ez) t.bit.push_back(lift_at(x, p));
    KV lo;
    for (auto &x : el) lo.push_back(lift_at(x, p));
    for (long i = 0, h = 0; i < LAY[t.form].words; i++) { static u128 y; if (i % lo.size() == 0) y = fmul(la, lift_at(eh[h++], p)); t.word.push_back(fmul(y, lo[i % lo.size()])); }
    t.v0 = fmul(la, v);
    if (t.form == TOP) { // the constant words are not committed
      F e[1 << SLOT_BITS];
      eqt((F *)&t.rc[t.L - SLOT_BITS], SLOT_BITS, e);
      for (auto &h : t.A.held()) {
        u128 s = 0, y = 0;
        for (size_t i = 0; i < h.words.size(); i++) s ^= fmul(t.word[TOP_ROW * ROWS + h.first + i], bits(h.words[i], &t.bit[0], 0, 1, 64));
        for (int q : h.slots) y ^= fu(e[q]);
        t.v0 ^= fmul(s, y);
      }
      t.word.resize(TOP_ROW * ROWS);
    }
  }
};
// the prover's state for one batch
struct Prover {
  Form form;
  int L;
  u64 *W; // W[word << L | slot], in the order of the form
  Ring R;
  Products S;
  std::unique_ptr<Powers> I;
  Prover(Form f, const Matrix &A, int L) : form(f), L(L), W((u64 *)big(8l * LAY[f].words << L)), R(f, A, L, W), S(L, LAY[f].words, W) {
    mallopt(M_MMAP_THRESHOLD, 1 << 30), mallopt(M_TRIM_THRESHOLD, 1 << 30); // tables are made again for every batch
    if (f == TOP) I.reset(new Powers);
    if (f == TOP) for (int i = 0; i < CONSTANTS; i++) for (long j = 0; j < 1l << L; j++) W[((long)TOP_ROW * ROWS + i << L) + j] = A.word(j % (1 << SLOT_BITS), i);
  }
  void attach(Text<Native> &t) { R.decode(), t.R = &R, t.S = &S, t.I = I.get(); }
};
} // namespace sig
