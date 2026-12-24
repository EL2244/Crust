// test_tops.cpp: evaluates the rows of head and top programs on given calls (Row.lean), for test_tops.py.
#include <cstdio>
#include <ctime>
#include "circuit.h"
#include "head.h"
#include "top.h"
using namespace seal;
static u64 rng() { static u64 s = 1; u64 z = s += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static F viewOf(const F* im, const std::vector<State>& in, const std::vector<State>& out, const u32* lo, const u32* hi, int n) {
  u64 x[2] = {};
  for (int i = 0; i < n; i++) for (int h = 0; h < 2; h++) { u32 l = h ? hi[i] : lo[i]; if (l != NOL) x[h] ^= (l & 1 ? out : in)[l / 50][l / 2 % 25]; }
  if (!im) return F(x[0], x[1]);
  F r; for (int b = 0; b < 128; b++) if (x[b / 64] >> (b % 64) & 1) r += im[b];
  return r;
}
/// The sum of nu_j times row j.
static F weighed(const Program& P, const Item& it, const std::vector<State>& in, const Vec& nu) {
  std::vector<State> out; for (auto& s : in) out.push_back(perm(s));
  Words w; it.words(nu.data(), w); Vec a(P.W.size()); F v;
  for (size_t i = 0; i < a.size(); i++) {
    const Wire& q = P.W[i];
    if (q.t == VIEW) a[i] = viewOf(q.map ? P.maps[q.map].data() : nullptr, in, out, q.lanes, q.lanes + 2, 2);
    else if (q.t != SUM) a[i] = w[q.t == LATE].at(q.k);
    else { F s = q.kc; for (u32 u : q.xs) s += a[u]; for (auto& u : q.ls) s += u.second * a[u.first]; for (auto& u : q.ps) s += a[u.first] * a[u.second]; a[i] = s; }
  }
  for (size_t j = 0; j < P.rows.size(); j++) v += P.one(j) ? a[P.rows[j]] : nu[j] * a[P.rows[j]];
  for (size_t j = 0; j < P.fixed.size(); j++) {
    const u32* l = P.fixed[j].lanes; u32 lo[3] = {l[0], l[1], l[4]}, hi[3] = {l[2], l[3], l[5]};
    v += nu[P.rows.size() + j] * (viewOf(nullptr, in, out, lo, hi, 3) + P.fixed[j].c);
  }
  return v;
}
/// 0 if all rows vanish (at random weights). With list, the rows that fail are printed. flip >= 0 flips that bit of the calls' inputs first.
static int holds(const Program& P, const Item& it, long flip, int list) {
  std::vector<State> in(P.ncall); it.calls(in.data());
  if (flip >= 0) in[flip / 1600 % P.ncall][flip / 64 % 25] ^= 1ULL << (flip % 64);
  Vec nu(P.nr()); for (auto& x : nu) x = F(rng(), rng());
  if (weighed(P, it, in, nu).zero()) return 0;
  std::function<void(size_t, size_t)> find = [&](size_t a, size_t b) {
    Vec e(nu.size()); std::copy(nu.begin() + a, nu.begin() + b, e.begin() + a);
    if (list <= 0 || weighed(P, it, in, e).zero()) return;
    if (b - a == 1) { printf(" row %zu of %zu + %zu\n", a, P.rows.size(), P.fixed.size()); list--; } else find(a, (a + b) / 2), find((a + b) / 2, b);
  };
  find(0, nu.size()); fflush(stdout);
  return 1;
}
/// Rows whose weights are bits, as equations on the bits of In and Out. Starting from the given bits, an equation with one unknown bit of In fixes it,
/// and a call whose In is known has a known Out. What is left: bits of In that nothing fixes, and equations that fix nothing (the tests).
struct Pins {
  const Program& P; std::vector<bool> known; std::vector<std::vector<u32>> equations;
  explicit Pins(const Program& P) : P(P), known(3200 * P.ncall) {
    for (auto& f : P.fixed) for (auto half : {std::array<int, 3>{0, 1, 4}, {2, 3, 5}}) for (u32 z = 0; z < 64; z++) {
      std::vector<u32> e; for (int i : half) if (f.lanes[i] != NOL) e.push_back(64 * f.lanes[i] + z);
      add(e);
    }
  }
  void add(std::vector<u32> e) {             // a bit that stands twice drops out
    std::sort(e.begin(), e.end()); std::vector<u32> r;
    for (u32 v : e) if (r.size() && r.back() == v) r.pop_back(); else r.push_back(v);
    if (r.size()) equations.push_back(r);
  }
  void given(u32 call, u32 lane, u32 bits = 64) { for (u32 z = 0; z < bits; z++) known[64 * inLane(call, lane) + z] = true; }
  void views(u32 w, const Vec& word, std::vector<u32>& out) const {
    const Wire& q = P.W[w];
    if (q.t == VIEW) out.push_back(w);
    if (q.t != SUM) return;
    need(q.ls.empty()); for (u32 u : q.xs) views(u, word, out);
    for (auto [c, u] : q.ps) { need(P.W[c].t == WORD); F b = word.at(P.W[c].k); if (!b.zero()) need(b == F(1)), views(u, word, out); }
  }
  void row(u32 j, const Vec& word, std::vector<u32> v) {
    views(P.rows[j], word, v); std::vector<std::vector<u32>> e(128);
    for (u32 w : v) for (u32 b = 0; b < 128; b++) {
      const Wire& q = P.W[w]; F im = q.map ? P.maps[q.map][b] : F::x(b);
      for (u32 o = 0; o < 128; o++) if (im.bit(o)) for (u32 i = 0; i < 2; i++) if (u32 l = q.lanes[2 * (b / 64) + i]; l != NOL) e[o].push_back(64 * l + b % 64);
    }
    for (auto& x : e) add(x);
  }
  void solve(long* left) {
    std::vector<std::vector<u32>> at(known.size()); std::vector<u32> open(equations.size()), missing(P.ncall), work; long fixed = 0;
    auto isOut = [](u32 v) { return v / 64 & 1; };
    for (u32 e = 0; e < equations.size(); e++) for (u32 v : equations[e]) if (!known[v]) at[v].push_back(e), open[e]++;
    std::function<void(u32)> learn = [&](u32 v) {
      known[v] = true; for (u32 e : at[v]) if (--open[e] == 1) work.push_back(e);
      if (!isOut(v) && !--missing[v / 3200]) for (u32 l = 0; l < 25; l++) for (u32 z = 0; z < 64; z++) learn(64 * outLane(v / 3200, l) + z);
    };
    for (u32 v = 0; v < known.size(); v++) missing[v / 3200] += !isOut(v) && !known[v];
    for (u32 e = 0; e < equations.size(); e++) if (open[e] == 1) work.push_back(e);
    while (work.size()) { u32 e = work.back(); work.pop_back(); for (u32 v : equations[e]) if (!known[v] && !isOut(v) && open[e] == 1) fixed++, learn(v); }
    left[0] = std::accumulate(missing.begin(), missing.end(), 0L); left[1] = equations.size() - fixed;
  }
};
static std::unique_ptr<TopKit> kit;
/// The groups of rows that fail, as the bits of Check's verdict.
static int verdict(const TopItem& x) {
  const TopType& T = x.T; const u32 f = T.s.f; std::vector<int> bit(T.P.nr(), 512);
  for (u32 c = 0; c < f; c++) { int o = c ? 2048 : 1; bit[T.rB - f + c] = o; bit[T.rB + c] = 4 * o; bit[T.rC + c] = 8 * o; bit[T.rD + c] = 16 * o; }
  if (!T.s.oneSlot) { bit[T.rG] = 32; for (int i = 0; i < 3; i++) bit[T.rF + i] = 1 << (16 + i); }
  bit[T.rE] = 2; bit[T.rH] = 64;
  for (int q = 0; q < T.s.t; q++) bit[T.rCol + q] = 128;
  int bad = 0;
  for (int b = 1; b < 1 << 19; b *= 2) {
    Vec nu(bit.size()); bool any = false;
    for (size_t j = 0; j < nu.size(); j++) if (bit[j] == b) nu[j] = F(rng(), rng()), any = true;
    if (any && !weighed(T.P, x, x.in, nu).zero()) bad |= b;
  }
  return bad;
}
extern "C" {
/// o gets the tests that fail, by the rows and by Check (its two tests of a column are one row, and so are roots and digests)
void test_verdicts(void* rec, const u8* body, size_t n, int* o) {
  int step, J; auto x = kit->item(rec, body, n, true, step, J); std::vector<State> all(2400);
  int c = kit->lib->calls(rec, body, n, all.data());
  o[0] = verdict(*x); o[1] = (c & ~(256 | 1024)) | (c & 256) / 2 | (c & 1024) / 2;
}
/// Milliseconds, least of ten runs: the verifier's record with its digest, words beside the last row, that row folded; the prover's record, all words
void test_times(void* rec, const u8* body, size_t n, double* o) {
  auto best = [](auto f) { double b = 1e9; for (int i = 0; i < 10; i++) { timespec s, e; clock_gettime(CLOCK_MONOTONIC, &s); f(); clock_gettime(CLOCK_MONOTONIC, &e);
    b = std::min(b, 1e3 * (e.tv_sec - s.tv_sec) + 1e-6 * (e.tv_nsec - s.tv_nsec)); } return b; };
  int step, J; auto x = kit->item(rec, nullptr, 0, false, step, J); Vec nu(x->T.P.nr(), F(3, 5)), E(x->T.P.ncall, F(7, 9)), U(3200); Words w;
  o[0] = best([&] { kit->item(rec, nullptr, 0, false, step, J); }); o[1] = best([&] { x->wordsBeside(nu.data(), w); });
  o[2] = best([&] { x->foldApart(nu.data(), E.data(), &U[0], &U[1600]); });
  o[3] = best([&] { kit->item(rec, body, n, true, step, J); }); o[4] = best([&] { x->words(nu.data(), w); });
}
/// (Bind): the column weights and LA, which come from the merge library, recomputed at sampled places from the hashed bytes alone. The number that differ.
int test_bind(void* rec, int samples) {
  int step, J, bad = 0; auto x = kit->item(rec, nullptr, 0, false, step, J); const nd_shape& s = x->T.s; const nd_record& r = x->r;
  size_t n; const u8* p = (const u8*)kit->lib->seeds(rec, &n); Bytes seeds(p, p + n); Vec W(4 * s.NL * s.t); kit->lib->columns(rec, (nd_k*)W.data());
  auto K = [](const nd_k a) { return TopItem::K(a); };
  auto lagrange = [](F y, int m) { Vec l(m); for (int i = 0; i < m; i++) { F a = 1, d = 1; for (int j = 0; j < m; j++) if (j != i) a *= y + wt(j), d *= wt(i) + wt(j); l[i] = a * inverse(d); } return l; };
  Vec LA = lagrange(K(r.r1), 64), LB = lagrange(K(r.r2), s.m2), slot = s.oneSlot ? Vec{1} : lagrange(K(r.r3), s.f);
  for (int a = 0; a < 64; a++) bad += LA[a] != K(r.LA[a]);
  int jc = (s.rho + 63) / 64, gps = s.m2 - 1;
  auto seed = [&](int row, int j) { u8 b[16] = {}; for (int i = 0; i < 2 * s.ps; i++) b[i] = seeds[64 * ((row * jc + j / 64) * 2 * s.ps + i) + j % 64]; return phi(F::load(b)); };
  Lin coordinates(invert(Xt(K(r.th), 1, 7).data()).data());   // on the basis X_i(th), i < 128
  while (samples--) {
    int q = rng() % s.t, j = rng() % (4 * s.NL), word = j / 4, main = word < 16 * s.cb, block = main ? word / 16 : word - 16 * s.cb, z = main ? j % 64 : 64 + j % 4;
    Vec X = Xt(wt(r.pos[q]), 1, 10); F pin, row;
    for (int i = 0; i < s.rho; i++) pin += X[i] * seed(block, i) * seed(s.cb + z, i);
    for (int ph = 0; ph < s.mu; ph++) if (int g = word * s.mu + ph; g < s.f * gps) for (int u = 0; u < 16; u++) {
      int c = g / gps, b = g % gps, a = 16 * (j % 4) + u; F y = LA[a] * LB[b] * slot[c];
      if (b >= 4 * s.G) y += ZE[64 * (b - 4 * s.G) + a] * LB[gps] * slot[c];
      y = coordinates(y);
      for (int i = 0; i < 128; i++) if (y.bit(i)) for (int e = 0; e < s.mu; e++) if (!(e & ph)) row += DUt[u] * X[i * s.mu + e];
    }
    bad += pin + ZE[64] * row != phi(W[4 * s.NL * q + j]);
  }
  return bad;
}
/// (EQ): the body read back from the calls (o, with its length), and what the rows on hashes leave once it is given (Pins).
long test_read(void* rec, const u8* body, size_t n, u8* o, long* left) {
  int step, J; auto x = kit->item(rec, body, n, true, step, J); const TopType& T = x->T; const nd_shape& s = T.s; const auto& in = x->in; u8* p = o;
  Pins pins(T.P);
  auto take = [&](u32 c, u32 l, bool chained) { u64 v = in[c][l] ^ (chained ? perm(in[c - 1])[l] : 0); memcpy(p, &v, 8); p += 8; pins.given(c, l); };
  auto string = [&](u32 c0, u32 B, u32 from, u32 to, bool chained) {
    for (u32 j = from / 8; j < to / 8; j++) { u32 b = j < 16 * B ? j / 16 : j - 16 * B; take(c0 + b, j < 16 * B ? j % 16 : 16, b || chained); } };
  auto sibling = [&](u32 c, bool right) { for (u32 l = 0; l < 8; l++) take(c, right ? l : 8 + l, false); };
  u64 opened = 0; for (int q = 0; q < s.t; q++) opened |= 1ULL << (x->r.pos[q] >> s.dep);
  for (int i = 0; i < 64; i++) if (!(opened >> i & 1)) string(s.c0[0], s.B[0], 64 * i, 64 * i + 64, false);
  for (int i = 1; i < 7; i++) string(s.c0[i], s.B[i], 0, s.L[i], true);
  string(s.c0[7], s.B[7], 0, 128 * s.za + 2 * T.NZ, true); if (s.mu > 1) string(s.c0[7], s.B[7], 128 * s.za + 3584, s.L[7], true);
  for (int q = 0; q < s.t; q++) string(q * s.cb, s.cb, 0, 8 * s.NL, false);
  for (int q = 0; q < s.t; q++) for (int d = 0; d < s.dep; d++) sibling(s.cp + q * s.dep + d, x->r.pos[q] >> d & 1);
  for (int i = 0; i < s.nr; i++) for (int e = 0; e < x->r.depth; e++) sibling(T.climbCall(i, e), x->r.place[i] >> e & 1);
  Words w; x->wordsBeside(nullptr, w); std::map<u32, u32> viewOfLate;
  for (auto& u : T.P.W.back().ps) viewOfLate[T.P.W[u.first].k] = u.second;
  for (u32 j = 0; j < T.rB - s.f; j++) {
    std::vector<u32> more;                   // the row's terms in the last row
    if (j >= T.rStratum && j < T.rStratum + 4 * s.t) {
      Vec nu(T.P.nr()), l(T.colAt); nu[j] = 1; x->lateWords(nu.data(), l.data());
      for (u32 k = 0; k < l.size(); k++) if (!l[k].zero()) need(l[k] == F(1)), more.push_back(viewOfLate.at(k));
    }
    pins.row(j, w[0], more);
  }
  pins.solve(left); left[1] -= 512 * s.nr; return p - o;
}
/// The same for a head, whose key, ports, column root, siblings and nonce are given. The tests are those on d1 and the names.
void test_head_pins(const jc* c, long* left) {
  int J; auto h = headItem(*c, false, J); const HeadType& T = headType(2, J); Pins pins(T.P); Words w; h->words(nullptr, w);
  for (u32 j = 0; j < 16 + T.portLanes; j++) if ((j < 4 || j >= 8) && (T.p || j < 24 || j >= 40)) pins.given(j / 17, j % 17);
  for (u32 e = 0; e < 3; e++) for (u32 l = 0; l < 8; l++) pins.given(T.climb + e, 8 - 8 * (T.g >> e & 1) + l);
  pins.given(T.climb + 2, 16, 32);
  for (u32 j = 0; j < T.P.rows.size(); j++) pins.row(j, w[0], {});
  pins.solve(left); left[1] -= 480 + 256 * T.ports().size();
}
/// Where element i of the third message lies in the body.
long test_third(void* rec, long i) { int step, J; const nd_shape& s = kit->item(rec, nullptr, 0, false, step, J)->T.s; return 64 * (64 - s.t) + s.L[1] + 16 * i; }
/// Where column q lies in the body.
long test_column(void* rec, size_t n, int q) {
  int step, J; auto x = kit->item(rec, nullptr, 0, false, step, J); const nd_shape& s = x->T.s;
  return q < s.t ? n - 64 * (s.nr * x->r.depth + s.t * s.dep) - 8 * s.NL * (s.t - q) : -1;
}
/// 0 if the folded weights of the last row equal the plain ones
int test_fold(void* rec) {
  int step, J; auto x = kit->item(rec, nullptr, 0, false, step, J); const TopType& T = x->T;
  Vec nu(T.P.nr()), E(T.P.ncall), U(3200), V(3200); for (auto& y : nu) y = F(rng(), rng()); for (auto& y : E) y = F(rng(), rng());
  Words w; x->words(nu.data(), w);
  for (auto& u : T.P.W.back().ps) {
    const Wire& v = T.P.W[u.second];
    for (int i = 0; i < 4; i++) if (u32 l = v.lanes[i]; l != NOL) for (int z = 0, b = 64 * (i / 2); z < 64; z++, b++)
      U[1600 * (l & 1) + 64 * (l / 2 % 25) + z] += w[1][T.P.W[u.first].k] * E[l / 50] * (v.map ? T.P.maps[v.map][b] : F::x(b));
  }
  x->foldApart(nu.data(), E.data(), &V[0], &V[1600]);
  return U != V;
}
void test_init(const char* dir, const u32* K, int n) { kit = std::make_unique<TopKit>(dir, std::vector<u32>(K, K + n), nullptr, nullptr); }
/// calls, wires, rows, fixed rows, products, late words, bytes and pivots by depth of a top type (J < 8) or a head type (J - 8)
void test_sizes(int step, int J, u64* o) {
  const Program& P = J < 8 ? kit->type(step, J).P : headType(2, J - 8).P; u64 n = 0; for (auto& q : P.W) n += q.ps.size();
  u64 v[] = {P.ncall, P.W.size(), P.rows.size(), P.fixed.size(), n, J < 8 ? kit->type(step, J).nlate : 0, P.bytes().size()}; memcpy(o, v, sizeof v);
  auto cover = Circuit(P).compile(false); for (int d = 0; d < 4; d++) o[7 + d] = cover[4 * d].size() / 4;
}
int test_head(const jc* c, long flip, int list) { int J; auto h = headItem(*c, true, J); return h ? holds(headType(2, J).P, *h, flip, list) : -1; }
int test_top(void* rec, const u8* body, size_t n, long flip, int list) {
  int step, J; auto x = kit->item(rec, body, n, true, step, J); return x ? holds(kit->type(step, J).P, *x, flip, list) : -1;
}
}
