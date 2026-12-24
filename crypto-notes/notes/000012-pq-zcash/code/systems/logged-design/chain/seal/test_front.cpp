// test_front.cpp [records..] : steps 1 to 3 on small random programs. Prover and verifier must reach the same claim, and a flipped bit must part them.
// Then programs and covers with one number altered: a cover that is taken must still pass that test.
#include <cstdio>
#include <random>
#include "judged.h"
#include "front_prove.h"
using namespace seal;
static std::mt19937_64 rng(1);
static F rnd() { return F(rng(), rng()); }
/// Rows say that random sums and products of views and words equal a word of the record.
struct Toy { Program P; std::vector<u32> value; };
static Toy toy(u32 ncall, int depth, bool fold) {
  Toy t; Program& P = t.P; P.ncall = ncall; F im[128]; std::vector<u32> maps{0}, level[5]; u32 k = 0;
  for (int m = 0; m < 3; m++) { for (int i = 0; i < 128; i++) im[i] = m == 2 && i / 16 != 1 ? F() : rnd(); maps.push_back(P.map(im)); }
  auto lane = [&] { return u32(rng() % (50 * ncall)); };
  for (int i = 0; i < 60; i++) level[0].push_back(P.view(maps[rng() % 4], {lane(), lane()}, {lane()}));
  for (int i = 0; i < 20; i++) level[0].push_back(P.word(WORD, k++));
  for (int i = 0; i < 10; i++) level[0].push_back(P.sum(rnd(), {level[0][i], level[0][70]}, {{level[0][i + 9], rnd()}}));
  auto any = [&](int d) { auto& l = level[rng() % (d + 1)]; return l[rng() % l.size()]; };
  for (int d = 1; d <= depth; d++) for (int i = 0; i < 30; i++) {
    auto& l = level[d - 1]; u32 s = P.sum(0, {}, {{l[rng() % l.size()], rnd()}});
    level[d].push_back(P.sum(rnd(), {any(d - 1)}, {}, {{s, any(d - 1)}, {any(d - 1), any(d - 1)}}));
  }
  for (int i = 0; i < 12; i++) { u32 w = any(depth), c = P.word(WORD, k++); t.value.push_back(w); P.row(P.sum(0, {w, c})); }
  if (depth) {   // one row of late words: rows 12, 13 say that a view times 1 is a view
    std::vector<std::pair<u32, u32>> ps; u32 v = level[0][3];
    for (int i = 0; i < 2; i++) { u32 w = P.word(LATE, i); ps.push_back({v, w}); if (fold) P.places.push_back({w, u32(5 + 8 * i)}); }
    P.row(P.sum(0, {}, {}, ps)); P.emap = 64;
  }
  P.link({inLane(0, 1), inLane(1, 2)}, 0); P.link({inLane(0, 5)}, 77); P.link({inLane(1, 7), outLane(0, 3), inLane(0, 9)}, 0);
  return t;
}
struct Record : Item {
  Words w; std::vector<State> In;
  void words(const F* nu, Words& o) const override { o = w; o[1] = {nu[3], nu[3]}; }
  void calls(State* s) const override { std::copy(In.begin(), In.end(), s); }
  Digest digest(u64) const override { return {}; }
  Record(const Toy& t) {
    const Program& P = t.P; In.resize(P.ncall); for (auto& s : In) for (auto& x : s) x = rng();
    In[1][2] = In[0][1]; In[0][5] = 77; In[1][7] = perm(In[0])[3] ^ In[0][9];
    for (int i = 0; i < 32; i++) w[0].push_back(rnd());
    Vec X(P.W.size()); auto lane = [&](u32 l) { return l == NOL ? 0 : (l % 2 ? perm(In[l / 50]) : In[l / 50])[l / 2 % 25]; };
    for (size_t i = 0; i < X.size(); i++) {
      const Wire& q = P.W[i];
      if (q.t == VIEW) { F a(lane(q.lanes[0]) ^ lane(q.lanes[1]), lane(q.lanes[2]) ^ lane(q.lanes[3])); X[i] = q.map ? Lin(P.maps[q.map].data())(a) : a; }
      else if (q.t != SUM) X[i] = w[0][q.k];
      else { X[i] = q.kc; for (u32 y : q.xs) X[i] += X[y]; for (auto& y : q.ls) X[i] += y.second * X[y.first]; for (auto y : q.ps) X[i] += X[y.first] * X[y.second]; }
    }
    for (int i = 0; i < 12; i++) w[0][20 + i] = X[t.value[i]];
  }
};
int main(int argc, char** argv) {
  threads = 4; int fails = 0;
  std::vector<std::vector<int>> lists{{1, 0, 0, 0}, {2, 1, 0, 0}, {3, 0, 0, 0}, {5, 2, 7, 0}, {9, 4, 1, 40}, {0, 1, 0, 100}, {300, 20, 2, 300}, {1500, 3, 0, 9}};
  if (argc > 1) lists = {{atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4])}};
  Toy toys[4] = {toy(150, 4, true), toy(70, 3, true), toy(33, 2, false), toy(11, 0, false)};
  std::vector<std::unique_ptr<Circuit>> G;
  for (auto& t : toys) {
    Circuit c(t.P); Program p; p.read(t.P.bytes()); G.push_back(std::make_unique<Circuit>(p));
    for (int s = 0; s < 2; s++) G.back()->cover(s, c.compile(s).data());
  }
  auto trial = [&](const std::vector<int>& l, int fault, bool say) {
    std::vector<Class> cs; std::vector<std::unique_ptr<Record>> rs;
    for (int a = 0; a < 4; a++) if (l[a]) {
      cs.push_back({G[a].get(), nullptr, {}, a < 3});
      for (int i = 0; i < l[a]; i++) rs.push_back(std::make_unique<Record>(toys[a])), cs.back().items.push_back(rs.back().get());
    }
    Shape S = shapeAt(entryFor(laySites(cs))); std::vector<State> In(S.J, IDLE);
    if (fault) rs[rng() % rs.size()]->In[0][5] ^= 2;
    for (auto& c : cs) for (size_t i = 0; i < c.items.size(); i++) c.items[i]->calls(&In[c.site + i * c.stride()]);
    Writer w(Digest{}); timer = Clock(); bool holds; Front p = proveFront(w, cs, In.data(), S.J, lg(S.J), holds); Clock tp = timer; w.round(5, 1); Bytes b = w.finish();
    Reader r(Digest{}, b.data(), b.size()); Front v = verifyFront(r, cs, lg(S.J));
    bool same = p.v == v.v, weights = p.UB == v.UB && p.UF == v.UF && p.r == v.r; fails += same == fault || !weights || holds != same;
    if (!say) return;
    printf("records %d %d %d %d sites %u fault %d bytes %zu claim %s weights %s", l[0], l[1], l[2], l[3], S.J, fault, b.size(), same ? "same" : "differs", weights ? "same" : "differ");
    if (argc > 1) printf(" prover s: products %.3f sites %.3f", tp.t[PRODUCTS], tp.t[SITES]);
    puts("");
  };
  for (auto& l : lists) for (int fault = 0; fault < 2; fault++) trial(l, fault, true);
  if (argc > 1) return fails;
  auto runs = [](auto f) { return judged([&] { try { return f(); } catch (Refused&) { return false; } }); };
  auto alter = [](Bytes b, size_t at, int how) {   // the number at byte at: plus one, far too large, or left out
    u32 x; memcpy(&x, &b[at], 4); x = how ? 1 << 30 : x + 1; memcpy(&b[at], &x, 4);
    if (how == 2) b.erase(b.begin() + at, b.begin() + at + 4);
    return b;
  };
  int tried = 0, taken = 0; Bytes bytes = toys[0].P.bytes(); Program p; p.read(bytes); threads = 1;
  for (size_t at = 0; at < bytes.size(); at += at < 400 || at + 400 > bytes.size() ? 4 : 52) for (int how = 0; how < 3; how++) { Bytes b = alter(bytes, at, how); tried++; taken += runs([&] { Program q; return q.read(b) && Circuit(q).n; }); }
  for (int k = 0; k < 4; k++) {   // cut short, four bytes more, no map, a map and one image
    Program q = toys[3].P; if (k == 2) q.maps.clear();
    Bytes b = q.bytes(); size_t end = b.size() - 8 - 48 * q.fixed.size();
    if (k < 2) b.resize(k ? b.size() + 4 : 28);
    if (k == 3) ++*(u64*)&b[end - 2048 * q.maps.size() - 8], b.insert(b.begin() + end, 16, 0);
    b.shrink_to_fit(); printf("badly framed program taken %d\n", runs([&] { Program r; return r.read(b); }));
  }
  { Toy t = toy(9, 4, false); u32 w = t.P.product(t.P.W.size() - 1, 0); for (int i = 0; i < 4; i++) w = t.P.product(w, 0); t.P.row(w); printf("depth 5 taken %d\n", runs([&] { return Circuit(t.P).n > 0; })); }
  for (int k = 0; k < 2; k++) {   // a late word in a row that takes a weight, and in both factors of a product
    Toy t = toy(9, 1, false); u32 w = t.P.word(LATE, 0); t.P.row(k ? t.P.product(w, t.P.sum(1, {w})) : t.P.sum(1, {w})); printf("late word out of place taken %d\n", runs([&] { return Circuit(t.P).n > 0; }));
  }
  printf("altered programs %d, well formed %d\n", tried, taken);
  for (int s = 0; s < 2; s++) {
    auto files = Circuit(toys[0].P).compile(s); tried = taken = 0;
    auto test = [&](const std::vector<Bytes>& f) {
      auto c = std::make_unique<Circuit>(p); tried++; if (!runs([&] { c->cover(s, f.data()); return true; })) return;
      taken++; G[0].swap(c); for (int fault = 0; fault < 2; fault++) trial({1 + 2 * s, 0, 0, 0}, fault, false);
      G[0].swap(c);
    };
    for (int i = 0; i < 16; i++) for (size_t at = 0; at < files[i].size(); at += 4) for (int how = 0; how < 3; how++) { auto f = files; f[i] = alter(f[i], at, how); test(f); }
    for (int d = 0; d < 4; d++) {   // the last term left out; two depths exchanged; no ends; a pivot that is no wire
      auto f = files; f[4 * d + 3].resize(f[4 * d + 3].size() - 12); --*(u32*)&f[4 * d + 1][f[4 * d + 1].size() - 4]; test(f);
      f = files; for (int i = 0; i < 4; i++) f[4 * d + i].swap(f[4 * ((d + 1) % 4) + i]); test(f);
      f = files; f[4 * d + 1] = {}; test(f);
      f = files; f[4 * d].insert(f[4 * d].end(), {0, 0, 0, 64}); f[4 * d + 1].insert(f[4 * d + 1].end(), files[4 * d + 1].end() - 4, files[4 * d + 1].end()); f[4 * d + 2].clear(); test(f);
    }
    printf("altered covers, %s: %d, taken %d\n", s ? "stacked" : "thin", tried, taken);
  }
  printf("failures %d\n", fails); return fails > 0;
}
