// front.h: steps 1 to 3 of the block proof (Front.lean). The weights are the same for prover and verifier, so one walk serves both.
#pragma once
#include <chrono>
#include "circuit.h"
namespace seal {
/// The records of one type in a list.
struct Class {
  const Circuit* G; const ItemType* type; std::vector<const Item*> items;
  bool stackable = false;
  u64 site = 0;   // the first site
  bool stacked() const { return stackable && items.size() > 2; }
  u64 stride() const { return stacked() ? (G->P.ncall + 63) / 64 * 64 : G->P.ncall; }
};
/// Stacked classes take the first sites. It gives the number of sites.
inline u64 laySites(std::vector<Class>& cs) {
  u64 s = 0;
  for (int stacked = 1; stacked >= 0; stacked--) for (auto& c : cs) if (c.stacked() == stacked) c.site = s, s += c.items.size() * c.stride();
  return s;
}
/// Wall-clock seconds by phase.
struct Clock {
  double t[8] = {}; std::chrono::steady_clock::time_point last = std::chrono::steady_clock::now();
  void lap(int i) { auto now = std::chrono::steady_clock::now(); t[i] += std::chrono::duration<double>(now - last).count(); last = now; }
};
enum Phase { RECORDS, SID, CALLS, FRONT, BACK, WORDS, PRODUCTS, SITES };
inline Clock timer;

/// A stacked class, one thin record, or a thin class without products, whose records then share their weights.
struct Unit {
  const Class* c; const Circuit& G; const Mode& m;
  bool shared;                      // words are wires
  size_t from, count;               // the records
  Vec nu, r, o, scalar;             // row weights, point, weights, the factors of aliases
  Vec cofactor;                     // by term, at the current depth
  size_t off = 0;
  std::vector<Words> words;         // thin: always; shared: the prover's
  F tensorC; Vec tensorY;           // the weights of folded places
  Unit(const Class& c, bool shared, size_t from, size_t count) : c(&c), G(*c.G), m(shared ? G.stacked : G.thin), shared(shared), from(from), count(count) {}
  u64 site(size_t i) const { return c->site + (from + i) * c->stride(); }
  const Item& item(size_t i) const { return *c->items[from + i]; }
  Vec eq() const { return eqt(r.data(), 1, r.size()); }

  void add(u32 u, F x) { if (m.target[u] == G.n) o[G.n] += x * scalar[u]; else o[u] += x; }
  void alias() {
    scalar.assign(G.n, 1);
    for (u32 w : m.scaled) {
      const Wire& q = G.P.W[w];
      if (q.t != SUM) { scalar[w] = G.word(words[0], w); continue; }
      F s = q.kc;
      for (u32 u : q.xs) s += scalar[u];
      for (auto& u : q.ls) s += u.second * scalar[u.first];
      for (auto u : q.ps) s += scalar[u.first] * scalar[u.second];
      scalar[w] = s;
    }
  }
  void start() {
    size_t rows = G.P.rows.size(); o.assign(G.size(), 0);
    for (size_t j = 0; j < rows; j++) add(G.P.rows[j], G.one[j] ? F(1) : nu[j]);
    for (size_t j = 0; j < G.P.fixed.size(); j++) o[G.n + 1 + j] = nu[rows + j], o[G.n] += nu[rows + j] * G.P.fixed[j].c;
  }
  void expand(u32 w) {
    F c = o[w]; if (c.zero()) return;
    const Wire& q = G.P.W[w]; o[w] = 0; bool unit = c == F(1);
    if (!q.kc.zero()) o[G.n] += c * q.kc;
    for (u32 u : q.xs) add(u, c);
    for (auto& u : q.ls) add(u.first, c * u.second);
    u32 z = G.b + G.first[w];
    for (auto u : q.ps) {
      if (m.target[u.first] == G.n) add(u.second, unit ? scalar[u.first] : c * scalar[u.first]);
      else if (m.target[u.second] == G.n) add(u.first, unit ? scalar[u.second] : c * scalar[u.second]);
      else o[z] += c;
      z++;
    }
  }
  /// Expands the sums of depth d and takes the products; the constant that leaves.
  F descend(int d) {
    for (u32 w : m.sums[d]) expand(w);
    F k = o[G.n]; o[G.n] = 0; auto& terms = m.terms[d]; cofactor.resize(terms.size());
    for (size_t i = 0; i < terms.size(); i++) {
      F& x = o[G.b + terms[i].product]; u32 s = terms[i].side;
      cofactor[i] = m.target[s] == s ? x : x * scalar[s]; x = 0;
    }
    return k;
  }
  void give(int d, const F* A, const F* B) {
    auto& E = m.entries[d];
    for (size_t j = 0; j < E.size(); j++) if (E[j].pivot != NOL) {
      o[E[j].pivot] += A[j];
      for (u32 t = E[j].from; t < E[j].to; t++) o[m.terms[d][t].other] += B[j] * cofactor[t];
    }
  }
  /// The weights of the features, once only views and words are left.
  Vec featureWeights() const { Vec t(G.features.size()); for (auto s : G.shares) t[s.second] += o[s.first]; return t; }
};

/// The first places of the units' entries, the length of the vectors and the number of cross rounds (places).
struct Places { size_t length; int rounds; bool folded; };
inline Places place(std::vector<Unit>& us, int d) {
  size_t S = 0, nf = 0, last = 0;
  auto folded = [&](const Unit& u) { return d == 1 && u.m.fold; };
  for (auto& u : us) if (folded(u)) last = u.m.entries[d].size(), S = std::max(S, size_t(1) << lg(last)), nf++;
  size_t a = 0, b = nf ? (nf - 1) * S + last : 0;
  for (auto& u : us) if (folded(u)) u.off = a, a += S; else u.off = b, b += u.m.entries[d].size();
  Places p{S ? std::max(S, size_t(1) << lg(b)) : b, 0, S > 0};
  for (size_t n = p.length; n > (S ? 1u : 4u); n = (n + 1) / 2) p.rounds++;
  std::vector<std::pair<size_t, size_t>> at;
  for (auto& u : us) if (size_t k = u.m.entries[d].size()) at.push_back({u.off, u.off + k});
  std::sort(at.begin(), at.end());
  for (size_t i = 0; i < at.size(); i++) need(at[i].second <= (i + 1 < at.size() ? at[i + 1].first : p.length));
  return p;
}

/// What differs between the two sides: where the messages come from.
struct Side {
  virtual ~Side() {}
  virtual Vec coins(int bits, int n) = 0;
  virtual void thinWords(Unit& u) { u.item(0).words(u.nu.data(), u.words[0]); }
  virtual void begin(std::vector<Unit>&) {}
  /// The eq rounds of a unit at depth d, after the constant k has left. It moves u.r and gives the new value.
  virtual F records(Unit& u, int d, F k, F v) = 0;
  /// The two words of a cross round on length n, after the coin y of the round before (if any); the words of the closing.
  virtual void beginCross(std::vector<Unit>&, int d, size_t n) {}
  virtual Vec crossWords(size_t n) = 0;
  virtual void crossCoin(size_t n, F y) {}
  virtual Vec closingWords(size_t n) = 0;
  virtual void endCross(Unit&, int d, const F* A, const F* B) {}
  virtual Front sites(std::vector<Unit>&, int l, F v) = 0;
};

inline Front runFront(Side& side, const std::vector<Class>& cs, int l) {
  int RB = 0, GB = lg(cs.size()), IB = 0;
  for (auto& c : cs) RB = std::max(RB, lg(c.G->P.nr())), IB = std::max(IB, lg(c.items.size()));
  Vec co = side.coins(10, RB + GB + IB), th = pwt(co.data(), 1, RB), et = pwt(co.data() + RB, 1, GB);
  std::vector<Unit> us;
  for (size_t a = 0; a < cs.size(); a++) {
    const Class& c = cs[a]; size_t n = c.items.size(), nr = c.G->P.nr(); Vec r(co.begin() + RB + GB, co.begin() + RB + GB + lg(n));
    auto weigh = [&](F s) { us.back().nu.resize(nr); scale(us.back().nu.data(), th.data(), s, nr); };
    if (c.stacked() || c.G->linear) { us.emplace_back(c, true, 0, n); us.back().r = r; weigh(et[a]); continue; }
    Vec e = eqt(r.data(), 1, r.size());
    for (size_t i = 0; i < n; i++) { us.emplace_back(c, false, i, 1); weigh(et[a] * e[i]); }
  }
  timer.lap(FRONT);
  parallel(us.size(), [&](size_t i) { Unit& u = us[i]; if (!u.shared) { u.words.resize(1); side.thinWords(u); } u.alias(); u.start(); });
  side.begin(us); timer.lap(WORDS);
  F v;
  for (int d = 4; d >= 0; d--) {
    Vec k(us.size()); parallel(us.size(), [&](size_t i) { k[i] = us[i].descend(d); });
    for (size_t i = 0; i < us.size(); i++) {
      Unit& u = us[i]; Vec e = u.eq(); F s; for (size_t j = 0; j < u.count; j++) s += e[j];
      v = side.records(u, d, k[i], v + k[i] * s);
    }
    Places p = place(us, d); if (!p.length) continue;
    side.beginCross(us, d, p.length);
    std::vector<size_t> len{p.length}; Vec y; F prod = 1;
    for (int i = 0; i < p.rounds; i++) {
      Vec m = side.crossWords(len[i]); F x = side.coins(7, 1)[0]; if (x.zero()) x = 1;
      side.crossCoin(len[i], x); v = m[0] + x * (v + x * m[1]); prod *= x; y.push_back(x); len.push_back((len[i] + 1) / 2);
    }
    size_t n = len.back(); Vec B = side.closingWords(n), A = side.coins(6, n); F inv = inverse(prod);
    v = (v + dot(A.data(), B.data(), n)) * inv; scale(A.data(), A.data(), inv, n); scale(B.data(), B.data(), inv, n);
    A.resize(p.length); B.resize(p.length);
    for (int i = p.rounds; i--;) {
      size_t h = len[i + 1], rest = len[i] - h;
      scale(A.data() + h, A.data(), y[i], rest); std::copy(B.begin(), B.begin() + rest, B.begin() + h); scale(B.data(), B.data(), y[i], h);
    }
    parallel(us.size(), [&](size_t i) {
      Unit& u = us[i]; u.give(d, A.data() + u.off, B.data() + u.off);
      if (d == 1 && u.m.fold) u.tensorC = A[u.off], u.tensorY.assign(y.rbegin(), y.rend());
    });
    for (auto& u : us) side.endCross(u, d, A.data() + u.off, B.data() + u.off);
  }
  timer.lap(PRODUCTS);
  Front f = side.sites(us, l, v); timer.lap(SITES); return f;
}

/// U[64 lane + z] += t times image z of the half, for the key (half, lane); lanes 2 i and 2 i + 1 are lane i of In and of Out.
inline void spreadKey(u32 key, F t, F* U) {
  const F* im = knownHalves[key / 50]->image; F* u = U + 64 * (key % 50); F4 k = spread4(t);
  for (int z = 0; z < 64; z += 4) store4(u + z, add4(load4(u + z), mul4(k, load4(im + z))));
}
inline void splitLanes(const F* U, Front& f) {
  f.UB.resize(1600); f.UF.resize(1600);
  for (int i = 0; i < 25; i++) std::copy(U + 128 * i, U + 128 * i + 64, &f.UB[64 * i]), std::copy(U + 128 * i + 64, U + 128 * i + 128, &f.UF[64 * i]);
}

/// The words' part of the claim.
inline F publicPart(const Unit& u) {
  Weights w; w.c = u.tensorC; w.y = u.tensorY;
  for (u32 x : u.G.words) { Vec& a = w.w[u.G.key(x)]; u32 k = u.G.P.W[x].k; if (a.size() <= k) a.resize(k + 1); a[k] += u.o[x]; }
  auto fold = u.c->type ? u.c->type->fold(u.nu.data(), w) : nullptr; Vec t(u.count), e = u.eq();
  parallel(u.count, [&](size_t i) {
    if (fold) { t[i] = (*fold)(u.item(i)); return; }
    Words a; u.item(i).words(u.nu.data(), a);
    for (int j = 0; j < 4; j++) t[i] += dot(w.w[j].data(), a[j].data(), std::min(w.w[j].size(), a[j].size()));
  });
  return dot(e.data(), t.data(), u.count);
}
/// The next value in an eq round on a bit with weight r, and in a sum round.
inline F afterEq(F v, F r, F m0, F m1, F x) { return v + r * (m0 + m1) + x * (m0 + x * m1); }
inline F afterSum(F v, F m0, F m1, F x) { return m0 + x * (v + m1 + x * m1); }

class Verifier : public Side {
  Reader& in;
  Vec coins(int bits, int n) override { return in.round(bits, n); }
  F records(Unit& u, int d, F, F v) override {
    if (u.m.entries[d].empty()) return v;
    for (F& r : u.r) { Vec m = in.words(2); F x = in.round(6, 1)[0]; v = afterEq(v, r, m[0], m[1], x); r = x; }
    return v;
  }
  void thinWords(Unit& u) override { u.item(0).wordsBeside(u.nu.data(), u.words[0]); }
  Vec crossWords(size_t) override { return in.words(2); }
  Vec closingWords(size_t n) override { return in.words(n); }
  Front sites(std::vector<Unit>& us, int l, F v) override {
    for (auto& u : us) if (u.shared) v += publicPart(u);
    timer.lap(WORDS);
    Front f;
    for (int i = 0; i < l; i++) { Vec m = in.words(2); F x = in.round(6, 1)[0]; v = afterSum(v, m[0], m[1], x); f.r.push_back(x); }
    f.v = v;
    Vec low = eqt(f.r.data(), 1, 6), high = eqt(f.r.data() + 6, 1, l - 6), T(50 * knownHalves.size()), UB(1600), UF(1600);
    for (auto& u : us) {
      u32 nc = u.G.P.ncall; Vec e = u.eq(), E(nc);
      if (u.c->stacked()) {
        Vec block((nc + 63) / 64);
        for (size_t i = 0; i < u.count; i++) for (size_t j = 0; j < block.size(); j++) block[j] += e[i] * high[u.site(i) / 64 + j];
        for (u32 m = 0; m < nc; m++) E[m] = block[m / 64] * low[m % 64];
      } else for (size_t i = 0; i < u.count; i++) {
        u64 s = u.site(i); F h;
        for (u32 m = 0; m < nc; m++, s++) { if (!m || s % 64 == 0) h = e[i] * high[s / 64]; E[m] += h * low[s % 64]; }
      }
      if (!u.shared && u.item(0).apart()) u.item(0).foldApart(u.nu.data(), E.data(), UB.data(), UF.data());
      Vec t = u.featureWeights(); auto& fs = u.G.features;
      for (size_t i = 0; i < fs.size();) {
        Sum4 s; u32 key = fs[i].key; F x[4];
        for (; i + 4 <= fs.size() && fs[i + 3].key == key; i += 4) { for (int j = 0; j < 4; j++) x[j] = E[fs[i + j].call]; s.add(load4(x), load4(&t[i])); }
        F r = s.total();
        for (; i < fs.size() && fs[i].key == key; i++) r += E[fs[i].call] * t[i];
        T[key] += r;
      }
    }
    Vec U(3200);
    for (u32 k = 0; k < T.size(); k++) if (!T[k].zero()) spreadKey(k, T[k], U.data());
    splitLanes(U.data(), f);
    for (int i = 0; i < 1600; i++) f.UB[i] += UB[i], f.UF[i] += UF[i];
    return f;
  }
 public:
  explicit Verifier(Reader& in) : in(in) {}
};
inline Front verifyFront(Reader& in, const std::vector<Class>& cs, int l) { Verifier v(in); return runFront(v, cs, l); }
}
