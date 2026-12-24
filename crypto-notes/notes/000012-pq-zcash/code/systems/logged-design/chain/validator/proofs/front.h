// front.h: steps 1 to 3 of a block proof (Front.lean).
#pragma once
#include "back.h"
#include "program.h"
namespace pv {
/// The records of one item type in a list.
struct Class {
  const Program* G; size_t count;
  /// all words of record i, given the weights nu of the rows
  function<Words(size_t i, const V& nu)> words;
  /// for each record, the sum of weight times word
  function<V(const V& nu, const Words& weights)> fold;
  /// adds what thin record i leaves out of its words, when call j weighs em_j
  function<void(size_t i, const V& nu, const V& em, Front&)> rest;
  enum { FULL, HEAD, TOP } kind = FULL;
  u64 first = 0;
  bool stacked() const { return kind == FULL && count > 2; }
  bool shared() const { return stacked() || kind == HEAD; }   // heads have no products, so their records share weights as well
  u64 stride() const { return stacked() ? (G->ncall + 63) / 64 * 64 : G->ncall; }
};
/// Stacked classes take the first sites. It gives the number of sites.
inline u64 placeClasses(vector<Class>& l) {
  u64 c = 0;
  for (int thin = 0; thin < 2; thin++) for (auto& g : l) if (g.stacked() != thin) { g.first = c; c += g.count * g.stride(); }
  return c;
}
/// A stacked class or one thin record: weights, point, and the products taken at the current depth.
struct Unit {
  const Class& g; const Program& G; const Mode& mode; bool stacked; size_t index; u64 first; size_t count;
  V nu, o, r; vector<Alias> own; const vector<Alias>* al;
  vector<pair<u32, F>> taken; vector<u32> ends; size_t pivots = 0, off = 0;   // pivot j has the cofactors taken[ends[j - 1] .. ends[j])

  Unit(const Class& g, size_t i, V nu_, V r) : g(g), G(*g.G), mode(g.shared() ? G.stacked : G.thin), stacked(g.shared()), index(i), first(g.first + i * g.stride()),
      count(stacked ? g.count : 1), nu(move(nu_)), o(G.size), r(move(r)) {
    if (!stacked) { Words w = g.words(i, nu); own = G.aliases(&w); }
    size_t na = G.rows.size(); bind();
    for (size_t j = 0; j < na; j++) add(G.rows[j], G.one[j] ? ONE : nu[j]);
    for (size_t j = 0; j < G.fixed.size(); j++) o[G.n + 1 + j] += nu[na + j], o[G.n] += nu[na + j] * G.fixed[j].c;
  }
  void bind() { al = stacked ? &G.plain : &own; }
  void add(u32 u, F c) { const Alias& z = (*al)[u]; if (z.to == G.n) o[G.n] += c * z.c; else o[u] += c; }
  void expand(u32 w) {
    F c = o[w]; if (c.zero()) return;
    const Wire& q = G.W[w]; o[w] = ZERO; if (!q.kc.zero()) o[G.n] += c * q.kc;
    for (u32 x : q.xs) add(x, c);
    for (auto& u : q.ls) add(u.first, c * u.second);
    for (u32 j = 0; j < q.ps.size(); j++) {
      u32 u = q.ps[j].first, v = q.ps[j].second; const Alias &x = (*al)[u], &y = (*al)[v];
      if (x.to == G.n) add(v, c * x.c); else if (y.to == G.n) add(u, c * y.c); else o[G.b + q.p0 + j] += c;
    }
  }
  /// Expands the sums of depth d, takes their products, and runs the eq rounds.
  void down(Stream& s, int d, F& v) {
    for (u32 w : mode.sums[d]) expand(w);
    F k = o[G.n]; o[G.n] = ZERO; taken.clear(); ends.clear(); pivots = mode.ents[d].size();
    for (auto& e : mode.ents[d]) {
      for (auto z : e.ts) {
        Pair u = G.pr[z.first]; const Alias& x = (*al)[z.second ? u.second : u.first];
        if (x.to != e.c) continue;
        F& y = o[G.b + z.first]; taken.push_back({z.second ? u.first : u.second, x.c == ONE ? y : y * x.c}); y = ZERO;
      }
      ends.push_back(taken.size());
    }
    v += k * total(eqt(r.data(), ONE, r.size()).data(), count);
    if (pivots) for (F& x : r) x = eqRound(s, x, v, same);
  }
  void give(int d, const V& A, const V& Bw) {
    for (size_t j = 0, t = 0; j < pivots; j++) {
      u32 c = mode.ents[d][j].c; if (c < G.size) o[c] += A[off + j];
      for (F y = Bw[off + j]; t < ends[j]; t++) o[taken[t].first] += y * taken[t].second;
    }
  }
  bool isWord(u32 w) const { return stacked && w < G.n && G.W[w].t >= 2; }
  bool isView(u32 w) const { return w < G.n ? !G.W[w].t : G.n < w && w < G.b; }
  /// The weighted words of a stacked class.
  F publicPart() const {
    if (!stacked) return ZERO;
    Words a;
    for (u32 w = 0; w < G.n; w++) if (isWord(w) && !o[w].zero()) { u32 k = G.W[w].key; V& x = a[k % 4]; if (x.size() <= k / 4) x.resize(k / 4 + 1); x[k / 4] += o[w]; }
    return dot(eqt(r.data(), ONE, r.size()).data(), g.fold(nu, a).data(), count);
  }
  /// Adds the weights of the bits of In and Out; site x weighs lo[x mod 64] hi[x div 64].
  void form(const V& lo, const V& hi, Front& f) const {
    V em(G.ncall), T(100 * G.maps.size());
    if (g.kind == Class::HEAD) {
      V e = eqt(r.data(), ONE, r.size());
      for (size_t i = 0; i < count; i++) for (u64 m = 0, x = first + i * G.ncall; m < G.ncall; m++, x++) em[m] += e[i] * lo[x % 64] * hi[x / 64];
    } else if (stacked) {
      V e = eqt(r.data(), ONE, r.size()); u64 st = g.stride() / 64;
      for (u64 a = 0; a < st; a++) {
        Acc s; for (size_t i = 0; i < count; i++) s.add(e[i], hi[first / 64 + i * st + a]);
        F y = s.get(); for (u64 m = 64 * a; m < min<u64>(64 * a + 64, G.ncall); m++) em[m] = y * lo[m % 64];
      }
    } else for (u64 m = 0; m < G.ncall; m++) em[m] = lo[(first + m) % 64] * hi[(first + m) / 64];
    if (g.rest) g.rest(index, nu, em, f);
    auto put = [&](u32 base, u32 l, F c) { if (l != NOL) T[base + l % 50] += c * em[l / 50]; };
    for (u32 w = 0; w < G.n; w++) if (!G.W[w].t && !o[w].zero()) for (int k = 0; k < 4; k++) put(100 * G.W[w].map + 50 * (k / 2), G.W[w].ln[k], o[w]);
    for (u32 j = 0; j < G.fixed.size(); j++) for (int k = 0; k < 6; k++) put(k < 4 ? 50 * (k / 2) : 50 * (k - 4), G.fixed[j].ln[k], o[G.n + 1 + j]);
    for (size_t m = 0; m < 2 * G.maps.size(); m++) for (int q = 0; q < 50; q++) {
      F t = T[50 * m + q]; if (t.zero()) continue;
      const F* im = &G.maps[m / 2][64 * (m % 2)]; F* u = &(q % 2 ? f.UF : f.UB)[64 * (q / 2)];
      for (int z = 0; z < 64; z++) u[z] += t * im[z];
    }
  }
};
/// k cross rounds on length n and the closing: the weights on A and on B.
inline void cross(Stream& s, int k, size_t n, F& v, V& A, V& Bw) {
  vector<size_t> len{n}; V ys; F p = ONE;
  for (int i = 0; i < k; i++) {
    V m = s.send(2); F y = s.coin(7); if (y.zero()) y = ONE;
    v = m[0] + y * (v + y * m[1]); p *= y; ys.push_back(y); len.push_back((len.back() + 1) / 2);
  }
  size_t m = len.back(); V a = s.send(m), g = s.round(6, m); F i = inv(p);
  v = (v + dot(g.data(), a.data(), m)) * i; A.resize(n); Bw.resize(n);
  for (size_t j = 0; j < m; j++) A[j] = g[j] * i, Bw[j] = a[j] * i;
  while (k--) {
    size_t h = len[k + 1]; F y = ys[k];
    for (size_t j = h; j < len[k]; j++) A[j] = A[j - h] * y, Bw[j] = Bw[j - h];
    for (size_t j = 0; j < h; j++) Bw[j] *= y;
  }
}
inline void depth(Stream& s, int d, vector<Unit>& l, F& v) {
  for (auto& x : l) x.down(s, d, v);
  // Folded lists of pivots start at multiples of one power of two; the others follow.
  size_t S = 0, folded = 0, lastLen = 0;
  auto fold = [&](const Unit& x) { return d == 1 && x.mode.fold; };
  for (auto& x : l) if (fold(x)) S = max(S, size_t(1) << lg(x.pivots)), folded++, lastLen = x.pivots;
  size_t a = 0, b = (folded ? folded - 1 : 0) * S + lastLen;
  for (auto& x : l) if (fold(x)) x.off = a, a += S; else x.off = b, b += x.pivots;
  size_t n = S ? max(S, size_t(1) << lg(b)) : b; int k = 0;
  for (size_t m = n; m > (S ? 1 : 4); m = (m + 1) / 2) k++;
  if (!n) return;
  V A, Bw; cross(s, k, n, v, A, Bw);
  for (auto& x : l) x.give(d, A, Bw);
}
inline Front checkFront(Stream& s, const vector<Class>& gs, int L) {
  int RB = 0, GB_ = lg(gs.size()), IB = 0;
  for (auto& g : gs) RB = max(RB, lg(g.G->nr())), IB = max(IB, lg(g.count));
  REFUSE_UNLESS(RB + GB_ + IB <= 32);
  V co = s.round(10, RB + GB_ + IB), et = pwt(co.data() + RB, ONE, GB_); vector<Unit> l; size_t units = 0;
  for (auto& g : gs) units += g.shared() ? 1 : g.count;
  l.reserve(units);
  for (size_t a = 0; a < gs.size(); a++) {
    auto& g = gs[a]; V r(co.begin() + RB + GB_, co.begin() + RB + GB_ + lg(g.count));
    auto nu = [&](F c) { V x(g.G->nr()); powerTable(co.data(), c, x.size(), x.data()); return x; };
    if (g.shared()) { l.emplace_back(g, 0, nu(et[a]), r); continue; }
    V e = eqt(r.data(), ONE, r.size());
    for (size_t i = 0; i < g.count; i++) l.emplace_back(g, i, nu(et[a] * e[i]), V());
  }
  F v;
  for (int d = 4; d >= 0; d--) depth(s, d, l, v);
  for (auto& x : l) { for (u32 w = 0; w < x.G.size; w++) REFUSE_UNLESS(x.o[w].zero() || x.isWord(w) || x.isView(w)); v += x.publicPart(); }
  Front f; f.r = sumRounds(s, L, v); f.v = v; f.UB.resize(1600); f.UF.resize(1600);
  V lo = eqt(f.r.data(), ONE, 6), hi = eqt(f.r.data() + 6, ONE, L - 6);
  for (auto& x : l) x.form(lo, hi, f);
  return f;
}
}
