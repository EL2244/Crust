// circuit.h: a program with its covers, ready to run (Prog, Mode and modeOf in Front.lean and Load.lean), and the compiler of covers.
// Weights sit on the wires 0 .. n - 1, on the constant 1 at n, then on the fixed rows, then on the products.
#pragma once
#include <numeric>
#include "seal.h"
namespace seal {
/// One half of a map: 64 images. All circuits share one list of knownHalves. A half whose images are x^i or 0 is a mask.
struct Half {
  F image[64]; int shift = -1; u64 mask = 0;   // shift 0 or 1: a mask into the low or high word
  int bytes = 0, at[8]; F table[8][256];
  explicit Half(const F* im) {
    memcpy((void*)image, im, sizeof image);
    for (int s = 0; s < 2 && shift < 0; s++) {
      bool plain = true; mask = 0;
      for (int z = 0; z < 64; z++) if (im[z] == F::x(64 * s + z)) mask |= 1ULL << z; else plain &= im[z].zero();
      if (plain) shift = s;
    }
    for (int p = 0; p < 8; p++) {
      bool any = false; for (int b = 0; b < 8; b++) any |= !im[8 * p + b].zero();
      if (!any) continue;
      for (int b = 0; b < 8; b++) for (int i = 0; i < 1 << b; i++) table[bytes][(1 << b) + i] = table[bytes][i] + im[8 * p + b];
      at[bytes++] = 8 * p;
    }
  }
  F operator()(u64 x) const {
    if (shift >= 0) return shift ? F(0ULL, x & mask) : F(x & mask, 0ULL);
    F r; for (int i = 0; i < bytes; i++) r += table[i][u8(x >> at[i])]; return r;
  }
};
inline std::vector<std::unique_ptr<Half>> knownHalves;
inline u32 halfOf(const F* im) {
  for (u32 h = 0; h < knownHalves.size(); h++) if (!memcmp(knownHalves[h]->image, im, 1024)) return h;
  knownHalves.push_back(std::make_unique<Half>(im)); return knownHalves.size() - 1;
}

/// A term of a cover: the product, its factor on the pivot's side, and the other factor.
struct Term { u32 product, side, other; };
struct Entry { u32 pivot = NOL, from = 0, to = 0; };   // a hole has no pivot
/// The wires under the factors of one depth, renumbered: 0, constants (twice: as terms and as factors), words, views, sums.
struct Cone {
  struct View { u32 lanes[4]; const Half *low, *high; };
  struct Sum { u32 xs, ls, ps; F kc; };   // where its lists end
  std::vector<u32> constants, xs, ls, ps, pivot, other; std::vector<std::pair<u32, u32>> words;
  std::vector<View> views; std::vector<Sum> sums; Vec coefficients;
  size_t size() const { return 1 + 2 * constants.size() + words.size() + views.size() + sums.size(); }
};
struct Mode {
  std::vector<u32> target;        // wire u is a multiple of wire target[u]; n for a constant
  std::vector<u32> scaled;        // the wires in use with target[u] != u, rising
  std::vector<u32> sums[5];       // by depth, last first
  std::vector<Entry> entries[5]; std::vector<Term> terms[5];
  Cone cone[5];
  bool fold = false;
};
/// A view's share on one lane: the half of a map and the lane (key), at one call.
struct Feature { u32 call, key; };
inline u32 keyOf(u32 half, u32 lane) { return 50 * half + lane; }

struct Circuit {
  Program P; u32 n, b;
  std::vector<std::pair<u32, u32>> products; std::vector<u32> first;   // the products of wire w are numbered from first[w] on
  std::vector<u32> half;                                              // by map: low half, high half
  std::vector<bool> one; std::vector<u32> words;
  Mode thin, stacked;
  std::vector<Feature> features;                                      // sorted by key
  std::vector<std::pair<u32, u32>> shares;                            // (view or fixed row, feature)
  std::vector<u32> byCall, callStart;                                 // the features again, by call and then key
  bool linear = false;                                                // no products, even with words as wires
  size_t size() const { return b + products.size(); }
  u32 key(u32 w) const { return (w >= P.fw ? 2 : 0) + (P.W[w].t == LATE); }
  F word(const Words& a, u32 w) const { const Vec& v = a[key(w)]; u32 k = P.W[w].k; return k < v.size() ? v[k] : F(); }

  /// Takes a program whose word numbers are final. It throws Refused if the program is not well formed (Prog.wf).
  explicit Circuit(Program p) : P(std::move(p)), n(P.W.size()), b(n + 1 + P.fixed.size()) {
    std::vector<bool> free(n);
    for (u32 i = 0; i < n; i++) {
      const Wire& q = P.W[i]; bool f = q.t != LATE; first.push_back(products.size());
      auto op = [&](u32 u) { need(u < i); f = f && free[u]; };
      for (u32 u : q.xs) op(u);
      for (auto& u : q.ls) op(u.first);
      for (auto u : q.ps) op(u.first), op(u.second), products.push_back(u);
      free[i] = f; if (q.t > SUM) words.push_back(i);
    }
    for (size_t j = 0; j < P.rows.size(); j++) {
      u32 w = P.rows[j]; need(w < n); one.push_back(P.one(j));
      if (!one[j]) need(free[w]);
      else for (auto u : P.W[w].ps) need((P.W[u.first].t == LATE && free[u.second]) || (P.W[u.second].t == LATE && free[u.first]));
    }
    for (size_t m = 0; m < P.maps.size(); m++) {
      if (!m) for (int i = 0; i < 128; i++) P.maps[0][i] = F::x(i);
      half.push_back(halfOf(&P.maps[m][0])); half.push_back(halfOf(&P.maps[m][64]));
    }
    listFeatures(); shape(thin, false); shape(stacked, true);
    linear = true; for (int d = 1; d < 5; d++) linear &= stacked.sums[d].empty();
  }

  /// The 16 files of a cover: for each depth the pivots, where their terms end, their places, the terms.
  std::vector<Bytes> compile(bool stack) const {
    const Mode& m = stack ? stacked : thin; std::vector<Bytes> out;
    std::vector<u32> rank(n, 0), place(n, NOL);
    for (u32 w : P.pivots) if (m.target[w] < n) rank[m.target[w]] = 1;
    for (int d = 1; d < 5; d++) {
      bool fold = stack && d == 1 && !P.places.empty();
      std::vector<Edge> edges;
      for (u32 w : m.sums[d]) for (auto p : P.W[w].ps) if (m.target[p.first] < n && m.target[p.second] < n) edges.push_back({w, p.first, p.second});
      // Two tries: from the listed pivots, and from the first factors. The shorter cover is kept.
      std::vector<u32> r = rank, s(n);
      for (auto& e : edges) s[m.target[e.u]] = 1;
      if (fold) for (auto& x : P.places) r[x.first] = s[x.first] = 2, place[x.first] = x.second;
      auto a = choosePivots(m, edges, r), z = choosePivots(m, edges, s);
      auto& [c, ends, terms] = z[0].size() < a[0].size() ? z : a;
      std::vector<u32> q;
      if (fold) {
        std::vector<bool> used(1 << 22); for (auto& x : P.places) { need(!used.at(x.second)); used[x.second] = true; }
        u32 next = 0;
        for (u32 x : c) { if (place[x] == NOL) { while (used[next]) next++; used[next] = true; q.push_back(next); } else q.push_back(place[x]); }
      }
      for (auto* v : {&c, &ends, &q, &terms}) out.emplace_back((const u8*)v->data(), (const u8*)(v->data() + v->size()));
    }
    return out;
  }

  /// Reads the 16 files of a cover. It throws Refused unless the cover leaves weight on views and words only (Prog.clean).
  void cover(bool stack, const Bytes* file) {
    Mode& m = stack ? stacked : thin; std::vector<bool> taken(products.size());
    for (int d = 1; d < 5; d++, file += 4) {
      auto list = [&](int i) { std::vector<u32> v(file[i].size() / 4); if (v.size()) memcpy(v.data(), file[i].data(), 4 * v.size()); return v; };
      auto c = list(0), ends = list(1), q = list(2), t = list(3);
      need(ends.size() == c.size() + 1 && (q.empty() || q.size() == c.size()) && 3 * size_t(ends.back()) == t.size() && !ends[0]);
      size_t len = c.size();
      if (q.size()) { m.fold = true; len = P.emap; for (u32 x : q) len = std::max<size_t>(len, size_t(x) + 1); }
      need(len <= 1 << 22); m.entries[d].assign(len, Entry()); m.terms[d].clear();
      std::vector<std::vector<Term>> by(len);
      for (size_t j = 0; j < c.size(); j++) {
        u32 p = q.size() ? q[j] : j; need(c[j] < n && m.entries[d][p].pivot == NOL && ends[j] <= ends[j + 1] && ends[j + 1] <= ends.back()); m.entries[d][p].pivot = c[j];
        for (u32 e = ends[j]; e < ends[j + 1]; e++) {
          u32 w = t[3 * e], u = t[3 * e + 1], v = t[3 * e + 2], z = NOL; need(w < n && u < n && m.target[u] == c[j]);
          z = first[w] + seek(w, u, v, taken); taken[z] = true; by[p].push_back({z, u, v});
        }
      }
      for (size_t p = 0; p < len; p++) { m.entries[d][p].from = m.terms[d].size(); m.terms[d].insert(m.terms[d].end(), by[p].begin(), by[p].end()); m.entries[d][p].to = m.terms[d].size(); }
      std::vector<bool> in(n);
      for (auto& e : m.entries[d]) if (e.pivot != NOL) in[e.pivot] = true;
      for (auto& x : m.terms[d]) in[x.other] = true;
      for (u32 w = n; w--;) if (in[w] && m.target[w] < n) eachOperand(w, [&](u32 u) { in[u] = true; });
      m.cone[d] = coneOf(m, d, in);
    }
    index.clear(); clean(m, stack);
  }

 private:
  struct Edge { u32 w, u, v; };
  /// A vertex cover of the products: the pivots, where their terms end, the terms. Wires of rank 2 and then 1 come first.
  std::array<std::vector<u32>, 3> choosePivots(const Mode& m, const std::vector<Edge>& edges, const std::vector<u32>& r) const {
    std::vector<std::vector<u32>> at(n); std::vector<u32> degree(n); std::vector<bool> done(edges.size());
    for (u32 e = 0; e < edges.size(); e++) {
      u32 x = m.target[edges[e].u], y = m.target[edges[e].v];
      at[x].push_back(e), degree[x]++; if (y != x) at[y].push_back(e), degree[y]++;
    }
    std::vector<u32> c, ends{0}, terms, leaves;
    auto other = [&](u32 e, u32 x) { u32 y = m.target[edges[e].u]; return y == x ? m.target[edges[e].v] : y; };
    auto choose = [&](u32 x) {
      for (u32 e : at[x]) if (!done[e]) {
        done[e] = true; const Edge& g = edges[e]; bool left = m.target[g.u] == x; u32 y = other(e, x);
        terms.insert(terms.end(), {g.w, left ? g.u : g.v, left ? g.v : g.u});
        if (y != x && --degree[y] == 1) leaves.push_back(y);
      }
      degree[x] = 0; c.push_back(x); ends.push_back(terms.size() / 3);
    };
    for (u32 k = 2; k; k--) for (u32 x = 0; x < n; x++) if (r[x] == k && degree[x]) choose(x);
    // The rest: the neighbor of a wire with one product left, or else a wire with the most products left.
    for (u32 x = 0; x < n; x++) if (degree[x] == 1) leaves.push_back(x);
    std::vector<std::pair<u32, u32>> heap; for (u32 x = 0; x < n; x++) if (degree[x]) heap.push_back({degree[x], ~x});
    std::make_heap(heap.begin(), heap.end());
    while (!heap.empty()) {
      if (!leaves.empty()) {
        u32 x = leaves.back(); leaves.pop_back();
        if (degree[x] == 1) for (u32 e : at[x]) if (!done[e]) { choose(other(e, x)); break; }
        continue;
      }
      std::pop_heap(heap.begin(), heap.end()); auto [k, y] = heap.back(); heap.pop_back(); u32 x = ~y;
      if (degree[x] == k) choose(x); else if (degree[x]) heap.push_back({degree[x], y}), std::push_heap(heap.begin(), heap.end());
    }
    return {c, ends, terms};
  }
  std::map<std::array<u32, 3>, std::vector<u32>> index;
  template <class Fn> void eachOperand(u32 w, Fn f) const {
    const Wire& q = P.W[w];
    for (u32 u : q.xs) f(u);
    for (auto& u : q.ls) f(u.first);
    for (auto u : q.ps) f(u.first), f(u.second);
  }
  /// The number, within wire w, of a product of u and v that is not yet taken.
  u32 seek(u32 w, u32 u, u32 v, const std::vector<bool>& taken) {
    auto& ps = P.W[w].ps;
    if (ps.size() > 16) {
      if (!index.count({w, NOL, NOL})) { index[{w, NOL, NOL}]; for (u32 i = 0; i < ps.size(); i++) index[{w, std::min(ps[i].first, ps[i].second), std::max(ps[i].first, ps[i].second)}].push_back(i); }
      auto x = index.find({w, std::min(u, v), std::max(u, v)}); need(x != index.end());
      for (u32 i : x->second) if (!taken[first[w] + i]) return i;
    } else for (u32 i = 0; i < ps.size(); i++) if (!taken[first[w] + i] && (ps[i] == std::make_pair(u, v) || ps[i] == std::make_pair(v, u))) return i;
    throw Refused();
  }
  Cone coneOf(const Mode& m, int d, const std::vector<bool>& in) const {
    Cone c; std::vector<u32> at(n), words, views, sums;
    for (u32 w = 0; w < n; w++) if (in[w]) (m.target[w] == n ? c.constants : P.W[w].t == VIEW ? views : P.W[w].t == SUM ? sums : words).push_back(w);
    std::stable_sort(views.begin(), views.end(), [&](u32 x, u32 y) { return P.W[x].map < P.W[y].map; });
    u32 next = 1, k = c.constants.size();
    for (u32 w : c.constants) at[w] = next++;
    next += k;
    for (auto* l : {&words, &views, &sums}) for (u32 w : *l) at[w] = next++;
    for (u32 w : words) c.words.push_back({key(w), P.W[w].k});
    for (u32 w : views) {
      const Wire& q = P.W[w]; Cone::View v{{}, knownHalves[half[2 * q.map]].get(), knownHalves[half[2 * q.map + 1]].get()};
      for (int i = 0; i < 4; i++) v.lanes[i] = std::min(q.lanes[i], 50 * P.ncall);   // lane 50 ncall is zero
      c.views.push_back(v);
    }
    for (u32 w : sums) {
      const Wire& q = P.W[w];
      for (u32 u : q.xs) c.xs.push_back(at[u]);
      for (auto& u : q.ls) c.ls.push_back(at[u.first]), c.coefficients.push_back(u.second);
      for (auto [u, v] : q.ps) { if (m.target[u] == n) std::swap(u, v); c.ps.push_back(at[u]); c.ps.push_back(at[v] + (m.target[v] == n ? k : 0)); }
      c.sums.push_back({u32(c.xs.size()), u32(c.ls.size()), u32(c.ps.size()), q.kc});
    }
    for (auto& e : m.entries[d]) c.pivot.push_back(e.pivot == NOL ? 0 : at[e.pivot]);
    for (auto& t : m.terms[d]) c.other.push_back(at[t.other]);
    return c;
  }
  void listFeatures() {
    std::vector<std::array<u32, 3>> all;   // key, call, wire
    auto share = [&](u32 w, u32 h, u32 lane) { if (lane == NOL) return; need(lane / 50 < P.ncall); if (knownHalves[h]->bytes) all.push_back({keyOf(h, lane % 50), lane / 50, w}); };
    for (u32 w = 0; w < n; w++) if (P.W[w].t == VIEW) for (int i = 0; i < 4; i++) share(w, half[2 * P.W[w].map + i / 2], P.W[w].lanes[i]);
    for (u32 j = 0; j < P.fixed.size(); j++) for (int i = 0; i < 6; i++) share(n + 1 + j, half[i < 4 ? i / 2 : i - 4], P.fixed[j].lanes[i]);
    std::sort(all.begin(), all.end());
    for (auto& x : all) {
      if (features.empty() || features.back().key != x[0] || features.back().call != x[1]) features.push_back({x[1], x[0]});
      shares.push_back({x[2], u32(features.size() - 1)});
    }
    byCall.resize(features.size()); std::iota(byCall.begin(), byCall.end(), 0);
    std::stable_sort(byCall.begin(), byCall.end(), [&](u32 x, u32 y) { return features[x].call < features[y].call; });
    callStart.assign(P.ncall + 1, 0);
    for (auto& f : features) callStart[f.call + 1]++;
    for (u32 c = 0; c < P.ncall; c++) callStart[c + 1] += callStart[c];
  }
  /// Aliases (Prog.alias) and depths (modeOf).
  void shape(Mode& m, bool stack) {
    m.target.resize(n);
    for (u32 i = 0; i < n; i++) {
      const Wire& q = P.W[i]; u32& t = m.target[i]; t = i;
      if (q.t != SUM) { if (q.t != VIEW && !stack) t = n; continue; }
      bool constant = true; eachOperand(i, [&](u32 u) { constant &= m.target[u] == n; });
      if (constant) t = n;
      else if (!q.kc.zero() || q.xs.size() || q.ls.size() + q.ps.size() != 1) continue;
      else if (q.ls.size()) t = m.target[q.ls[0].first];
      else if (m.target[q.ps[0].first] == n) t = m.target[q.ps[0].second];
      else if (m.target[q.ps[0].second] == n) t = m.target[q.ps[0].first];
    }
    std::vector<bool> used(n); std::vector<u32> depth(n);
    for (u32 w : P.rows) used[w] = true;
    for (u32 w = n; w--;) if (used[w]) eachOperand(w, [&](u32 u) { used[u] = true; });
    for (u32 i = 0; i < n; i++) {
      if (!used[i]) continue;
      if (m.target[i] != i) m.scaled.push_back(i);
      const Wire& q = P.W[i]; if (q.t != SUM || m.target[i] == n) continue;
      u32 d = 0; eachOperand(i, [&](u32 u) { d = std::max(d, depth[u]); });
      for (auto u : q.ps) if (m.target[u.first] < n && m.target[u.second] < n) d = std::max({d, q.src, 1 + std::max(depth[u.first], depth[u.second])});
      need(d < 5); depth[i] = d; m.sums[d].push_back(i);
    }
    for (auto& s : m.sums) std::reverse(s.begin(), s.end());
  }
  void clean(const Mode& m, bool stack) const {
    std::vector<bool> s(size());
    auto add = [&](u32 u) { if (m.target[u] < n) s[u] = true; };
    for (u32 w : P.rows) add(w);
    for (int d = 4; d >= 0; d--) {
      for (u32 w : m.sums[d]) {
        const Wire& q = P.W[w]; s[w] = false;
        for (u32 u : q.xs) add(u);
        for (auto& u : q.ls) add(u.first);
        for (u32 i = 0; i < q.ps.size(); i++) { auto u = q.ps[i]; if (m.target[u.first] == n) add(u.second); else if (m.target[u.second] == n) add(u.first); else s[b + first[w] + i] = true; }
      }
      for (auto& t : m.terms[d]) s[b + t.product] = false;
      for (auto& t : m.terms[d]) s[t.other] = true;
      for (auto& e : m.entries[d]) if (e.pivot != NOL) s[e.pivot] = true;
    }
    for (size_t w = 0; w < s.size(); w++) need(!s[w] || (w < n && (P.W[w].t == VIEW || (stack && P.W[w].t > SUM))));
  }
};
}
