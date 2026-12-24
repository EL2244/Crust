// program.h: the circuit files of item types, with their covers (File.lean, Row.lean, Load.lean).
#pragma once
#include "gf128.h"
namespace pv {
const u32 NOL = ~0u;
inline u64 num(const B& b, size_t o, int n) { u64 x = 0; if (o < b.size()) memcpy(&x, &b[o], min<size_t>(n, b.size() - o)); return x; }
inline F elem(const B& b, size_t o) { return F(num(b, o, 8), num(b, o + 8, 8)); }
typedef pair<u32, u32> Pair;
/// t = 0: a view; t = 1: kc + sum xs + sum c w + sum u v; else the public word with this key.
struct Wire { u32 t, map, key, src, ln[4], p0; F kc; vector<u32> xs; vector<pair<u32, F>> ls; vector<Pair> ps; };
struct FixedRow { u32 ln[6]; F c; };
/// A pivot with its products (number, factors swapped).
struct Pivot { u32 c; vector<pair<u32, bool>> ts; };
struct Mode { vector<u32> sums[5]; vector<Pivot> ents[5]; bool fold = false; };
/// Wire u is c times the wire to.
struct Alias { u32 to; F c; };
typedef array<V, 4> Words;
inline F word(const Words& w, u32 key) { const V& a = w[key % 4]; return key / 4 < a.size() ? a[key / 4] : ZERO; }

struct Program {
  u32 ncall, recl, emap, n, b, size;   // weights sit on wires 0 .. n - 1, the wire 1 at n, the fixed rows, and from b on the products
  vector<Wire> W; vector<u32> rows; vector<bool> one; vector<V> maps; vector<FixedRow> fixed; vector<Pair> pr;
  Mode thin, stacked; vector<Alias> plain;   // plain: the aliases when words are wires
  u32 nr() const { return rows.size() + fixed.size(); }

  /// Wires from fw on read the words of the second proof, numbered from fo; fw = NOL if there is none. covers(j) gives the bytes of cover table j.
  Program(const B& s, u32 fw, u32 fo, const function<B(int)>& covers) {
    static const int width[9] = {24, 56, 4, 4, 8, 8, 16, 16, 48}; size_t at[9], count[9], o = 24;
    for (int i = 0; i < 9; i++) { count[i] = min<u64>(num(s, o, 8), s.size()); at[i] = o + 8; o += 8 + width[i] * count[i]; }
    STOP_UNLESS(o == s.size());
    ncall = num(s, 0, 4); recl = num(s, 12, 4); emap = num(s, 20, 4); n = count[1]; W.resize(n);
    auto constant = [&](u32 i) { return elem(s, at[6] + 16 * size_t(i)); };
    for (u32 i = 0; i < n; i++) {
      Wire& q = W[i]; auto w = [&](int k) { return u32(num(s, at[1] + 56 * size_t(i) + 4 * k, 4)); };
      q.t = w(0) % 256; q.map = w(1); q.src = w(3); q.p0 = pr.size();
      for (int k = 0; k < 4; k++) q.ln[k] = w(4 + k);
      if (q.t > 1) { u32 k = w(2); if (i >= fw && (q.t == 2 || q.t == 4)) k = k < fo ? 0 : k - fo; q.key = 4 * k + 2 * (i >= fw) + (q.t == 5); }
      if (q.t != 1) continue;
      q.kc = constant(w(2));
      for (u32 j = w(8), e = j + w(9); j < e; j++) q.xs.push_back(num(s, at[2] + 4 * size_t(j), 4));
      for (u32 j = w(10), e = j + w(11); j < e; j++) q.ls.push_back({num(s, at[4] + 8 * size_t(j), 4), constant(num(s, at[4] + 8 * size_t(j) + 4, 4))});
      for (u32 j = w(12), e = j + w(13); j < e; j++) q.ps.push_back({num(s, at[5] + 8 * size_t(j), 4), num(s, at[5] + 8 * size_t(j) + 4, 4)});
      pr.insert(pr.end(), q.ps.begin(), q.ps.end());
      operands(q, [&](u32 x) { STOP_UNLESS(x < i); });
    }
    for (size_t j = 0; j < count[3]; j++) rows.push_back(num(s, at[3] + 4 * j, 4));
    for (size_t m = 0; m < count[7] / 128; m++) maps.push_back(words(&s[at[7] + 2048 * m], 128));
    if (maps.empty()) maps.resize(1);
    maps[0].clear(); for (int i = 0; i < 128; i++) maps[0].push_back(monomial(i));
    fixed.resize(count[8]);
    for (size_t j = 0; j < count[8]; j++) { for (int k = 0; k < 6; k++) fixed[j].ln[k] = num(s, at[8] + 48 * j + 4 * k, 4); fixed[j].c = elem(s, at[8] + 48 * j + 32); }
    b = n + 1 + fixed.size(); size = b + pr.size();
    auto lane = [&](u32 l) { STOP_UNLESS(l == NOL || l / 50 < ncall); };
    for (auto& q : W) if (!q.t) { STOP_UNLESS(q.map < maps.size()); for (u32 l : q.ln) lane(l); }
    for (auto& f : fixed) for (u32 l : f.ln) lane(l);
    for (u32 w : rows) STOP_UNLESS(w < n);
    for (u32 w : rows) {   // a row weighs 1 if all its terms are products with a word of kind 5
      const Wire& q = W[w]; bool x = q.t == 1 && q.kc.zero() && q.xs.empty() && q.ls.empty() && q.ps.size();
      for (auto u : q.ps) x &= W[u.first].t == 5 || W[u.second].t == 5;
      one.push_back(x);
    }
    thin = mode(false, covers); stacked = mode(true, [&](int j) { return covers(32 + j); }); plain = aliases(0);
  }
  template <class Fn> static void operands(const Wire& q, Fn f) { for (u32 x : q.xs) f(x); for (auto& u : q.ls) f(u.first); for (auto& u : q.ps) f(u.first), f(u.second); }

  /// With words given, a wire that reads no view is a constant: an alias of the wire 1.
  vector<Alias> aliases(const Words* w) const {
    vector<Alias> a(n);
    for (u32 i = 0; i < n; i++) {
      const Wire& q = W[i]; a[i] = {i, ONE};
      if (q.t != 1) { if (q.t && w) a[i] = {n, word(*w, q.key)}; continue; }
      bool constant = true; operands(q, [&](u32 x) { constant &= a[x].to == n; });
      if (constant) {
        F s = q.kc; Acc p;
        for (u32 x : q.xs) s += a[x].c;
        for (auto& u : q.ls) p.add(u.second, a[u.first].c);
        for (auto& u : q.ps) p.add(a[u.first].c, a[u.second].c);
        a[i] = {n, s + p.get()};
      } else if (q.kc.zero() && q.xs.empty() && q.ls.size() + q.ps.size() == 1) {
        if (q.ls.size()) a[i] = {a[q.ls[0].first].to, q.ls[0].second * a[q.ls[0].first].c};
        else { const Alias &x = a[q.ps[0].first], &y = a[q.ps[0].second]; if (x.to == n || y.to == n) a[i] = {x.to == n ? y.to : x.to, x.c * y.c}; }
      }
    }
    return a;
  }
 private:
  Mode mode(bool bat, const function<B(int)>& table) const {
    Mode m; vector<bool> reached(n), constant(n); vector<u32> depth(n);
    for (u32 w : rows) reached[w] = true;
    for (u32 i = n; i--;) if (reached[i]) operands(W[i], [&](u32 x) { reached[x] = true; });
    for (u32 i = 0; i < n; i++) {
      const Wire& q = W[i];
      if (!reached[i]) continue;
      if (q.t != 1) { constant[i] = q.t && !bat; continue; }
      bool any = false; u32 d = 0;
      operands(q, [&](u32 x) { if (!constant[x]) any = true, d = max(d, depth[x]); });
      if (!any) { constant[i] = true; continue; }
      for (auto u : q.ps) if (!constant[u.first] && !constant[u.second]) d = max({d, q.src, 1 + max(depth[u.first], depth[u.second])});
      depth[i] = d; if (d < 5) m.sums[d].push_back(i);
    }
    for (auto& s : m.sums) reverse(s.begin(), s.end());
    map<array<u32, 3>, vector<u32>> numbers;
    for (u32 w = 0; w < n; w++) for (u32 j = 0; j < W[w].ps.size(); j++) numbers[{w, W[w].ps[j].first, W[w].ps[j].second}].push_back(W[w].p0 + j);
    for (int d = 0; d < 4; d++) {
      B c = table(4 * d), o = table(4 * d + 1), q = table(4 * d + 2), t = table(4 * d + 3); size_t k = c.size() / 4, len = k, lo = 0;
      auto pos = [&](size_t j) { return q.empty() ? j : num(q, 4 * j, 4); };
      if (q.size()) { m.fold = true; len = emap; for (size_t j = 0; j < k; j++) len = max<size_t>(len, pos(j) + 1); }
      auto& E = m.ents[d + 1]; E.assign(min<size_t>(len, 1 << 22), Pivot{NOL, {}});
      for (size_t j = 0; j < k; j++) {
        Pivot e{u32(num(c, 4 * j, 4)), {}}; size_t hi = min<size_t>(num(o, 4 * j + 4, 4), t.size() / 12);
        for (size_t x = lo; x < hi; x++) {
          u32 w = num(t, 12 * x, 4), u = num(t, 12 * x + 4, 4), v = num(t, 12 * x + 8, 4);
          for (int swapped = 0; swapped < 2; swapped++) {
            auto f = numbers.find(swapped ? array<u32, 3>{w, v, u} : array<u32, 3>{w, u, v});
            if (f != numbers.end() && f->second.size()) { e.ts.push_back({f->second.back(), swapped}); f->second.pop_back(); break; }
          }
        }
        lo = max(lo, hi); if (pos(j) < E.size()) E[pos(j)] = e;
      }
    }
    return m;
  }
};
}
