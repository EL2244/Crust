// builder.h: writes programs. An Expr is a sum of a constant, multiples of wires and products of two wires. The
// builder tracks the depth of products as the loader will count it, where open values (those that the next verifier
// computes from exports) are free.
#pragma once
#include <algorithm>
#include <array>
#include <map>
#include <string>
#include "machine.h"

namespace wrap {
struct Expr {
  K k = 0;
  vector<std::pair<u32, K>> lin;
  vector<PT> prod;
  Expr() {}
  Expr(K c) : k(c) {}
  bool constant() const { return lin.empty() && prod.empty(); }
  bool zero() const { return constant() && !k; }
  bool wire() const { return !k && prod.empty() && lin.size() == 1 && lin[0].second == 1; }
};
typedef vector<Expr> Exprs;

struct Builder {
  Program g;
  vector<u8> depth, open, open_lane;
  vector<u32> committed;
  vector<const char *> names; // of the constraints
  std::map<K, u32> constants;
  std::map<vector<K>, u32> maps;
  std::map<std::pair<u32, int>, u32> composed;
  std::map<std::array<u32, 5>, u32> views;
  u32 at = 0, paid = 0; // bytes of the record read so far; hints that are not open
  bool half = false;
  static inline Builder *now;
  explicit Builder(u32 calls) : open_lane(50 * calls) {
    g.ncall = calls, g.nhint = 0, now = this;
    constant(0), map([](int i) { return K(1) << i; });
  }
  static u32 in(u32 slot, u32 l) { return 50 * slot + 2 * l; }
  static u32 out(u32 slot, u32 l) { return in(slot, l) + 1; }
  u32 constant(K c) {
    auto it = constants.insert({c, u32(g.kc.size())});
    if (it.second) g.kc.push_back(c);
    return it.first->second;
  }
  template <class F> u32 map(F f) {
    vector<K> m(128);
    for (int i = 0; i < 128; i++) m[i] = f(i);
    auto it = maps.insert({m, u32(g.mp.size() / 128)});
    if (it.second) g.mp.insert(g.mp.end(), m.begin(), m.end());
    return it.first->second;
  }
  Expr put(const Wire &w, int d, bool o) {
    g.w.push_back(w), depth.push_back(o ? 0 : d), open.push_back(o), committed.push_back(NOL);
    Expr e;
    return e.lin.push_back({u32(g.w.size() - 1), 1}), e;
  }
  u32 freeze(Expr &a) {
    if (a.wire()) return a.lin[0].first;
    Wire w = {1};
    w.k = constant(a.k), w.x0 = g.X.size(), w.l0 = g.L.size(), w.p0 = g.P.size();
    int d = 0;
    bool o = true;
    for (auto &[x, c] : a.lin) {
      if (c == 1)
        g.X.push_back(x), w.nx++;
      else
        g.L.push_back({x, constant(c)}), w.nl++;
      d = std::max<int>(d, depth[x]), o &= open[x];
    }
    for (auto &p : a.prod)
      g.P.push_back(p), w.np++, d = std::max(d, std::max(depth[p.u], depth[p.v]) + !(open[p.u] | open[p.v])), o &= open[p.u] & open[p.v];
    w.dep = d, a = put(w, d, o);
    return a.lin[0].first;
  }
  Expr view(u32 a, u32 b, u32 c, u32 d, u32 m) { // map m of (a + b) + x^64 (c + d)
    auto it = views.find({a, b, c, d, m});
    Expr e;
    if (it != views.end()) return e.lin.push_back({it->second, 1}), e;
    Wire w = {0};
    w.map = m, w.ln[0] = a, w.ln[1] = b, w.ln[2] = c, w.ln[3] = d;
    bool o = true;
    for (u32 p : w.ln) o &= p == NOL || open_lane[p];
    e = put(w, 0, o), views[{a, b, c, d, m}] = e.lin[0].first;
    return e;
  }
  Expr view(u32 lo, u32 hi = NOL, u32 m = 0) { return view(lo, NOL, hi, NOL, m); }
  void zero(Expr a, const char *name) {
    if (a.constant() && a.k) abort();
    if (!a.constant()) g.az.push_back(freeze(a)), names.push_back(name);
  }
  Expr hint(u32 source, int op) {
    u32 h = g.nhint++, p = in(g.ncall + h / 12, h % 12 * 2);
    Wire w = {3};
    w.op = op, w.src = source, w.ln[0] = p, w.ln[2] = p + 2, w.ln[1] = w.ln[3] = NOL;
    open_lane.resize(p + 50), open_lane[p] = open_lane[p + 2] = open[source], paid += !open[source];
    return put(w, 0, open[source]);
  }
  Expr commit(Expr a) { // a value held in lanes
    if (a.constant()) return a;
    u32 w = freeze(a);
    if (g.w[w].t % 3 == 0) return a;
    if (committed[w] == NOL) {
      Expr h = hint(w, 0);
      committed[w] = h.lin[0].first, h.lin.push_back({w, 1}), zero(h, "hint");
    }
    a.lin[0].first = committed[w];
    return a;
  }
  int depth_of(Expr &a) { return a.constant() ? 0 : depth[freeze(a)]; }
  Expr bounded(Expr a, int d) { return depth_of(a) > d ? commit(a) : a; }
  template <class F> Expr mapped(Expr a, int name, F f) { // the linear map f, which name identifies, applied to a
    if (a.constant()) return f(a.k);
    Wire w = g.w[freeze(a = commit(a))];
    auto it = composed.find({w.map, name});
    if (it == composed.end()) it = composed.insert({{w.map, name}, map([&](int i) { return f(g.mp[128 * w.map + i]); })}).first;
    if (std::all_of(&g.mp[128 * it->second], &g.mp[128 * it->second] + 128, [](K x) { return !x; })) return Expr();
    return view(w.ln[0], w.ln[1], w.ln[2], w.ln[3], it->second);
  }
  // phase 1
  void op(u32 t, u32 d, u32 a, u32 b, u64 c) { g.h.push_back({t, d, a, b, c}); }
  void tie(u32 d, u32 a, u32 b, u64 c) { // lane d = lane a + lane b + c
    op(1, d, a, b, c);
    if (half ^= 1)
      g.fx.push_back({{d, a, NOL, NOL, b, NOL}, {}, c});
    else {
      Fx &f = g.fx.back();
      f.ln[2] = d, f.ln[3] = a, f.ln[5] = b, f.c ^= K(c) << 64;
    }
  }
  void read(u32 d, int bytes, u64 c = 0, int free_bytes = 8) { // lane d = bytes of the record + c
    op(0, d, at, NOL, bytes), at += bytes;
    if (c) op(1, d, d, NOL, c);
    if (int n = std::min(bytes, free_bytes); n < 8) {
      Expr e = view(d, NOL, map([&](int i) { return i < 8 * n ? 0 : K(1) << i; }));
      e.k = c, zero(e, "filler");
    }
  }
};
static inline Expr &share(Expr &a) {
  if (a.lin.size() + 2 * a.prod.size() > 1) Builder::now->freeze(a);
  return a;
}
static inline Expr &operator^=(Expr &a, const Expr &b) {
  a.k ^= b.k, a.lin.insert(a.lin.end(), b.lin.begin(), b.lin.end()), a.prod.insert(a.prod.end(), b.prod.begin(), b.prod.end());
  return a;
}
static inline Expr operator^(Expr a, const Expr &b) { return a ^= b; }
static inline Expr operator*(Expr a, Expr b) {
  if (b.constant()) std::swap(a, b);
  if (a.constant()) {
    if (a.k < 2) return a.k ? b : Expr();
    share(b), b.k = mul(b.k, a.k);
    for (auto &t : b.lin) t.second = mul(t.second, a.k);
    return b;
  }
  Expr r;
  return r.prod.push_back({Builder::now->freeze(a), Builder::now->freeze(b)}), r;
}
static inline Expr inverse(Expr a) { // refuses 0
  if (a.constant()) return inv(a.k);
  Expr h = Builder::now->hint(Builder::now->freeze(a), 1);
  return Builder::now->zero(h * a ^ K(1), "inverse"), h;
}
static inline Expr quotient(Expr a, Expr b) { // a / b as one hint; b is known to be nonzero
  auto &B = *Builder::now;
  if (B.open[B.freeze(b)]) return a * inverse(b);
  Expr i = B.hint(B.freeze(b), 1), q = a * i;
  // the inverse is only a way to compute the hint: no constraint reads it
  B.paid--;
  Expr h = B.hint(B.freeze(q), 0);
  return B.zero(h * b ^ a, "quotient"), h;
}
static inline Expr frob(const Expr &a, int n) {
  n &= 127;
  return n ? Builder::now->mapped(a, n, [n](K x) { return frob(x, n); }) : a;
}
static inline Exprs outer(Exprs &low, Exprs &high, size_t n = ~size_t(0)) { // low varies fastest
  Exprs o;
  for (auto &h : high)
    for (auto &l : low)
      if (o.size() < n) o.push_back(share(l) * share(h)), share(o.back());
  return o;
}
static inline Expr inner(const Expr *a, const Expr *b, size_t n) {
  Expr s;
  for (size_t i = 0; i < n; i++) s ^= a[i] * b[i];
  return share(s);
}
static inline Expr product(Exprs f) { // balanced
  while (f.size() > 1) {
    Exprs g;
    for (size_t i = 0; i < f.size(); i += 2) g.push_back(i + 1 < f.size() ? f[i] * f[i + 1] : f[i]);
    f = g;
  }
  return f.empty() ? Expr(1) : share(f[0]);
}
} // namespace wrap
