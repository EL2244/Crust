// wide.h: the field of the folds, F or F' = F[Y]/(Y^2 + Y + c) with 2^256 elements, and sumcheck rounds on tables over it.
#pragma once
#include "code.h"
namespace block {
inline F traceOne() { for (int i = 0;; i++) { F s, a = F::x(i); for (int j = 0; j < 128; j++, a = square(a)) s += a; if (s == F(1)) return F::x(i); } }
inline const F CY = traceOne();

template <int D> struct X {   // D = 1: F; D = 2: F'
  F c[D];
  X() {}
  X(F a) { c[0] = a; }
  explicit X(const F* p) { for (int d = 0; d < D; d++) c[d] = p[d]; }
  friend X operator+(X a, X b) { for (int d = 0; d < D; d++) a.c[d] += b.c[d]; return a; }
  X& operator+=(X b) { return *this = *this + b; }
  friend X operator*(X a, X b) {
    if constexpr (D == 1) return a.c[0] * b.c[0];
    else { F m = a.c[0] * b.c[0]; X r; r.c[0] = m + CY * (a.c[1] * b.c[1]); r.c[1] = m + (a.c[0] + a.c[1]) * (b.c[0] + b.c[1]); return r; }
  }
  X times(F b) const { X r; for (int d = 0; d < D; d++) r.c[d] = c[d] * b; return r; }
  bool operator==(const X& b) const { for (int d = 0; d < D; d++) if (c[d] != b.c[d]) return false; return true; }
};
/// Four elements side by side, sums of their products, and products with a constant.
template <int D> struct X4 { F4 c[D]; friend X4 operator+(X4 a, X4 b) { for (int d = 0; d < D; d++) a.c[d] = add4(a.c[d], b.c[d]); return a; } };
template <int D> struct XSum {
  Sum4 s[2 * D - 1];
  void add(X4<D> a, X4<D> b) { s[0].add(a.c[0], b.c[0]); if constexpr (D == 2) s[1].add(a.c[1], b.c[1]), s[2].add(add4(a.c[0], a.c[1]), add4(b.c[0], b.c[1])); }
  X4<D> lanes() const { X4<D> r; r.c[0] = s[0].lanes(); if constexpr (D == 2) r.c[1] = add4(r.c[0], s[2].lanes()), r.c[0] = add4(r.c[0], mul4(spread4(CY), s[1].lanes())); return r; }
  X<D> total() const { X<D> r = s[0].total(); if constexpr (D == 2) r.c[1] = r.c[0] + s[2].total(), r.c[0] += CY * s[1].total(); return r; }
};
template <int D> struct XScale {
  F4 k[D * D];
  XScale(X<D> y) { k[0] = spread4(y.c[0]); if constexpr (D == 2) k[1] = spread4(CY * y.c[1]), k[2] = spread4(y.c[1]), k[3] = spread4(y.c[0] + y.c[1]); }
  X4<D> operator()(X4<D> a) const { X4<D> r; for (int d = 0; d < D; d++) { Sum4 s; for (int e = 0; e < D; e++) s.add(a.c[e], k[D * d + e]); r.c[d] = s.lanes(); } return r; }
};
/// A table, by coordinate. Room is kept for a multiple of 64 entries, which are 0 past the size.
template <int D> struct XVec {
  Buffer b[D]; size_t n = 0;
  XVec() {}
  explicit XVec(size_t n) : n(n) { for (auto& x : b) x = Buffer(16 * ((n + 63) & ~size_t(63))); }
  F* p(int d) const { return (F*)b[d].p; }
  X<D> get(size_t i) const { X<D> r; for (int d = 0; d < D; d++) r.c[d] = p(d)[i]; return r; }
  void set(size_t i, X<D> a) { for (int d = 0; d < D; d++) p(d)[i] = a.c[d]; }
  X4<D> get4(size_t i) const { X4<D> r; for (int d = 0; d < D; d++) r.c[d] = load4(p(d) + i); return r; }
  void set4(size_t i, X4<D> a) { for (int d = 0; d < D; d++) store4(p(d) + i, a.c[d]); }
  /// The even and the odd entries among i .. i + 7.
  void pairs(size_t i, X4<D>& e, X4<D>& o) const {
    for (int d = 0; d < D; d++) { F4 a = load4(p(d) + i), z = load4(p(d) + i + 4); e.c[d] = _mm512_shuffle_i64x2(a, z, 0x88); o.c[d] = _mm512_shuffle_i64x2(a, z, 0xdd); }
  }
  /// Puts y in the lowest variable.
  void fold(X<D> y) {
    XScale<D> k(y); size_t m = (n + 7) & ~size_t(7);
    for (size_t i = 0; i < m; i += 8) { X4<D> e, o; pairs(i, e, o); set4(i / 2, e + k(e + o)); }
    for (int d = 0; d < D; d++) memset((void*)(p(d) + m / 2), 0, 16 * std::min<size_t>(64, m / 2));
    n = (n + 1) / 2;
  }
};
template <int D> X<D> dot(const XVec<D>& a, const XVec<D>& b, size_t n) { XSum<D> s; for (size_t i = 0; i < n; i += 4) s.add(a.get4(i), b.get4(i)); return s.total(); }
/// Adds the coefficients of 1 and Z^2 of the sum round on the lowest variable.
template <int D> void sumRound(const XVec<D>& a, const XVec<D>& b, X<D>* h) {
  XSum<D> s, u;
  for (size_t i = 0; i < a.n; i += 8) { X4<D> ae, ao, be, bo; a.pairs(i, ae, ao); b.pairs(i, be, bo); s.add(ae, be); u.add(ae + ao, be + bo); }
  h[0] += s.total(); h[1] += u.total();
}
/// The first n entries of c times the product over b of q_b if bit b is set, and of 1 (eq false) or 1 + q_b (eq true) if not.
template <int D> XVec<D> tensor(const X<D>* q, int bits, X<D> c, bool eq, size_t n) {
  XVec<D> e(std::max<size_t>(n, 4)); int top = lg(n);
  if (eq) for (int b = top; b < bits; b++) c = c * (q[b] + F(1));
  e.set(0, c);
  for (int b = 0; b < top; b++) {
    size_t h = size_t(1) << b;
    if (h < 4) for (size_t i = 0; i < h; i++) { X<D> x = e.get(i), z = x * q[b]; e.set(h + i, z); if (eq) e.set(i, x + z); }
    else { XScale<D> k(q[b]); for (size_t i = 0; i < h; i += 4) { X4<D> x = e.get4(i), z = k(x); if (h + i < n) e.set4(h + i, z); if (eq) e.set4(i, x + z); } }
  }
  for (size_t i = n; i < ((n + 3) & ~size_t(3)); i++) e.set(i, X<D>());
  e.n = n; return e;
}
/// The values of sum g_I X_I at om(x), for the points x (sorted, distinct).
template <int D> void evaluate(const XVec<D>& g, const std::vector<u32>& x, std::vector<X<D>>& out) {
  int top = lg(g.n); XVec<D> s(size_t(2) << std::max(top, 3)); out.resize(x.size());
  for (size_t i = 0; i < g.n; i++) s.set(i, g.get(i));
  auto go = [&](auto& self, size_t at, size_t len, int b, size_t i0, size_t i1) -> void {   // len <= 2^b entries at at; the points share x >> b
    if (b == 0) { out[i0] = s.get(at); return; }
    size_t half = size_t(1) << (b - 1), to = at + 2 * half;
    for (size_t i = i0, j; i < i1; i = j) {
      for (j = i; j < i1 && x[j] >> (b - 1) == x[i] >> (b - 1);) j++;
      F w = om(x[i] >> (b - 1)); size_t u = 0; F4 k = spread4(w);
      if (half >= 4) for (; u < half; u += 4) { X4<D> a = s.get4(at + u); if (u + half < len) for (int d = 0; d < D; d++) a.c[d] = add4(a.c[d], mul4(load4(s.p(d) + at + half + u), k)); s.set4(to + u, a); }
      else for (; u < half; u++) s.set(to + u, s.get(at + u) + s.get(at + half + u).times(w));
      self(self, to, half, b - 1, i, j);
    }
  };
  for (size_t i = 0, j; i < x.size(); i = j) { for (j = i; j < x.size() && u64(x[j]) >> top == u64(x[i]) >> top;) j++; go(go, 0, g.n, top, i, j); }
}
}
