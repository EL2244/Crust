// gf128.h: GF(2)[x]/(x^128 + x^7 + x^2 + x + 1) on PCLMULQDQ, tensor tables, linear maps, and transforms on the basis X_j.
#pragma once
#include <immintrin.h>
#include "../hashes.h"
#include "bases.h"
/// A fault in the circuit files ends the run.
#define STOP_UNLESS(c) do { if (!(c)) { fprintf(stderr, "circuit files: not %s\n", #c); exit(2); } } while (0)
/// Marks a test that picks a nonce or a coin, for mutants.py.
#define ADMITS(c) (c)
namespace pv {
struct F {
  __m128i v;
  F() : v(_mm_setzero_si128()) {}
  F(__m128i x) : v(x) {}
  explicit F(u64 lo, u64 hi = 0) : v(_mm_set_epi64x(hi, lo)) {}
  u64 lo() const { return v[0]; }
  u64 hi() const { return v[1]; }
  bool bit(int i) const { return u64(v[i >> 6]) >> (i & 63) & 1; }
  bool zero() const { return _mm_testz_si128(v, v); }
  static F at(const void* p) { return _mm_loadu_si128((const __m128i*)p); }
};
typedef vector<F> V;
static const F ZERO, ONE(1);
inline F monomial(int i) { return i < 64 ? F(1ull << i) : F(0, 1ull << (i - 64)); }
inline F operator+(F a, F b) { return _mm_xor_si128(a.v, b.v); }
inline F& operator+=(F& a, F b) { a.v = _mm_xor_si128(a.v, b.v); return a; }
inline bool operator==(F a, F b) { return (a + b).zero(); }
inline bool operator!=(F a, F b) { return !(a == b); }
/// A sum of products, reduced at the end.
struct Acc {
  __m128i l = _mm_setzero_si128(), m = l, h = l;
  void add(F a, F b) {
    l ^= _mm_clmulepi64_si128(a.v, b.v, 0x00); h ^= _mm_clmulepi64_si128(a.v, b.v, 0x11);
    m ^= _mm_clmulepi64_si128(a.v, b.v, 0x01) ^ _mm_clmulepi64_si128(a.v, b.v, 0x10);
  }
  F get() const {   // fold the high words down twice by x^128 = 0x87
    const __m128i p = _mm_cvtsi32_si128(0x87);
    __m128i mid = m ^ _mm_clmulepi64_si128(h, p, 0x01) ^ _mm_slli_si128(h, 8);   // words 1 and 2
    return l ^ _mm_slli_si128(mid, 8) ^ _mm_clmulepi64_si128(mid, p, 0x01);
  }
};
inline F operator*(F a, F b) { Acc s; s.add(a, b); return s.get(); }
inline F& operator*=(F& a, F b) { return a = a * b; }
/// Multiplication by a fixed t, with t x^64 at hand: one reduction step less.
struct By {
  F t, u;
  By() {}
  explicit By(F t) : t(t), u(t * F(0, 1)) {}
  F operator()(F a) const {
    __m128i m = _mm_clmulepi64_si128(a.v, t.v, 0x10) ^ _mm_clmulepi64_si128(a.v, u.v, 0x11);
    return _mm_clmulepi64_si128(a.v, t.v, 0x00) ^ _mm_clmulepi64_si128(a.v, u.v, 0x01) ^ _mm_slli_si128(m, 8) ^ _mm_clmulepi64_si128(m, _mm_cvtsi32_si128(0x87), 0x01);
  }
};
inline F sq(F a) { Acc s; s.l = _mm_clmulepi64_si128(a.v, a.v, 0); s.h = _mm_clmulepi64_si128(a.v, a.v, 0x11); return s.get(); }
inline F frob(F a, int n) { for (n %= 128; n > 0; n--) a = sq(a); return a; }
inline F inv(F a) {   // a^(2^128 - 2); a^(2^k - 1) for k = 1, 3, 7, .., 127 by doubling and adding one
  F t = a;
  for (int k = 1; k < 127; k = 2 * k + 1) t = sq(frob(t, k) * t) * a;
  return sq(t);
}
inline F pow(F a, u64 n) { F r = ONE; for (; n; n /= 2, a = sq(a)) if (n & 1) r *= a; return r; }
inline F dot(const F* a, const F* b, size_t n) {
  Acc s, t; size_t i = 0;
  for (; i + 1 < n; i += 2) s.add(a[i], b[i]), t.add(a[i + 1], b[i + 1]);
  if (i < n) s.add(a[i], b[i]);
  s.l ^= t.l; s.m ^= t.m; s.h ^= t.h; return s.get();
}
inline F total(const F* a, size_t n) { F s; while (n--) s += *a++; return s; }
/// Inverses of all entries, with 0 for 0.
inline V invAll(const V& a) {
  V p(a.size()); F c = ONE;
  for (size_t i = 0; i < a.size(); i++) { p[i] = c; if (!a[i].zero()) c *= a[i]; }
  c = inv(c);
  for (size_t i = a.size(); i--;) if (a[i].zero()) p[i] = ZERO; else { p[i] *= c; c *= a[i]; }
  return p;
}
inline int lg(u64 n) { int k = 0; while ((1ull << k) < n) k++; return k; }

/// The first n entries of c times the product of q_b over the bits b of the index.
inline void powerTable(const F* q, F c, size_t n, F* e) {
  if (n) e[0] = c;
  for (size_t h = 1; h < n; h *= 2, q++) { By y(*q); size_t m = min(h, n - h); for (size_t i = 0; i < m; i++) e[h + i] = y(e[i]); }
}
inline V pwt(const F* q, F c, int n) { V e(size_t(1) << n); powerTable(q, c, e.size(), e.data()); return e; }
/// c eq(q, i), i < 2^n
inline V eqt(const F* q, F c, int n) {
  V e(size_t(1) << n); e[0] = c;
  for (size_t h = 1; n--; h *= 2, q++) for (size_t i = 0; i < h; i++) { e[h + i] = e[i] * *q; e[i] += e[h + i]; }
  return e;
}
inline V tens(const F* p, const F* q, F c, int n) {
  V e(size_t(1) << n); e[0] = c;
  for (size_t h = 1; n--; h *= 2, p++, q++) for (size_t i = 0; i < h; i++) { e[h + i] = e[i] * *q; e[i] *= *p; }
  return e;
}
/// The sum of the first m <= 2^n entries of tens(p, q, 1, n).
inline F tensPrefix(const F* p, const F* q, int n, u64 m) {
  F low[64], s, c = ONE; low[0] = ONE;
  for (int b = 0; b < n; b++) low[b + 1] = low[b] * (p[b] + q[b]);
  if (m >> n) return low[n];
  for (int b = n; b--;) if (m >> b & 1) { s += c * p[b] * low[b]; c *= q[b]; } else c *= p[b];
  return s;
}
/// s^n(x) for s(x) = x^2 + x. X_j(x) is the product of s^b(x) over the bits b of j.
inline F sb(F x, int n) { while (n--) x = sq(x) + x; return x; }
inline void Xfill(F x, F c, size_t n, F* e) { F s[40]; for (int b = 0; (size_t(1) << b) < n; b++, x = sq(x) + x) s[b] = x; powerTable(s, c, n, e); }
inline V Xt(F x, F c, size_t n) { V e(n); Xfill(x, c, n, e.data()); return e; }

/// An F2-linear map, by tables on bytes.
struct Lin {
  F t[16][256];
  Lin() {}
  explicit Lin(const F* im) { set(im); }
  void set(const F* im) {
    for (int p = 0; p < 16; p++) { t[p][0] = ZERO; for (int b = 0; b < 8; b++) { F y = im[8 * p + b]; for (int i = 0; i < 1 << b; i++) t[p][(1 << b) + i] = t[p][i] + y; } }
  }
  F operator()(F a) const {
    u64 l = a.lo(), h = a.hi(); F r, s;
    for (int p = 0; p < 8; p++, l >>= 8, h >>= 8) r += t[p][l & 255], s += t[8 + p][h & 255];
    return r + s;
  }
};
/// The same on nibbles: cheaper to make, for maps that are used a few hundred times.
struct Lin4 {
  F t[32][16];
  explicit Lin4(const F* im) {
    for (int p = 0; p < 32; p++) { t[p][0] = ZERO; for (int b = 0; b < 4; b++) for (int i = 0; i < 1 << b; i++) t[p][(1 << b) + i] = t[p][i] + im[4 * p + b]; }
  }
  F operator()(F a) const {
    u64 l = a.lo(), h = a.hi(); F r, s;
    for (int p = 0; p < 16; p++, l >>= 4, h >>= 4) r += t[p][l & 15], s += t[16 + p][h & 15];
    return r + s;
  }
};
/// o_b = the coordinates of x^b on the basis c; false if c is no basis.
inline bool coordinates(const F* c, F* o) {
  __m256i a[128];
  for (int i = 0; i < 128; i++) a[i] = _mm256_set_m128i(monomial(i).v, c[i].v);
  for (int k = 0; k < 128; k++) {
    int p = k; while (p < 128 && !(u64(a[p][k >> 6]) >> (k & 63) & 1)) p++;
    if (p == 128) return false;
    __m256i x = a[p]; a[p] = a[k];
    for (int i = 0; i < 128; i++) a[i] ^= x & _mm256_set1_epi64x(-i64(u64(a[i][k >> 6]) >> (k & 63) & 1));
    a[k] = x;
  }
  for (int i = 0; i < 128; i++) o[i] = _mm256_extracti128_si256(a[i], 1);
  return true;
}
/// o_b = the sum of w_i over the i < n whose x_i has bit b set.
inline void byBits(const F* x, const F* w, size_t n, F* o) {
  static thread_local F t[32][16];
  memset((void*)t, 0, sizeof t);
  for (size_t i = 0; i < n; i++) { u64 l = x[i].lo(), h = x[i].hi(); F y = w[i]; for (int p = 0; p < 16; p++, l >>= 4, h >>= 4) t[p][l & 15] += y, t[16 + p][h & 15] += y; }
  for (int p = 0; p < 32; p++) for (int b = 0; b < 4; b++) { F s; for (int i = 0; i < 16; i++) if (i >> b & 1) s += t[p][i]; o[4 * p + b] = s; }
}
template <size_t n> V elements(const unsigned long long (&w)[n]) { V r; for (size_t i = 0; i < n; i += 2) r.push_back(F(w[i], w[i + 1])); return r; }
static const V CB = elements(CB_), TF = elements(TF_), DB = elements(DB_), THS = elements(THS_), IO = elements(IO_), ZE = elements(ZE_), ZI = elements(ZI_),
  WC = elements(WC_), DUa = elements(DUa_), DUt = elements(DUt_);
static const Lin iota(IO.data()), phi(ZE.data()), phiInv(ZI.data()), tf(TF.data());
inline F span(const V& c, u64 q) { F r; for (; q; q &= q - 1) r += c[__builtin_ctzll(q)]; return r; }
inline V spans(const F* c, int n) { V e(size_t(1) << n); for (size_t i = 1; i < e.size(); i++) e[i] = e[i & (i - 1)] + c[__builtin_ctzll(i)]; return e; }
static const V WT = spans(WC.data(), 16);   // the points of the wallet proofs
static const vector<By> BY = [] { vector<By> r; for (F x : WT) r.emplace_back(x); return r; }();
inline F om(u32 q) { return span(CB, q); }  // the points of block proofs
inline F sy(u32 n) { return phi.t[0][n & 255] + phi.t[1][n >> 8 & 255]; }
inline F KA(int i) { return ZE[16 * i]; }
inline Lin frobMap(int n) { F im[128]; for (int i = 0; i < 128; i++) im[i] = frob(monomial(i), n); return Lin(im); }
static const Lin frob32 = frobMap(32), frob64 = frobMap(64), frob96 = frobMap(96);
inline F frobBy32(F a, int i) { i &= 3; return i == 0 ? a : i == 1 ? frob32(a) : i == 2 ? frob64(a) : frob96(a); }
inline F trB(F a) { F b = a + frob64(a); return b + frob32(b); }
/// n words of 16 bytes
inline V words(const void* s, size_t n) { V w(n); memcpy((void*)w.data(), s, 16 * n); return w; }

/// From coefficients on X_j, j < 2^n, to values at WT[2^n c + i], in place; and back.
inline void fft(F* a, int n, u32 c, int stop = 0) {
  for (int k = n; k-- > stop;) { size_t h = size_t(1) << k;
    for (size_t s = 0; s < size_t(1) << n; s += 2 * h) {
      By t = BY[((size_t(c) << n) + s) >> k]; F *x = a + s, *y = x + h;
      if (t.t.zero()) for (size_t i = 0; i < h; i++) y[i] += x[i];
      else for (size_t i = 0; i < h; i++) { x[i] += t(y[i]); y[i] += x[i]; }
    } }
}
inline void ifft(F* a, int n, u32 c) {
  for (int k = 0; k < n; k++) { size_t h = size_t(1) << k;
    for (size_t s = 0; s < size_t(1) << n; s += 2 * h) {
      By t = BY[((size_t(c) << n) + s) >> k]; F *x = a + s, *y = x + h;
      if (t.t.zero()) for (size_t i = 0; i < h; i++) y[i] += x[i];
      else for (size_t i = 0; i < h; i++) { y[i] += x[i]; x[i] += t(y[i]); }
    } }
}
/// Lagrange weights on WT[0 .. n - 1].
struct Lagrange {
  V den;
  explicit Lagrange(int n) : den(n) {
    for (int i = 0; i < n; i++) { F p = ONE; for (int j = 0; j < n; j++) if (j != i) p *= WT[i] + WT[j]; den[i] = p; }
    den = invAll(den);
  }
  V at(F r) const {
    size_t n = den.size(); V o(n); F c = ONE;
    for (size_t i = 0; i < n; i++) { o[i] = c; c *= r + WT[i]; }
    c = ONE;
    for (size_t i = n; i--;) { o[i] *= c * den[i]; c *= r + WT[i]; }
    return o;
  }
};
/// The product of two polynomials with n = 2^k coefficients on powers, by Karatsuba; o has 2n entries, t room for 4n.
inline void polyMul(const F* a, const F* b, size_t n, F* o, F* t) {
  if (n <= 4) {
    for (size_t k = 0; k < 2 * n; k++) { Acc s; for (size_t i = k < n ? 0 : k - n + 1; i <= k && i < n; i++) s.add(a[i], b[k - i]); o[k] = s.get(); }
    return;
  }
  size_t h = n / 2; F *x = t, *y = t + h, *m = t + n;
  for (size_t i = 0; i < h; i++) x[i] = a[i] + a[h + i], y[i] = b[i] + b[h + i];
  polyMul(x, y, h, m, t + 2 * n); polyMul(a, b, h, o, t + 2 * n); polyMul(a + h, b + h, h, o + n, t + 2 * n);
  for (size_t i = 0; i < n; i++) m[i] += o[i] + o[n + i];
  for (size_t i = 0; i < n; i++) o[h + i] += m[i];
}
}
