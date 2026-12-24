// Arithmetic modulo a prime below 2^50 on eight values at once (AVX-512 IFMA), and negacyclic transforms.
#pragma once
#include <immintrin.h>
#include <cstdlib>
#include "keccak.h"
typedef __m512i V;
static inline V splat(u64 x) { return _mm512_set1_epi64(x); }
static inline V vadd(V a, V b) { return _mm512_add_epi64(a, b); }
static inline V vsub(V a, V b) { return _mm512_sub_epi64(a, b); }
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64

template <class T> struct Buf {  // zeroed and 64-byte aligned
  T* p = nullptr; size_t n = 0;
  Buf() {}
  explicit Buf(size_t k) : p((T*)aligned_alloc(64, (k * sizeof(T) + 63) / 64 * 64 + 64)), n(k) { zero(); }
  Buf(Buf&& o) : p(o.p), n(o.n) { o.p = nullptr; }
  Buf& operator=(Buf&& o) { free(p); p = o.p; n = o.n; o.p = nullptr; return *this; }
  ~Buf() { free(p); }
  void zero() { memset((void*)p, 0, n * sizeof(T)); }
  T& operator[](size_t i) const { return p[i]; }
};

struct Mod {
  u64 q, c52, c104;
  explicit Mod(u64 q_) : q(q_) { c52 = (u128(1) << 52) % q; c104 = mul(c52, c52); }
  u64 mul(u64 a, u64 b) const { return u128(a) * b % q; }
  u64 add(u64 a, u64 b) const { u64 s = a + b; return s >= q ? s - q : s; }
  u64 sub(u64 a, u64 b) const { return a >= b ? a - b : a + q - b; }
  u64 of(i128 x) const { i64 r = x % i128(q); return r < 0 ? r + q : r; }
  i64 center(u64 x) const { return x > q / 2 ? i64(x) - i64(q) : i64(x); }
  u64 pow(u64 a, u64 e) const { u64 r = 1; for (; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }
  u64 inv(u64 a) const { return pow(a, q - 2); }
  u64 root(u64 n) const {  // an element of order n, for n a prime or a power of two
    for (u64 g = 2;; g++) { u64 w = pow(g, (q - 1) / n); if (w != 1 && (n & 1 || pow(w, n / 2) == q - 1)) return w; }
  }
  u64 shoup(u64 w) const { return (u128(w) << 52) / q; }
  V mulc(V x, u64 w, u64 ws) const {  // x < 2^52 times the constant w; result below 2q
    V z = _mm512_setzero_si512(), h = HI(z, x, splat(ws));
    return _mm512_and_si512(vsub(LO(z, x, splat(w)), LO(z, h, splat(q))), splat((1ULL << 52) - 1));
  }
  V fold(V x, u64 m) const { return _mm512_min_epu64(x, vsub(x, splat(m))); }  // [0, 2m) -> [0, m)
  V lift(V x) const { return _mm512_mask_add_epi64(x, _mm512_movepi64_mask(x), x, splat(q)); }  // (-q, q) -> [0, q)
  V reduce(V lo, V hi) const {  // lo + 2^52 hi, sums of up to 4096 products
    V m = splat((1ULL << 52) - 1);
    hi = vadd(hi, _mm512_srli_epi64(lo, 52));
    V a = mulc(_mm512_and_si512(lo, m), 1, shoup1), b = mulc(_mm512_and_si512(hi, m), c52, shoup52);
    V c = mulc(_mm512_srli_epi64(hi, 52), c104, shoup104);
    return fold(fold(vadd(fold(vadd(a, b), 2 * q), c), 2 * q), q);
  }
  u64 shoup1 = 0, shoup52 = 0, shoup104 = 0;
  Mod& init() { shoup1 = shoup(1); shoup52 = shoup(c52); shoup104 = shoup(c104); return *this; }
};

// Evaluation at the roots of X^n + 1, for eight polynomials held lane by lane. Values stay in [0, q).
struct Ntt {
  const Mod& m; int n;
  std::vector<u64> w, ws, iw, iws; u64 ninv, ninvs;
  Ntt(const Mod& m_, int n_) : m(m_), n(n_), w(n), ws(n), iw(n), iws(n) {
    int lg = __builtin_ctz(n); u64 psi = m.root(2 * n), ipsi = m.inv(psi);
    for (int t = 0; t < n; t++) {
      int r = 0; for (int b = 0; b < lg; b++) r |= (t >> b & 1) << (lg - 1 - b);
      w[t] = m.pow(psi, r); ws[t] = m.shoup(w[t]); iw[t] = m.pow(ipsi, r); iws[t] = m.shoup(iw[t]);
    }
    ninv = m.inv(n); ninvs = m.shoup(ninv);
  }
  void fwd(V* a) const { fwd(a, n, 1); for (int i = 0; i < n; i++) a[i] = m.fold(m.fold(a[i], 2 * m.q), m.q); }
  void inv(V* a) const { inv(a, n, 1); for (int i = 0; i < n; i++) a[i] = m.fold(m.mulc(a[i], ninv, ninvs), m.q); }
 private:
  void fwd(V* a, int len, int t) const {  // entries below 4q
    int h = len / 2; V q2 = splat(2 * m.q);
    for (int k = 0; k < h; k++) {
      V x = m.fold(a[k], 2 * m.q), y = m.mulc(a[k + h], w[t], ws[t]);
      a[k] = vadd(x, y); a[k + h] = vsub(vadd(x, q2), y);
    }
    if (h > 1) fwd(a, h, 2 * t), fwd(a + h, h, 2 * t + 1);
  }
  void inv(V* a, int len, int t) const {  // entries below 2q
    int h = len / 2; V q2 = splat(2 * m.q);
    if (h > 1) inv(a, h, 2 * t), inv(a + h, h, 2 * t + 1);
    for (int k = 0; k < h; k++) {
      V x = a[k], y = a[k + h];
      a[k] = m.fold(vadd(x, y), 2 * m.q); a[k + h] = m.mulc(vsub(vadd(x, q2), y), iw[t], iws[t]);
    }
  }
};

// A uniform key of rows x cols ring elements, stored as values at the ring's s evaluation points.
struct Key {
  const Mod& m; int rows, cols, s; Buf<u64> k;  // [row][point][col]
  Key(const Mod& m_, int r, int c, int s_, Stream& g) : m(m_), rows(r), cols(c), s(s_), k(size_t(r) * c * s_) {
    for (size_t i = 0; i < k.n; i++) k[i] = g.below(m.q);
  }
  u64& at(int row, int col, int pt) const { return k[(size_t(row) * s + pt) * cols + col]; }
  // x: [col][point], y: [row][point], eight vectors lane by lane
  void apply(const V* x, V* y) const {
    Buf<V> t(size_t(cols) * s);
    for (int c = 0; c < cols; c++) for (int p = 0; p < s; p++) t[size_t(p) * cols + c] = x[size_t(c) * s + p];
    for (int p = 0; p < s; p++) {
      const V* xp = &t[size_t(p) * cols];
      int r = 0;
      for (; r + 2 <= rows; r += 2) {
        const u64 *k0 = &at(r, 0, p), *k1 = &at(r + 1, 0, p);
        V l0 = _mm512_setzero_si512(), h0 = l0, l1 = l0, h1 = l0;
        for (int c = 0; c < cols; c++) {
          V a = splat(k0[c]), b = splat(k1[c]);
          l0 = LO(l0, xp[c], a); h0 = HI(h0, xp[c], a); l1 = LO(l1, xp[c], b); h1 = HI(h1, xp[c], b);
        }
        y[size_t(r) * s + p] = m.reduce(l0, h0); y[size_t(r + 1) * s + p] = m.reduce(l1, h1);
      }
      if (r < rows) {
        V l = _mm512_setzero_si512(), h = l;
        for (int c = 0; c < cols; c++) { V a = splat(at(r, c, p)); l = LO(l, xp[c], a); h = HI(h, xp[c], a); }
        y[size_t(r) * s + p] = m.reduce(l, h);
      }
    }
  }
};
