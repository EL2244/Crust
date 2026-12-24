// The prime field F_p, its extension K = F_p[t]/(t^4 - 2), and both on eight lanes.
#pragma once
#include <immintrin.h>
#include <array>
#include <cstdint>
#include <vector>

namespace fold {

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;

constexpr u64 P = 67694954581ULL;  // 5 modulo 8, just under 2^36
constexpr int D = 64;              // degree of the ring

// Reduces any x below 2^100.
inline u64 reduce(u128 x) {
  constexpr u64 two64 = (u64)(((u128)1 << 64) % P);
  u128 t = (u128)(u64)(x >> 64) * two64 + (u64)x;
  return ((u64)t % P + (u64)(t >> 64) * two64) % P;
}
inline u64 add(u64 a, u64 b) { return a + b >= P ? a + b - P : a + b; }
inline u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }
inline u64 neg(u64 a) { return a ? P - a : 0; }
inline u64 mul(u64 a, u64 b) { return reduce((u128)a * b); }
inline u64 from_int(i64 a) { return (u64)((a % (i64)P + (i64)P) % (i64)P); }
inline i64 centered(u64 a) { return a > P / 2 ? (i64)a - (i64)P : (i64)a; }
inline u64 power(u64 a, u64 e) {
  u64 r = 1;
  for (; e; e >>= 1, a = mul(a, a))
    if (e & 1) r = mul(r, a);
  return r;
}
inline u64 inverse(u64 a) { return power(a, P - 2); }

// An element of K. Since 2 is not a square modulo p and p is 1 modulo 4, t^4 - 2 is irreducible.
struct K {
  u64 c[4] = {0, 0, 0, 0};
  K() = default;
  explicit K(u64 a) { c[0] = a; }
  bool operator==(const K &o) const {
    return c[0] == o.c[0] && c[1] == o.c[1] && c[2] == o.c[2] && c[3] == o.c[3];
  }
};
inline K operator+(K a, const K &b) {
  for (int i = 0; i < 4; i++) a.c[i] = add(a.c[i], b.c[i]);
  return a;
}
inline K operator-(K a, const K &b) {
  for (int i = 0; i < 4; i++) a.c[i] = sub(a.c[i], b.c[i]);
  return a;
}
inline K operator*(K a, u64 s) {
  for (int i = 0; i < 4; i++) a.c[i] = mul(a.c[i], s);
  return a;
}
inline K &operator+=(K &a, const K &b) { return a = a + b; }
inline K &operator-=(K &a, const K &b) { return a = a - b; }

// A sum of products in K, reduced once at the end. It holds up to 2^24 products.
struct KSum {
  u128 c[4] = {0, 0, 0, 0};
  void add(const K &a, u64 s) {
    for (int i = 0; i < 4; i++) c[i] += (u128)a.c[i] * s;
  }
  void add(const K &a, const K &b) {
    const u64 *x = a.c, *y = b.c;
    u64 d1 = 2 * y[1], d2 = 2 * y[2], d3 = 2 * y[3];
    c[0] += (u128)x[0] * y[0] + (u128)x[1] * d3 + (u128)x[2] * d2 + (u128)x[3] * d1;
    c[1] += (u128)x[0] * y[1] + (u128)x[1] * y[0] + (u128)x[2] * d3 + (u128)x[3] * d2;
    c[2] += (u128)x[0] * y[2] + (u128)x[1] * y[1] + (u128)x[2] * y[0] + (u128)x[3] * d3;
    c[3] += (u128)x[0] * y[3] + (u128)x[1] * y[2] + (u128)x[2] * y[1] + (u128)x[3] * y[0];
  }
  K get() const {
    K r;
    for (int i = 0; i < 4; i++) r.c[i] = reduce(c[i]);
    return r;
  }
};
inline K operator*(const K &a, const K &b) {
  KSum s;
  s.add(a, b);
  return s.get();
}
inline K power(K a, int e) {
  K r(1);
  for (; e; e >>= 1, a = a * a)
    if (e & 1) r = r * a;
  return r;
}
// a(t) a(-t) lies in F_p[t^2], and the same step again lands in F_p.
inline K inverse(const K &a) {
  K a1 = a;
  a1.c[1] = neg(a.c[1]), a1.c[3] = neg(a.c[3]);
  K b = a * a1, b1 = b;
  b1.c[2] = neg(b.c[2]);
  return a1 * b1 * inverse((b * b1).c[0]);
}

// The Lagrange basis of the nodes 0, ..., n-1, at any point x of K.
inline std::vector<u64> lagrange_denominators(int n) {
  std::vector<u64> f(n, 1), d(n);
  for (int i = 1; i < n; i++) f[i] = mul(f[i - 1], i);
  for (int i = 0; i < n; i++) {
    u64 v = inverse(mul(f[i], f[n - 1 - i]));
    d[i] = (n - 1 - i) & 1 ? neg(v) : v;
  }
  return d;
}
inline std::vector<K> lagrange(const std::vector<u64> &den, const K &x) {
  int n = den.size();
  std::vector<K> r(n);
  K run(1);
  for (int i = 0; i < n; i++) r[i] = run, run = run * (x - K(i));
  run = K(1);
  for (int i = n - 1; i >= 0; i--) r[i] = r[i] * run * den[i], run = run * (x - K(i));
  return r;
}
// The product of x - i over the nodes.
inline K vanishing(int n, const K &x) {
  K r(1);
  for (int i = 0; i < n; i++) r = r * (x - K(i));
  return r;
}

// Eight lanes, with Montgomery reduction by 2^52. A product of x 2^52 and y reduces to x y.
using V = __m512i;
inline V splat(u64 a) { return _mm512_set1_epi64(a); }
inline V vadd(V a, V b) { return _mm512_add_epi64(a, b); }
inline V vsub(V a, V b) { return _mm512_sub_epi64(a, b); }
inline V lo(V acc, V a, V b) { return _mm512_madd52lo_epu64(acc, a, b); }
inline V hi(V acc, V a, V b) { return _mm512_madd52hi_epu64(acc, a, b); }

constexpr u64 inverse52(u64 q) {
  u64 x = q;
  for (int i = 0; i < 5; i++) x *= 2 - q * x;
  return x & ((1ULL << 52) - 1);
}
inline u64 montgomery(u64 a) { return reduce((u128)a << 52); }

// A sum of up to 4,096 products of numbers below 2^52, modulo Q.
template <u64 Q>
struct Sum {
  V l = _mm512_setzero_si512(), h = _mm512_setzero_si512();
  void add(V a, V b) { l = lo(l, a, b), h = hi(h, a, b); }
  // The sum over 2^52, in (0, Q + sum / 2^52].
  V get() const {
    V m = lo(_mm512_setzero_si512(), l, splat(inverse52(Q)));
    V t = vadd(vadd(h, splat(Q)), _mm512_srli_epi64(l, 52));
    return vsub(t, hi(_mm512_setzero_si512(), m, splat(Q)));
  }
};
template <u64 Q>
inline V vmul(V a, V b) {
  V z = _mm512_setzero_si512();
  V m = lo(z, lo(z, a, b), splat(inverse52(Q)));
  return vsub(hi(splat(Q), a, b), hi(z, m, splat(Q)));
}
using VSum = Sum<P>;
inline V pmul(V a, V b) { return vmul<P>(a, b); }

struct KV {
  V c[4];
};
struct KVSum {
  VSum s[4];
  void add(const KV &a, V b) {
    for (int i = 0; i < 4; i++) s[i].add(a.c[i], b);
  }
  void add(const K &a, V b) {
    for (int i = 0; i < 4; i++) s[i].add(splat(a.c[i]), b);
  }
  void add(const KV &a, const KV &b) {
    V d[4];
    for (int j = 1; j < 4; j++) d[j] = vadd(b.c[j], b.c[j]);
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++) s[(i + j) & 3].add(a.c[i], i + j < 4 ? b.c[j] : d[j]);
  }
  KV get() const { return {{s[0].get(), s[1].get(), s[2].get(), s[3].get()}}; }
};
inline KV operator*(const KV &a, const KV &b) {
  KVSum s;
  s.add(a, b);
  return s.get();
}
inline KV splat(const K &a) { return {{splat(a.c[0]), splat(a.c[1]), splat(a.c[2]), splat(a.c[3])}}; }
inline K montgomery(K a) {
  for (u64 &x : a.c) x = montgomery(x);
  return a;
}
inline u64 lane(const V &v, int i) { return v[i]; }

// A vector of V with the alignment that AVX-512 loads want.
template <class T>
struct Aligned {
  using value_type = T;
  Aligned() = default;
  template <class U>
  Aligned(const Aligned<U> &) {}
  T *allocate(size_t n) { return (T *)_mm_malloc(n * sizeof(T), 64); }
  void deallocate(T *p, size_t) { _mm_free(p); }
  template <class U>
  bool operator==(const Aligned<U> &) const { return true; }
  template <class U>
  bool operator!=(const Aligned<U> &) const { return false; }
};
template <class T>
using Lanes = std::vector<T, Aligned<T>>;

}  // namespace fold
