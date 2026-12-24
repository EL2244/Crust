// Scalar arithmetic in F_q and in the field K of q^4 elements (Section E).
#pragma once
#include <cstdint>
#include <vector>

using u8 = uint8_t;
using i16 = int16_t;
using i32 = int32_t;
using u32 = uint32_t;
using i64 = int64_t;
using u64 = uint64_t;
using u128 = unsigned __int128;

#ifdef WEAK_SMALL_Q
constexpr u64 q = (1ULL << 40) - 1048755;  // below 2^40, for the third attack only
#else
constexpr u64 q = (1ULL << 40) + 141;
#endif
static_assert(q % 16 == 13);

// Barrett reduction of x < 2^100.
inline u64 reduce(u128 x) {
  constexpr u64 mu = (u64)(((u128)1 << 100) / q);
  u64 r = (u64)x - (u64)(((u128)(u64)(x >> 36) * mu) >> 64) * q;
  while (r >= q) r -= q;
  return r;
}
inline u64 add(u64 a, u64 b) { return a + b >= q ? a + b - q : a + b; }
inline u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + q - b; }
inline u64 neg(u64 a) { return a ? q - a : 0; }
inline u64 mul(u64 a, u64 b) { return reduce((u128)a * b); }
inline u64 residue(i64 x) { return x % (i64)q < 0 ? x % (i64)q + q : x % (i64)q; }
inline i64 centered(u64 x) { return x > q / 2 ? (i64)x - (i64)q : (i64)x; }
inline u64 power(u64 a, u64 e) {
  u64 r = 1;
  for (; e; e >>= 1, a = mul(a, a))
    if (e & 1) r = mul(r, a);
  return r;
}
inline u64 inverse(u64 a) { return power(a, q - 2); }

// An element of K, in the basis 1, t1, t2, t3 with t_i = Y^i + Y^-i.
struct K {
  u64 c[4] = {0, 0, 0, 0};
  K() = default;
  explicit K(u64 x) { c[0] = x; }
  bool operator==(const K& o) const {
    return c[0] == o.c[0] && c[1] == o.c[1] && c[2] == o.c[2] && c[3] == o.c[3];
  }
  bool operator!=(const K& o) const { return !(*this == o); }
};
inline K operator+(K a, const K& b) {
  for (int i = 0; i < 4; i++) a.c[i] = add(a.c[i], b.c[i]);
  return a;
}
inline K operator-(K a, const K& b) {
  for (int i = 0; i < 4; i++) a.c[i] = sub(a.c[i], b.c[i]);
  return a;
}
inline K operator-(const K& a) { return K() - a; }
inline K operator*(K a, u64 s) {
  for (int i = 0; i < 4; i++) a.c[i] = mul(a.c[i], s);
  return a;
}
// Uses t_i t_j = t_(i+j) + t_(i-j), with t0 = 2, t4 = 0, t5 = -t3 and t6 = -t2.
inline K operator*(const K& x, const K& y) {
  const u64 *a = x.c, *b = y.c;
  auto m = [](u64 u, u64 v) { return (u128)u * v; };
  u128 s12 = m(a[1], b[2]) + m(a[2], b[1]), s23 = m(a[2], b[3]) + m(a[3], b[2]);
  u128 s11 = m(a[1], b[1]), s33 = m(a[3], b[3]), zero = (u128)q * (2 * q);
  K r;
  r.c[0] = reduce(m(a[0], b[0]) + 2 * (s11 + m(a[2], b[2]) + s33));
  r.c[1] = reduce(m(a[0], b[1]) + m(a[1], b[0]) + s12 + s23);
  r.c[2] = reduce(m(a[0], b[2]) + m(a[2], b[0]) + s11 + m(a[1], b[3]) + m(a[3], b[1]) + zero - s33);
  r.c[3] = reduce(m(a[0], b[3]) + m(a[3], b[0]) + s12 + zero - s23);
  return r;
}
inline K& operator+=(K& a, const K& b) { return a = a + b; }
inline K& operator-=(K& a, const K& b) { return a = a - b; }

// 1 / prod_(s != t) (t - s) for the nodes 0, ..., m-1.
inline std::vector<u64> lagrange_denominators(int m) {
  std::vector<u64> d(m);
  for (int t = 0; t < m; t++) {
    u64 x = 1;
    for (int s = 0; s < m; s++)
      if (s != t) x = mul(x, residue(t - s));
    d[t] = inverse(x);
  }
  return d;
}

// The Lagrange basis on the nodes 0, ..., M-1, evaluated at x.
template <int M>
inline void lagrange(K* out, const K& x) {
  static const std::vector<u64> denominator = lagrange_denominators(M);
  K left(1), right[M];
  right[M - 1] = K(1);
  for (int t = M - 1; t > 0; t--) right[t - 1] = right[t] * (x - K(t));
  for (int t = 0; t < M; t++) {
    out[t] = left * right[t] * denominator[t];
    left = left * (x - K(t));
  }
}
