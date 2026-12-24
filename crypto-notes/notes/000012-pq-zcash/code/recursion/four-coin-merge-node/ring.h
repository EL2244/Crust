// Arithmetic in R = Z[X]/(X^128 + 1) and R_q, with AVX-512 IFMA. All of it is exact.
//
// Coefficient 16 t + i belongs to X^i Y^t, where Y = X^16. Since q has no NTT, products are
// computed over the integers, by an NTT modulo a 48-bit prime p. An element of R_q enters such
// a product as two halves of 20 bits.
#pragma once
#include <immintrin.h>
#include <sys/mman.h>

#include <algorithm>
#include <cstdlib>
#include <cstring>

#include "field.h"

using V = __m512i;
constexpr int DEG = 128, VECS = 16;

struct alignas(64) Poly {  // element of R_q, residues in [0, q)
  u64 c[DEG];
  bool operator==(const Poly& o) const { return !memcmp(c, o.c, sizeof c); }
  bool operator!=(const Poly& o) const { return !(*this == o); }
};
struct alignas(64) Row {  // short element of R
  i16 c[DEG];
};
struct alignas(64) IntPoly {  // element of R with 32-bit coefficients
  i32 c[DEG];
};
struct alignas(64) Hat {  // NTT modulo p
  u64 c[DEG];
};
struct Wide {  // NTT of both halves of x = lo + 2^20 hi
  Hat lo, hi;
};

inline V bcast(u64 x) { return _mm512_set1_epi64(x); }
inline V load(const u64* p) { return _mm512_load_si512(p); }
inline void store(u64* p, V x) { _mm512_store_si512(p, x); }
inline V vadd(V a, V b) { return _mm512_add_epi64(a, b); }
inline V vsub(V a, V b) { return _mm512_sub_epi64(a, b); }
inline V vzero() { return _mm512_setzero_si512(); }
inline V mlo(V s, V a, V b) { return _mm512_madd52lo_epu64(s, a, b); }
inline V mhi(V s, V a, V b) { return _mm512_madd52hi_epu64(s, a, b); }
inline V csub(V x, V m) { return _mm512_min_epu64(x, vsub(x, m)); }  // [0, 2m) -> [0, m)
inline u128 lane_sum(V x) {
  alignas(64) u64 t[8];
  store(t, x);
  u128 s = 0;
  for (u64 y : t) s += y;
  return s;
}
constexpr u64 MASK52 = (1ULL << 52) - 1;
constexpr u64 inverse_mod_2_52(u64 m) {
  u64 x = m;
  for (int i = 0; i < 6; i++) x *= 2 - m * x;
  return x & MASK52;
}
// (lo + 2^52 hi) / 2^52 modulo m, as a value below hi + 2^12 + m.
template <u64 m>
inline V montgomery(V lo, V hi) {
  V t = mlo(vzero(), lo, bcast(inverse_mod_2_52(m)));
  return vsub(vadd(vadd(hi, _mm512_srli_epi64(lo, 52)), bcast(m)), mhi(vzero(), t, bcast(m)));
}

// Eight coefficients as signed 64-bit integers; residues are centered.
inline V load_signed(const Row& x, int v) {
  return _mm512_cvtepi16_epi64(_mm_load_si128((const __m128i*)(x.c + 8 * v)));
}
inline V load_signed(const IntPoly& x, int v) {
  return _mm512_cvtepi32_epi64(_mm256_load_si256((const __m256i*)(x.c + 8 * v)));
}
inline V load_signed(const Poly& x, int v) {
  V a = load(x.c + 8 * v);
  return _mm512_mask_sub_epi64(a, _mm512_cmpgt_epu64_mask(a, bcast(q / 2)), a, bcast(q));
}
// Eight coefficients as values below 2q that are congruent to them.
template <class T>
inline V load_mod_q(const T& x, int v) {
  return vadd(load_signed(x, v), bcast(q));
}
inline V load_mod_q(const Poly& x, int v) { return load(x.c + 8 * v); }

// ---- R_q as a module ----

inline Poly operator+(Poly a, const Poly& b) {
  for (int v = 0; v < VECS; v++)
    store(a.c + 8 * v, csub(vadd(load(a.c + 8 * v), load(b.c + 8 * v)), bcast(q)));
  return a;
}
inline Poly operator-(Poly a, const Poly& b) {
  for (int v = 0; v < VECS; v++)
    store(a.c + 8 * v, csub(vadd(vsub(load(a.c + 8 * v), load(b.c + 8 * v)), bcast(q)), bcast(q)));
  return a;
}
inline Poly& operator+=(Poly& a, const Poly& b) { return a = a + b; }
inline Poly& operator-=(Poly& a, const Poly& b) { return a = a - b; }
inline Poly operator-(const Poly& a) { return Poly{} - a; }
// x(X^-1)
inline Poly conj(const Poly& x) {
  Poly r;
  r.c[0] = x.c[0];
  for (int i = 1; i < DEG; i++) r.c[i] = neg(x.c[DEG - i]);
  return r;
}
// X^s x for 0 <= s < 128
inline Poly shift(const Poly& x, int s) {
  Poly r;
  for (int i = 0; i < s; i++) r.c[i] = neg(x.c[DEG - s + i]);
  memcpy(r.c + s, x.c, 8 * (DEG - s));
  return r;
}
// Vector v of (Y^i + Y^-i) x, for x in the vectors a[16]. The values are at most 2q.
inline V times_t(const V* a, int i, int v) {
  int down = v - 2 * i, up = v + 2 * i;
  V x = down >= 0 ? a[down] : vsub(bcast(q), a[down + VECS]);
  V y = up < VECS ? a[up] : vsub(bcast(q), a[up - VECS]);
  return vadd(x, y);
}
inline u64 to_montgomery(u64 x) { return reduce((u128)x << 52); }

// sum_i s[i] x[i] for scalars s in F_q, count <= 1024
template <class T>
inline Poly scale_sum(const u64* s, const T* const* x, int count) {
  u64 m[count];
  for (int i = 0; i < count; i++) m[i] = to_montgomery(s[i]);
  Poly r;
  for (int v = 0; v < VECS; v += 8) {
    V lo[8], hi[8];
    for (int u = 0; u < 8; u++) lo[u] = hi[u] = vzero();
    for (int i = 0; i < count; i++) {
      V k = bcast(m[i]);
      for (int u = 0; u < 8; u++) {
        V a = load_mod_q(*x[i], v + u);
        lo[u] = mlo(lo[u], a, k), hi[u] = mhi(hi[u], a, k);
      }
    }
    for (int u = 0; u < 8; u++) store(r.c + 8 * (v + u), csub(montgomery<q>(lo[u], hi[u]), bcast(q)));
  }
  return r;
}
inline Poly operator*(const Poly& x, u64 s) {
  const Poly* p = &x;
  return scale_sum(&s, &p, 1);
}

// sum_i k[i] x[i] for scalars k in K, 1 <= count <= 1024. The four coordinates of the scalars are
// summed apart, and the sums are multiplied by 1, t1, t2, t3 at the end.
template <class T>
inline Poly combine(const K* k, const T* const* x, int count) {
  K m[count];
  for (int i = 0; i < count; i++)
    for (int a = 0; a < 4; a++) m[i].c[a] = to_montgomery(k[i].c[a]);
  V part[4][VECS], high[4][VECS];
  for (int first = 0; first < count; first += 32)  // 32 terms stay in the first-level cache
    for (int v = 0; v < VECS; v += 2) {
      V lo[4][2], hi[4][2];
      for (int a = 0; a < 4; a++)
        for (int u = 0; u < 2; u++)
          lo[a][u] = first ? part[a][v + u] : vzero(), hi[a][u] = first ? high[a][v + u] : vzero();
      for (int i = first; i < std::min(count, first + 32); i++) {
        V x0 = load_mod_q(*x[i], v), x1 = load_mod_q(*x[i], v + 1);
        for (int a = 0; a < 4; a++) {
          V s = bcast(m[i].c[a]);
          lo[a][0] = mlo(lo[a][0], x0, s), hi[a][0] = mhi(hi[a][0], x0, s);
          lo[a][1] = mlo(lo[a][1], x1, s), hi[a][1] = mhi(hi[a][1], x1, s);
        }
      }
      for (int a = 0; a < 4; a++)
        for (int u = 0; u < 2; u++) part[a][v + u] = lo[a][u], high[a][v + u] = hi[a][u];
    }
  for (int a = 0; a < 4; a++)
    for (int v = 0; v < VECS; v++) part[a][v] = csub(montgomery<q>(part[a][v], high[a][v]), bcast(q));
  Poly r;
  for (int v = 0; v < VECS; v++) {
    V s =
        vadd(vadd(part[0][v], times_t(part[1], 1, v)), vadd(times_t(part[2], 2, v), times_t(part[3], 3, v)));
    store(r.c + 8 * v, csub(csub(csub(s, bcast(4 * q)), bcast(2 * q)), bcast(q)));
  }
  return r;
}
// The same for terms x[0], x[stride], ...
template <class T>
inline Poly combine(const K* k, const T* x, int count, int stride = 1) {
  const T* p[count];
  for (int i = 0; i < count; i++) p[i] = x + i * stride;
  return combine(k, p, count);
}
inline Poly operator*(const K& k, const Poly& x) { return combine(&k, &x, 1); }

// w, t1 w, t2 w, t3 w, each at most 2q: the pairing [x, w] is four inner products with these.
struct Spread {
  Poly t[4];
  Spread() = default;
  explicit Spread(const Poly& w) {
    V a[VECS];
    for (int v = 0; v < VECS; v++) a[v] = load(w.c + 8 * v);
    t[0] = w;
    for (int i = 1; i < 4; i++)
      for (int v = 0; v < VECS; v++) store(t[i].c + 8 * v, times_t(a, i, v));
  }
};
// A sum of up to 255 pairings, reduced when it is read.
struct PairSum {
  V lo[4], hi[4];
  PairSum() {
    for (int a = 0; a < 4; a++) lo[a] = hi[a] = vzero();
  }
  template <class T>
  void add(const T& x, const Spread& w) {
    for (int v = 0; v < VECS; v++) {
      V y = load_mod_q(x, v);
      for (int a = 0; a < 4; a++) {
        V s = load(w.t[a].c + 8 * v);
        lo[a] = mlo(lo[a], y, s), hi[a] = mhi(hi[a], y, s);
      }
    }
  }
  K value() const {
    K r;
    for (int a = 0; a < 4; a++) r.c[a] = reduce(lane_sum(lo[a]) + (lane_sum(hi[a]) << 52));
    for (int a = 1; a < 4; a++) r.c[a] = mul(r.c[a], (q + 1) / 2);
    return r;
  }
};
// [x, w] = tr(x w*)
template <class T>
inline K pair(const T& x, const Poly& w) {
  PairSum s;
  s.add(x, Spread(w));
  return s.value();
}

// ---- The basis epsilon_e = X^i Y^b with e = 16 b + i (Lemma 9(iii)) ----

// sum_e co[e] epsilon_e. T is the type of a coefficient, with + and - from the arguments.
template <class T, class Add, class Sub>
inline void pack_coordinates(T* x, const T (*co)[4], Add plus, Sub minus) {
  for (int i = 0; i < 16; i++) {
    const T *a = co[i], *b = co[16 + i];
    T row[8] = {plus(a[0], b[1]),
                plus(a[1], b[0]),
                plus(a[2], b[1]),
                plus(a[3], b[2]),
                b[3],
                minus(0, a[3]),
                minus(minus(0, a[2]), b[3]),
                minus(minus(0, a[1]), b[2])};
    for (int t = 0; t < 8; t++) x[16 * t + i] = row[t];
  }
}
// The coordinates of a and b from the coefficients y of a + Y b.
template <class T, class Add, class Sub>
inline void solve_coordinates(T* a, T* b, const T* y, Add plus, Sub minus, T zero) {
  b[3] = y[4], a[3] = minus(zero, y[5]);
  b[2] = plus(y[3], y[5]), a[2] = minus(minus(zero, y[6]), y[4]);
  b[1] = minus(y[2], a[2]), a[1] = minus(minus(zero, y[7]), b[2]);
  b[0] = minus(y[1], a[1]), a[0] = minus(y[0], b[1]);
}
template <class T, class Add, class Sub>
inline void unpack_coordinates(T (*co)[4], const T* x, Add plus, Sub minus) {
  for (int i = 0; i < 16; i++) {
    T y[8];
    for (int t = 0; t < 8; t++) y[t] = x[16 * t + i];
    solve_coordinates<T>(co[i], co[16 + i], y, plus, minus, 0);
  }
}
inline Poly pack(const K* co) {
  Poly x;
  pack_coordinates<u64>(x.c, (const u64(*)[4])co, add, sub);
  return x;
}
inline void unpack(K* co, const Poly& x) { unpack_coordinates<u64>((u64(*)[4])co, x.c, add, sub); }
inline i64 iplus(i64 a, i64 b) { return a + b; }
inline i64 iminus(i64 a, i64 b) { return a - b; }
// k0 + Y k1 as an element of R_q
inline Poly lift(const K& k0, const K& k1 = K()) {
  K co[32];
  co[0] = k0, co[16] = k1;
  return pack(co);
}
// sum_e w[e] epsilon_e^dual, so that [x, dual_pack(w)] = sum_e w[e] co_e(x). The dual basis is
// X^i (1 - Y^2 - Y^4 - Y^6) and X^i (Y + Y^3 + Y^5 + Y^7).
inline Poly dual_pack(const K* w) {
  K even[32], odd[32];
  for (int i = 0; i < 16; i++) even[i] = w[i], odd[i] = w[16 + i];
  Poly a = pack(even), b = shift(pack(odd), 16);
  return a - shift(a, 32) - shift(a, 64) - shift(a, 96) + b + shift(b, 32) + shift(b, 64) + shift(b, 96);
}

// ---- NTT modulo p = 2^48 - 2303 ----

constexpr u64 P48 = (1ULL << 48) - 2303;

struct Twiddles {
  u64 w[2][16], ws[2][16];                        // layers across vectors: factor, Shoup constant
  alignas(64) u64 v[2][2][7][8], vs[2][2][7][8];  // layers inside 8x8 blocks, one factor per lane
  u64 scale, scale_s, last, last_s;
  static u64 mulp(u64 a, u64 b) { return (u128)a * b % P48; }
  static u64 powp(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = mulp(a, a))
      if (e & 1) r = mulp(r, a);
    return r;
  }
  static u64 shoup(u64 a) { return ((u128)a << 52) / P48; }
  Twiddles() {
    u64 psi = 0;
    for (u64 g = 2; powp(psi, 128) != P48 - 1; g++) psi = powp(g, (P48 - 1) / 256);
    for (int inv = 0; inv < 2; inv++) {
      auto zeta = [&](int k) {
        int r = 0;
        for (int b = 0; b < 7; b++) r |= (k >> b & 1) << (6 - b);
        return powp(psi, inv ? 256 - r : r);
      };
      for (int k = 1; k < 16; k++) w[inv][k] = zeta(k), ws[inv][k] = shoup(w[inv][k]);
      for (int b = 0; b < 2; b++)
        for (int g = 1; g < 8; g++)  // g = 1, 2..3, 4..7 are the groups of the last three layers
          for (int lane = 0; lane < 8; lane++) {
            int groups = g < 2 ? 1 : g < 4 ? 2 : 4;
            u64 z = zeta(groups * (16 + 8 * b + lane) + g - groups);
            v[inv][b][g - 1][lane] = z, vs[inv][b][g - 1][lane] = shoup(z);
          }
    }
    scale = mulp(powp(128, P48 - 2), powp(2, 52));  // also undoes the Montgomery factor
    last = mulp(scale, w[1][1]);
    scale_s = shoup(scale), last_s = shoup(last);
  }
};
inline const Twiddles TW;

inline V shoup_mul(V x, V w, V ws) {  // x < 2^52, result below 2p
  V t = mhi(vzero(), x, ws);
  return _mm512_and_si512(mlo(mlo(vzero(), x, w), t, bcast((1ULL << 52) - P48)), bcast(MASK52));
}
inline V canonical_p(V x) {  // x < 2^60, result below p
  V low = _mm512_and_si512(x, bcast((1ULL << 48) - 1));
  return csub(mlo(low, _mm512_srli_epi64(x, 48), bcast(2303)), bcast(P48));
}
__attribute__((always_inline)) inline void transpose8(V* r) {
  V t[8], u[8];
  for (int i = 0; i < 8; i += 2)
    t[i] = _mm512_unpacklo_epi64(r[i], r[i + 1]), t[i + 1] = _mm512_unpackhi_epi64(r[i], r[i + 1]);
  for (int i = 0; i < 8; i += 4)
    for (int j = 0; j < 2; j++) {
      u[i + j] = _mm512_shuffle_i64x2(t[i + j], t[i + j + 2], 0x88);
      u[i + j + 2] = _mm512_shuffle_i64x2(t[i + j], t[i + j + 2], 0xdd);
    }
  for (int j = 0; j < 4; j++) {
    r[j] = _mm512_shuffle_i64x2(u[j], u[j + 4], 0x88);
    r[j + 4] = _mm512_shuffle_i64x2(u[j], u[j + 4], 0xdd);
  }
}
// Input below 2p. No reduction is needed inside, as seven layers stay below 16p < 2^52.
// Reversing the order of the output conjugates the input.
__attribute__((always_inline)) inline void ntt_forward(Hat& out, V* a) {
  auto butterfly = [](V& x, V& y, V w, V ws) {
    V t = shoup_mul(y, w, ws);
    y = vsub(vadd(x, bcast(2 * P48)), t), x = vadd(x, t);
  };
#pragma GCC unroll 4
  for (int d = 8, k = 1; d >= 1; d /= 2)
#pragma GCC unroll 8
    for (int s = 0; s < VECS; s += 2 * d, k++)
#pragma GCC unroll 8
      for (int v = s; v < s + d; v++) butterfly(a[v], a[v + d], bcast(TW.w[0][k]), bcast(TW.ws[0][k]));
#pragma GCC unroll 2
  for (int b = 0; b < 2; b++) {
    V* r = a + 8 * b;
    transpose8(r);
#pragma GCC unroll 3
    for (int d = 4, g = 0; d >= 1; d /= 2)
#pragma GCC unroll 4
      for (int s = 0; s < 8; s += 2 * d, g++)
#pragma GCC unroll 4
        for (int l = s; l < s + d; l++) butterfly(r[l], r[l + d], load(TW.v[0][b][g]), load(TW.vs[0][b][g]));
    for (int l = 0; l < 8; l++) store(out.c + 64 * b + 8 * l, canonical_p(r[l]));
  }
}
// Input below p, with a factor 2^-52. Output: signed integers in (-p/2, p/2).
inline void ntt_inverse(V* a) {
  auto butterfly = [](V& x, V& y, V w, V ws) {
    V t = vsub(vadd(x, bcast(8 * P48)), y);
    x = vadd(x, y), y = shoup_mul(t, w, ws);
  };
#pragma GCC unroll 2
  for (int b = 0; b < 2; b++) {
    V* r = a + 8 * b;
#pragma GCC unroll 3
    for (int d = 1; d <= 4; d *= 2)
#pragma GCC unroll 4
      for (int s = 0, g = 4 / d - 1; s < 8; s += 2 * d, g++)
#pragma GCC unroll 4
        for (int l = s; l < s + d; l++) butterfly(r[l], r[l + d], load(TW.v[1][b][g]), load(TW.vs[1][b][g]));
    transpose8(r);
    for (int l = 0; l < 8; l++) r[l] = canonical_p(r[l]);
  }
#pragma GCC unroll 3
  for (int d = 1; d <= 4; d *= 2)
#pragma GCC unroll 8
    for (int s = 0, k = 8 / d; s < VECS; s += 2 * d, k++)
#pragma GCC unroll 4
      for (int v = s; v < s + d; v++) butterfly(a[v], a[v + d], bcast(TW.w[1][k]), bcast(TW.ws[1][k]));
  auto center = [](V x) {
    x = csub(x, bcast(P48));
    return _mm512_mask_sub_epi64(x, _mm512_cmpgt_epu64_mask(x, bcast(P48 / 2)), x, bcast(P48));
  };
  for (int v = 0; v < 8; v++) {
    V x = vadd(a[v], a[v + 8]), y = vsub(vadd(a[v], bcast(8 * P48)), a[v + 8]);
    a[v] = center(shoup_mul(x, bcast(TW.scale), bcast(TW.scale_s)));
    a[v + 8] = center(shoup_mul(y, bcast(TW.last), bcast(TW.last_s)));
  }
}
template <class T>
inline Hat ntt(const T& x) {
  V a[VECS];
  for (int v = 0; v < VECS; v++) a[v] = vadd(load_signed(x, v), bcast(P48));
  Hat r;
  ntt_forward(r, a);
  return r;
}
inline Wide widen(const Poly& x) {
  V lo[VECS], hi[VECS];
  for (int v = 0; v < VECS; v++) {
    V c = load_signed(x, v);
    V h = _mm512_srai_epi64(vadd(c, bcast(1 << 19)), 20);
    lo[v] = vadd(vsub(c, _mm512_slli_epi64(h, 20)), bcast(P48)), hi[v] = vadd(h, bcast(P48));
  }
  Wide r;
  ntt_forward(r.lo, lo), ntt_forward(r.hi, hi);
  return r;
}
inline V reversed(V x) { return _mm512_permutexvar_epi64(_mm512_set_epi64(0, 1, 2, 3, 4, 5, 6, 7), x); }
inline Hat conj(const Hat& x) {
  Hat r;
  for (int v = 0; v < VECS; v++) store(r.c + 8 * v, reversed(load(x.c + 8 * (15 - v))));
  return r;
}
inline Wide conj(const Wide& x) { return {conj(x.lo), conj(x.hi)}; }

// A sum of up to 4095 products in the NTT domain. The integer result must lie in (-p/2, p/2).
struct ProductSum {
  V lo[VECS], hi[VECS];
  ProductSum() {
    for (int v = 0; v < VECS; v++) lo[v] = hi[v] = vzero();
  }
  void add(const Hat& a, const Hat& b) {
    for (int v = 0; v < VECS; v++) {
      V x = load(a.c + 8 * v), y = load(b.c + 8 * v);
      lo[v] = mlo(lo[v], x, y), hi[v] = mhi(hi[v], x, y);
    }
  }
  // The sum, or its conjugate, as signed integers.
  void integers(V* a, bool conjugate = false) const {
    for (int v = 0; v < VECS; v++) {
      V x = canonical_p(montgomery<P48>(lo[v], hi[v]));
      if (conjugate) a[15 - v] = reversed(x);
      else a[v] = x;
    }
    ntt_inverse(a);
  }
  IntPoly to_int() const {
    V a[VECS];
    integers(a);
    IntPoly r;
    for (int v = 0; v < VECS; v++) _mm256_store_si256((__m256i*)(r.c + 8 * v), _mm512_cvtepi64_epi32(a[v]));
    return r;
  }
};
// out[B x + y] += sum_i a[x][sa i] b[y][sb i], with the sums for WIDTH vectors kept in registers.
template <int A, int B, int WIDTH>
inline void accumulate(ProductSum* out, const Hat* const* a, int sa, const Hat* const* b, int sb, int count) {
  for (int v = 0; v < VECS; v += WIDTH) {
    V lo[A * B][WIDTH], hi[A * B][WIDTH];
    for (int k = 0; k < A * B; k++)
      for (int u = 0; u < WIDTH; u++) lo[k][u] = out[k].lo[v + u], hi[k][u] = out[k].hi[v + u];
    for (int i = 0; i < count; i++)
      for (int u = 0; u < WIDTH; u++) {
        V s[B];
        for (int y = 0; y < B; y++) s[y] = load(b[y][sb * i].c + 8 * (v + u));
        for (int x = 0; x < A; x++) {
          V t = load(a[x][sa * i].c + 8 * (v + u));
          for (int y = 0; y < B; y++)
            lo[B * x + y][u] = mlo(lo[B * x + y][u], t, s[y]),
                       hi[B * x + y][u] = mhi(hi[B * x + y][u], t, s[y]);
        }
      }
    for (int k = 0; k < A * B; k++)
      for (int u = 0; u < WIDTH; u++) out[k].lo[v + u] = lo[k][u], out[k].hi[v + u] = hi[k][u];
  }
}
// s[0] + 2^20 s[1] + 2^40 s[2] modulo q, or its conjugate, plus an optional multiple of a given element
template <int M>
inline Poly recombine(const ProductSum* s, bool conjugate = false, const Poly* plus = nullptr,
                      u64 scale = 0) {
  static const u64 weight[3] = {to_montgomery(1), to_montgomery(1 << 20), to_montgomery((1ULL << 40) % q)};
  V a[M][VECS], k = bcast(to_montgomery(scale));
  for (int i = 0; i < M; i++) s[i].integers(a[i], conjugate);
  Poly r;
  for (int v = 0; v < VECS; v++) {
    V lo = vzero(), hi = vzero();
    if (plus) lo = mlo(lo, load(plus->c + 8 * v), k), hi = mhi(hi, load(plus->c + 8 * v), k);
    for (int i = 0; i < M; i++) {
      V x = vadd(a[i][v], bcast(256 * q));
      lo = mlo(lo, x, bcast(weight[i])), hi = mhi(hi, x, bcast(weight[i]));
    }
    store(r.c + 8 * v, csub(montgomery<q>(lo, hi), bcast(q)));
  }
  return r;
}
// Sum of products of an element of R_q with a short element.
struct MixedSum {
  ProductSum s[2];
  void add(const Wide& a, const Hat& x) { s[0].add(a.lo, x), s[1].add(a.hi, x); }
  Poly value(bool conjugate = false) const { return recombine<2>(s, conjugate); }
};
// A factor y together with 2^20 y, so that x y = lo(x) y + hi(x) 2^20 y has only two parts.
struct Factor {
  Wide one, shifted;
  Factor() = default;
  explicit Factor(const Poly& y) : one(widen(y)), shifted(widen(y * (1 << 20))) {}
};
// sum_i a[i] b[i] in R_q, or its conjugate, plus a multiple as above. One product is below 2^46 in
// each part, whatever its factors. For more, the caller bounds the parts by p/2.
inline Poly product(const Wide* a, const Factor* b, int count, bool conjugate, const Poly* plus = nullptr,
                    u64 scale = 0) {
  MixedSum sum;
  for (int v = 0; v < VECS; v++) {
    V lo[2] = {}, hi[2] = {};
    for (int i = 0; i < count; i++) {
      V x[2] = {load(a[i].lo.c + 8 * v), load(a[i].hi.c + 8 * v)};
      const Hat* y[4] = {&b[i].one.lo, &b[i].one.hi, &b[i].shifted.lo, &b[i].shifted.hi};
      for (int j = 0; j < 4; j++) {
        V t = load(y[j]->c + 8 * v);
        lo[j % 2] = mlo(lo[j % 2], x[j / 2], t), hi[j % 2] = mhi(hi[j % 2], x[j / 2], t);
      }
    }
    for (int j = 0; j < 2; j++) sum.s[j].lo[v] = lo[j], sum.s[j].hi[v] = hi[j];
  }
  return recombine<2>(sum.s, conjugate, plus, scale);
}
inline Poly product(const Wide& a, const Factor& b, bool conjugate = false) {
  return product(&a, &b, 1, conjugate);
}
inline Poly product(const Wide& a, const Wide& b) {
  ProductSum s[3];
  s[0].add(a.lo, b.lo), s[1].add(a.lo, b.hi), s[1].add(a.hi, b.lo), s[2].add(a.hi, b.hi);
  return recombine<3>(s);
}
inline Poly product(const Wide& a, const Hat& b) {
  MixedSum s;
  s.add(a, b);
  return s.value();
}
inline Poly operator*(const Poly& a, const Poly& b) { return product(widen(a), widen(b)); }

inline void prefetch(const void* p, size_t bytes) {
  for (size_t i = 0; i < bytes; i += 64) _mm_prefetch((const char*)p + i, _MM_HINT_T1);
}
// Large tables ask for huge pages.
struct HugePages {
  static void* operator new(size_t size) {
    size = (size + (1 << 21) - 1) >> 21 << 21;
    void* p = aligned_alloc(1 << 21, size);
    if (!p) abort();
    madvise(p, size, MADV_HUGEPAGE);
    return p;
  }
  static void operator delete(void* p) { free(p); }
};

template <class T>
inline u64 norm2(const T* x, int count) {
  u64 s = 0;
  for (int i = 0; i < count; i++)
    for (int u = 0; u < DEG; u++) s += (i64)x[i].c[u] * x[i].c[u];
  return s;
}
