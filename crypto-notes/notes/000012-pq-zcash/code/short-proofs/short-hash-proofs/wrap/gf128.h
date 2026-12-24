// gf128.h: K = GF(2^128) = F2[x]/(x^128 + x^7 + x^2 + x + 1), its subfield F = GF(2^32) in a Cantor basis,
// F2-linear maps, and the additive FFT. Needs AVX-512 with VPCLMULQDQ.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace wrap {
typedef unsigned __int128 K;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;
typedef __m512i K4; // four elements of K
using std::vector;
#define WRAP_INLINE static inline __attribute__((always_inline))

WRAP_INLINE __m128i toX(K a) { return __builtin_bit_cast(__m128i, a); }
WRAP_INLINE K fromX(__m128i a) { return __builtin_bit_cast(K, a); }
WRAP_INLINE __m128i reduce(__m128i lo, __m128i mid, __m128i hi) {
  const __m128i p = _mm_set_epi64x(0, 0x87);
  hi ^= _mm_srli_si128(mid, 8);
  __m128i t = _mm_clmulepi64_si128(hi, p, 1);
  return lo ^ _mm_slli_si128(mid ^ t, 8) ^ _mm_clmulepi64_si128(hi ^ _mm_srli_si128(t, 8), p, 0);
}
WRAP_INLINE K mul(K a, K b) {
  __m128i x = toX(a), y = toX(b);
  return fromX(reduce(_mm_clmulepi64_si128(x, y, 0), _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 16),
                      _mm_clmulepi64_si128(x, y, 17)));
}
WRAP_INLINE K sqr(K a) {
  __m128i x = toX(a);
  return fromX(reduce(_mm_clmulepi64_si128(x, x, 0), _mm_setzero_si128(), _mm_clmulepi64_si128(x, x, 17)));
}
WRAP_INLINE K times_x(K a) { return a << 1 ^ (0x87 & -(a >> 127)); }
static inline K sqr_n(K a, int n) {
  while (n--) a = sqr(a);
  return a;
}

WRAP_INLINE K4 load4(const K *p) { return _mm512_loadu_si512(p); }
WRAP_INLINE void store4(K *p, K4 a) { _mm512_storeu_si512(p, a); }
WRAP_INLINE K4 splat(K a) { return _mm512_broadcast_i32x4(toX(a)); }
WRAP_INLINE K4 xor3(K4 a, K4 b, K4 c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
WRAP_INLINE K sum4(K4 a) {
  __m256i t = _mm512_castsi512_si256(a) ^ _mm512_extracti64x4_epi64(a, 1);
  return fromX(_mm256_castsi256_si128(t) ^ _mm256_extracti128_si256(t, 1));
}
// An unreduced sum of products, four side by side.
struct Acc {
  K4 lo = _mm512_setzero_si512(), mid = lo, hi = lo;
  __attribute__((always_inline)) void mac(K4 a, K4 b) {
    lo ^= _mm512_clmulepi64_epi128(a, b, 0);
    hi ^= _mm512_clmulepi64_epi128(a, b, 17);
    mid = xor3(mid, _mm512_clmulepi64_epi128(a, b, 1), _mm512_clmulepi64_epi128(a, b, 16));
  }
  __attribute__((always_inline)) K4 get() const {
    const K4 p = _mm512_set1_epi64(0x87);
    K4 h = hi ^ _mm512_bsrli_epi128(mid, 8), t = _mm512_clmulepi64_epi128(h, p, 1);
    return xor3(lo, _mm512_bslli_epi128(mid ^ t, 8), _mm512_clmulepi64_epi128(h ^ _mm512_bsrli_epi128(t, 8), p, 0));
  }
};
WRAP_INLINE K4 mul4(K4 a, K4 b) {
  Acc s;
  s.mac(a, b);
  return s.get();
}
static inline K dot(const K *a, const K *b, size_t n) {
  Acc s;
  size_t i = 0;
  for (; i + 4 <= n; i += 4) s.mac(load4(a + i), load4(b + i));
  K r = sum4(s.get());
  for (; i < n; i++) r ^= mul(a[i], b[i]);
  return r;
}
// o += c a
static inline void axpy(K *o, K c, const K *a, size_t n) {
  K4 x = splat(c);
  size_t i = 0;
  for (; i + 4 <= n; i += 4) store4(o + i, load4(o + i) ^ mul4(x, load4(a + i)));
  for (; i < n; i++) o[i] ^= mul(c, a[i]);
}
// sum of a[z] over the set bits z of m
static inline K pick(const K *a, u64 m) {
  K r = 0;
  for (; m; m &= m - 1) r ^= a[__builtin_ctzll(m)];
  return r;
}

// An F2-linear map on K, by tables of bytes.
struct LinMap {
  vector<K> t;
  LinMap() {}
  explicit LinMap(const K *image) : t(4096) {
    for (int b = 0; b < 16; b++)
      for (int k = 0; k < 8; k++)
        for (int i = 0; i < 1 << k; i++) t[256 * b + (1 << k) + i] = t[256 * b + i] ^ image[8 * b + k];
  }
  K operator()(K a) const {
    K r = 0, s = 0;
    const K *p = t.data();
    for (int b = 0; b < 16; b += 2, a >>= 16) r ^= p[256 * b + (a & 255)], s ^= p[256 * b + 256 + (a >> 8 & 255)];
    return r ^ s;
  }
};
// The same by GFNI, for eight elements at a time.
struct WideMap {
  alignas(64) u64 m[16][16]; // m[i][o]: from input byte i to output byte o
  explicit WideMap(const K *image) {
    alignas(64) u8 t[64];
    for (int i = 0; i < 64; i++) t[i] = 16 * (7 - i % 8) + i / 8;
    K4 lo = *(K4 *)t, hi = _mm512_add_epi8(lo, _mm512_set1_epi8(8)), flip = _mm512_set1_epi64(0x0102040810204080);
    for (int i = 0; i < 16; i++) { // gather byte o of eight images, and transpose the 8 x 8 bits
      K4 a = load4(image + 8 * i), b = load4(image + 8 * i + 4);
      *(K4 *)m[i] = _mm512_gf2p8affine_epi64_epi8(flip, _mm512_permutex2var_epi8(a, lo, b), 0);
      *(K4 *)(m[i] + 8) = _mm512_gf2p8affine_epi64_epi8(flip, _mm512_permutex2var_epi8(a, hi, b), 0);
    }
  }
  void operator()(const K *in, K *out, size_t n) const { // n is a multiple of 8
    static const struct Order {
      alignas(64) u8 t[4][64];
      Order() {
        for (int i = 0; i < 64; i++)
          t[0][i] = i % 8 * 16 + i / 8, t[1][i] = t[0][i] + 8, t[2][i] = i % 16 * 8 + i / 16, t[3][i] = t[2][i] + 4;
      }
    } order;
    const K4 *p = (const K4 *)order.t, *M = (const K4 *)m;
    for (size_t i = 0; i < n; i += 32) {
      alignas(64) u64 byte[64];
      int groups = n - i < 32 ? (n - i) / 8 : 4;
      K4 sum[8] = {};
      for (int e = 0; e < 4; e++) {
        K4 a = load4(in + i + 8 * (e % groups)), b = load4(in + i + 8 * (e % groups) + 4);
        *(K4 *)(byte + 16 * e) = _mm512_permutex2var_epi8(a, p[0], b), *(K4 *)(byte + 16 * e + 8) = _mm512_permutex2var_epi8(a, p[1], b);
      }
      for (int j = 0; j < 16; j += 2) {
        K4 m0 = M[2 * j], m1 = M[2 * j + 1], m2 = M[2 * j + 2], m3 = M[2 * j + 3];
#pragma GCC unroll 4
        for (int e = 0; e < 4; e++) {
          K4 x = _mm512_set1_epi64(byte[16 * e + j]), y = _mm512_set1_epi64(byte[16 * e + j + 1]);
          sum[2 * e] = xor3(sum[2 * e], _mm512_gf2p8affine_epi64_epi8(x, m0, 0), _mm512_gf2p8affine_epi64_epi8(y, m2, 0));
          sum[2 * e + 1] = xor3(sum[2 * e + 1], _mm512_gf2p8affine_epi64_epi8(x, m1, 0), _mm512_gf2p8affine_epi64_epi8(y, m3, 0));
        }
      }
      for (int e = 0; e < groups; e++) {
        store4(out + i + 8 * e, _mm512_permutex2var_epi8(sum[2 * e], p[2], sum[2 * e + 1]));
        store4(out + i + 8 * e + 4, _mm512_permutex2var_epi8(sum[2 * e], p[3], sum[2 * e + 1]));
      }
    }
  }
};
// inv = the inverse of e_i -> col[i]; false if it is singular
static inline bool invert_map(const K *col, K *inv) {
  K a[128];
  for (int i = 0; i < 128; i++) a[i] = col[i], inv[i] = K(1) << i;
  for (int b = 0; b < 128; b++) {
    int p = b;
    while (p < 128 && !(a[p] >> b & 1)) p++;
    if (p == 128) return false;
    std::swap(a[p], a[b]), std::swap(inv[p], inv[b]);
    for (int i = 0; i < 128; i++)
      if (i != b && a[i] >> b & 1) a[i] ^= a[b], inv[i] ^= inv[b];
  }
  return true;
}

// Constants of the tower F2 < F < K.
struct Tower {
  K cantor[32];       // e_u: e_0 = 1, e_u^2 + e_u = e_{u-1}; a basis of F
  K dual[32];         // trace-dual basis of F
  K pack[128];        // image of bit 32 a + u: x^a e_u
  LinMap embed, unpack; // four symbols of F <-> an element of K
  K point_t[3][2048];
  vector<LinMap> frob_t; // y -> y^(2^n) for n = 128 - 31 .. 128 and a few others, made on demand
  K trace_one;        // Tr_{K/F} of it is 1
  K conj_one;         // bit conj_at of z + z^(2^64) is 1 for it, see conj_bit
  int conj_at;
  Tower() : frob_t(128) {
    K col[128], inv[128];
    for (int k = 1; k < 128; k++) col[k] = sqr(K(1) << k) ^ K(1) << k;
    for (int k = 0; col[0] = K(1) << k, !invert_map(col, inv);) k++;
    LinMap solve(inv);
    cantor[0] = 1;
    for (int i = 1; i < 32; i++)
      if (cantor[i] = solve(cantor[i - 1]), (sqr(cantor[i]) ^ cantor[i]) != cantor[i - 1]) abort();
    for (int i = 0; i < 128; i++) pack[i] = mul(K(1) << i / 32, cantor[i % 32]);
    if (!invert_map(pack, inv)) abort();
    embed = LinMap(pack), unpack = LinMap(inv);
    for (int t = 0; t < 3; t++) {
      point_t[t][0] = 0;
      for (int i = 1; i < 2048; i++) {
        int b = 11 * t + __builtin_ctz(i);
        point_t[t][i] = point_t[t][i & (i - 1)] ^ (b < 32 ? cantor[b] : 0);
      }
    }
    // the dual basis: invert the Gram matrix Tr_{F/F2}(e_i e_j)
    for (int i = 0; i < 128; i++) col[i] = K(1) << i;
    for (int i = 0; i < 32; i++) {
      col[i] = 0;
      for (int j = 0; j < 32; j++) {
        K a = mul(cantor[i], cantor[j]), s = 0;
        for (int t = 0; t < 32; t++) s ^= a, a = sqr(a);
        col[i] |= s << j;
      }
    }
    if (!invert_map(col, inv)) abort();
    for (int i = 0; i < 32; i++) dual[i] = point(u32(inv[i]));
    for (int i = 0;; i++)
      if (K t = trace(K(1) << i)) {
        K r = 1, a = t; // t^-1 in F
        for (int j = 1; j < 32; j++) a = sqr(a), r = mul(r, a);
        trace_one = mul(K(1) << i, r);
        break;
      }
    for (int i = 0;; i++)
      if (K t = sqr_n(K(1) << i, 64) ^ K(1) << i) {
        conj_one = K(1) << i, conj_at = u64(t) ? __builtin_ctzll(u64(t)) : 64 + __builtin_ctzll(u64(t >> 64));
        break;
      }
    for (int n : {3, 6, 12, 24, 48, 64}) make_frob(n);
    for (int n = 97; n < 128; n++) make_frob(n);
  }
  void make_frob(int n) {
    K im[128];
    for (int i = 0; i < 128; i++) im[i] = sqr_n(K(1) << i, n);
    frob_t[n] = LinMap(im);
  }
  K point(u32 a) const { return point_t[0][a & 2047] ^ point_t[1][a >> 11 & 2047] ^ point_t[2][a >> 22]; }
  u32 coordinate(K a) const { return u32(unpack(a)); } // pr: the coordinate of 1 in the basis 1, x, x^2, x^3
  static K trace(K a) {
    K b = sqr_n(a, 32), c = sqr_n(b, 32);
    return a ^ b ^ c ^ sqr_n(c, 32);
  }
};
inline const Tower &tower() {
  static Tower t;
  return t;
}
// a^(2^n), n mod 128
static inline K frob(K a, int n) {
  n &= 127;
  auto &t = tower().frob_t[n];
  return t.t.empty() ? sqr_n(a, n) : t(a);
}
static inline K inv(K x) { // x^(2^128 - 2), so that 0 goes to 0
  K a = mul(sqr(mul(sqr(x), x)), x), b = mul(frob(a, 3), a), c = mul(frob(b, 6), b), d = mul(frob(c, 12), c),
    e = mul(frob(d, 24), d);
  e = mul(frob(e, 48), e), e = mul(frob(e, 24), d), e = mul(frob(e, 6), b);
  return sqr(mul(sqr(e), x));
}
static inline void inv_many(K *a, size_t n) { // zeros stay zero
  vector<K> p(n);
  K c = 1;
  for (size_t i = 0; i < n; i++) p[i] = c, c = a[i] ? mul(c, a[i]) : c;
  c = inv(c);
  for (size_t i = n; i--;)
    if (K t = a[i]) a[i] = mul(c, p[i]), c = mul(c, t);
}
// tensor product of the pairs (lo[b], hi[b]), low bit first
static inline vector<K> tensor(const K *lo, const K *hi, int n) {
  vector<K> o(size_t(1) << n);
  o[0] = 1;
  for (int b = 0; b < n; b++) {
    size_t s = size_t(1) << b;
    axpy(&o[s], hi[b], &o[0], s);
    if (lo && lo[b] != 1)
      for (size_t i = 0; i < s; i++) o[i] = mul(o[i], lo[b]);
  }
  return o;
}
static inline vector<K> monomials(const K *x, int n) { return tensor(nullptr, x, n); }
static inline vector<K> eq_table(const K *r, int n) {
  vector<K> o(size_t(1) << n);
  o[0] = 1;
  for (int b = 0; b < n; b++) {
    size_t s = size_t(1) << b;
    axpy(&o[s], r[b], &o[0], s);
    for (size_t i = 0; i < s; i++) o[i] ^= o[s + i];
  }
  return o;
}
// X_e(z) for e < 2^n: products of s_0 = z, s_{b+1} = s_b^2 + s_b
static inline vector<K> basis_at(K z, int n) {
  K s[32];
  for (int b = 0; b < n; b++) s[b] = z, z ^= sqr(z);
  return monomials(s, n);
}
// coefficients in the basis X_e -> values at the points 0 .. 2^m - 1, and back
static inline void fft(K *a, int m) {
  for (int k = m; k--;)
    for (int s = 0; s < 1 << m; s += 2 << k) {
      axpy(a + s, tower().point(s >> k), a + s + (1 << k), 1 << k);
      for (int i = s; i < s + (1 << k); i++) a[i + (1 << k)] ^= a[i];
    }
}
static inline void ifft(K *a, int m) {
  for (int k = 0; k < m; k++)
    for (int s = 0; s < 1 << m; s += 2 << k) {
      for (int i = s; i < s + (1 << k); i++) a[i + (1 << k)] ^= a[i];
      axpy(a + s, tower().point(s >> k), a + s + (1 << k), 1 << k);
    }
}
static inline int ceil_log2(u64 n) { return n < 2 ? 0 : 64 - __builtin_clzll(n - 1); }
template <class T> struct Big { // a zeroed, aligned array
  T *p = nullptr;
  size_t n = 0;
  Big() {}
  explicit Big(size_t n) { reset(n); }
  Big(const Big &) = delete;
  ~Big() { free(p); }
  void reset(size_t m) {
    free(p);
    size_t b = (m * sizeof(T) + 127) & ~size_t(63);
    p = (T *)aligned_alloc(64, b), n = m;
#pragma omp parallel for if (b > 1 << 22)
    for (size_t i = 0; i < b; i += 1 << 20) memset((u8 *)p + i, 0, b - i < 1 << 20 ? b - i : 1 << 20);
  }
  T &operator[](size_t i) const { return p[i]; }
};
} // namespace wrap
