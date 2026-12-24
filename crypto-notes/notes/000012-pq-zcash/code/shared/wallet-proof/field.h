// field.h: the fields of the wallet proof.
// F = GF(2^128) = GF(2)[x]/(x^128 + x^7 + x^2 + x + 1). A 64-bit word is an element of K = GF(2)[t]/(t^64 + t^4 + t^3 + t + 1),
// and a 16-bit symbol is an element of B = GF(2^16) in the Cantor basis. Both embed in F.
#pragma once
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#if defined(__PCLMUL__)
#include <immintrin.h>
#elif defined(__ARM_FEATURE_AES) || defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

// Under Valgrind, secret bytes are marked undefined, so that a branch or an address that depends on them is reported.
#ifdef WALLET_TAINT
#include <valgrind/memcheck.h>
#define MARK_SECRET(p, n) VALGRIND_MAKE_MEM_UNDEFINED(p, n)
#define MARK_PUBLIC(p, n) VALGRIND_MAKE_MEM_DEFINED(p, n)
#else
#define MARK_SECRET(p, n) ((void)0)
#define MARK_PUBLIC(p, n) ((void)0)
#endif

namespace wallet {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;

struct alignas(16) F {
  u64 lo = 0, hi = 0;
  constexpr F() = default;
  constexpr F(u64 l, u64 h = 0) : lo(l), hi(h) {}
  static constexpr F bit(int i) { return i < 64 ? F(1ull << i, 0) : F(0, 1ull << (i - 64)); }  // x^i
  bool test(int i) const { return (i < 64 ? lo >> i : hi >> (i - 64)) & 1; }
  bool zero() const { return !(lo | hi); }
  F& operator+=(const F& b) { lo ^= b.lo, hi ^= b.hi; return *this; }
  friend F operator+(F a, const F& b) { return a += b; }
  friend bool operator==(const F& a, const F& b) { return a.lo == b.lo && a.hi == b.hi; }
  friend bool operator!=(const F& a, const F& b) { return !(a == b); }
  friend bool operator<(const F& a, const F& b) { return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo; }
};

// Carry-less product of two words; no branch or address depends on the operands.
inline F clmul(u64 a, u64 b) {
#if defined(__PCLMUL__)
  __m128i z = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
  return F(_mm_cvtsi128_si64(z), _mm_extract_epi64(z, 1));
#elif defined(__ARM_FEATURE_AES) || defined(__ARM_FEATURE_CRYPTO)
  uint64x2_t z = vreinterpretq_u64_p128(vmull_p64(a, b));
  return F(vgetq_lane_u64(z, 0), vgetq_lane_u64(z, 1));
#else
  F z(a & -(b & 1), 0);
  for (int i = 1; i < 64; i++) {
    u64 m = a & -(b >> i & 1);
    z.lo ^= m << i, z.hi ^= m >> (64 - i);
  }
  return z;
#endif
}

// Reduces l + x^64 m + x^128 h.
inline F reduce(F l, F m, F h) {
  u64 w3 = h.hi, w2 = h.lo ^ m.hi ^ w3 >> 63 ^ w3 >> 62 ^ w3 >> 57;
  return F(l.lo ^ w2 ^ w2 << 1 ^ w2 << 2 ^ w2 << 7,
           l.hi ^ m.lo ^ w3 ^ (w3 << 1 | w2 >> 63) ^ (w3 << 2 | w2 >> 62) ^ (w3 << 7 | w2 >> 57));
}

#if defined(__PCLMUL__)
inline F operator*(const F& a, const F& b) {
  const __m128i p = _mm_cvtsi64_si128(0x87);
  __m128i x = _mm_load_si128((const __m128i*)&a), y = _mm_load_si128((const __m128i*)&b);
  __m128i l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 0x11);
  __m128i m = _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 0x10) ^ _mm_clmulepi64_si128(h, p, 1);
  l ^= _mm_slli_si128(m, 8) ^ _mm_clmulepi64_si128(h ^ _mm_srli_si128(m, 8), p, 0);
  F r;
  _mm_store_si128((__m128i*)&r, l);
  return r;
}
#else
inline F operator*(const F& a, const F& b) {
  F l = clmul(a.lo, b.lo), h = clmul(a.hi, b.hi);
  return reduce(l, clmul(a.lo ^ a.hi, b.lo ^ b.hi) + l + h, h);
}
#endif
// A sum of products that is reduced once.
#if defined(__PCLMUL__)
struct ProductSum {
  __m128i l = _mm_setzero_si128(), m = l, h = l;
  void add(const F& a, const F& b) {
    __m128i x = _mm_load_si128((const __m128i*)&a), y = _mm_load_si128((const __m128i*)&b);
    l ^= _mm_clmulepi64_si128(x, y, 0), h ^= _mm_clmulepi64_si128(x, y, 0x11), m ^= _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 0x10);
  }
  F value() const {
    const __m128i p = _mm_cvtsi64_si128(0x87);
    __m128i t = m ^ _mm_clmulepi64_si128(h, p, 1);
    F r;
    _mm_store_si128((__m128i*)&r, l ^ _mm_slli_si128(t, 8) ^ _mm_clmulepi64_si128(h ^ _mm_srli_si128(t, 8), p, 0));
    return r;
  }
};
#else
struct ProductSum {
  F l, m, h;
  void add(const F& a, const F& b) { l += clmul(a.lo, b.lo), h += clmul(a.hi, b.hi), m += clmul(a.lo ^ a.hi, b.lo ^ b.hi); }
  F value() const { return reduce(l, m + l + h, h); }
};
#endif
inline F& operator*=(F& a, const F& b) { return a = a * b; }
inline F square(const F& a) { return reduce(clmul(a.lo, a.lo), F(), clmul(a.hi, a.hi)); }
inline F frob(F a, int n) {  // a^(2^n)
  for (n &= 127; n--;) a = square(a);
  return a;
}
inline F inv(const F& x) {  // x^(2^128 - 2); 0 goes to 0
  F a3 = square(square(x) * x) * x, a6 = frob(a3, 3) * a3, a12 = frob(a6, 6) * a6, a24 = frob(a12, 12) * a12;
  F a48 = frob(a24, 24) * a24, a96 = frob(a48, 48) * a48, a120 = frob(a96, 24) * a24, a126 = frob(a120, 6) * a6;
  return square(square(a126) * x);
}
inline void inv_all(F* a, size_t n) {  // inverts nonzero entries with one inversion
  std::vector<F> before(n);
  F c(1);
  for (size_t i = 0; i < n; i++) before[i] = c, c *= a[i];
  c = inv(c);
  for (size_t i = n; i--;) {
    F t = c * before[i];
    c *= a[i], a[i] = t;
  }
}

// Products in K, on words.
inline u64 k_reduce(F z) {
  u64 h = z.hi ^ z.hi >> 60 ^ z.hi >> 61 ^ z.hi >> 63;
  return z.lo ^ h ^ h << 1 ^ h << 3 ^ h << 4;
}
inline u64 k_mul(u64 a, u64 b) { return k_reduce(clmul(a, b)); }

// A GF(2)-linear map on F, by the images of the 128 bits.
struct LinearMap {
  std::array<F, 128> image{};
  template <class Fn>
  static LinearMap of(Fn f) {
    LinearMap m;
    for (int i = 0; i < 128; i++) m.image[i] = f(i);
    return m;
  }
  F operator()(const F& a) const {  // by masks, so the argument may be secret
    F r;
    for (int i = 0; i < 64; i++) {
      u64 p = -(a.lo >> i & 1), q = -(a.hi >> i & 1);
      r.lo ^= (image[i].lo & p) ^ (image[64 + i].lo & q), r.hi ^= (image[i].hi & p) ^ (image[64 + i].hi & q);
    }
    return r;
  }
  bool invert(LinearMap& out) const {  // false if singular
    std::array<F, 128> a = image;
    for (int k = 0; k < 128; k++) out.image[k] = F::bit(k);
    for (int b = 0; b < 128; b++) {
      int p = b;
      while (p < 128 && !a[p].test(b)) p++;
      if (p == 128) return false;
      std::swap(a[p], a[b]), std::swap(out.image[p], out.image[b]);
      F pivot = a[b], image = out.image[b];
      for (int k = 0; k < 128; k++) {
        u64 m = -((b < 64 ? a[k].lo : a[k].hi) >> b % 64 & 1);
        a[k] += F(pivot.lo & m, pivot.hi & m), out.image[k] += F(image.lo & m, image.hi & m);
      }
      a[b] = pivot, out.image[b] = image;
    }
    return true;
  }
  friend bool operator==(const LinearMap& a, const LinearMap& b) { return a.image == b.image; }
};

// The same map by byte tables, for public arguments only.
struct TableMap {
  std::vector<F> table;
  TableMap() = default;
  explicit TableMap(const LinearMap& m) : table(16 * 256) {
    for (int b = 0; b < 16; b++)
      for (int i = 1; i < 256; i++) table[256 * b + i] = table[256 * b + (i & (i - 1))] + m.image[8 * b + __builtin_ctz(i)];
  }
  F operator()(const F& a) const {
    F r;
    for (int b = 0; b < 8; b++) r += table[256 * b + (a.lo >> 8 * b & 255)] + table[256 * (8 + b) + (a.hi >> 8 * b & 255)];
    return r;
  }
};

// The Cantor basis: beta_0 = 1, beta_i^2 + beta_i = beta_(i-1).
inline constexpr F CANTOR[16] = {
    {0x0000000000000001, 0x0000000000000000}, {0x676aac9fa4b20b08, 0x295ac0b1f4731af9}, {0xff1099c31bbe8f22, 0xa2134422cd4054c9},
    {0x53b85b6402b1e848, 0x7959d70ce1ee6942}, {0xcabcd8e4694e5644, 0x08f6b313e935b8e2}, {0x4d48b16661e860ec, 0x49c9321635282198},
    {0xa13fe8ac5560ce0c, 0x053d8555a9979a1c}, {0x5cb10fbabcf00118, 0x4d52354a3a3d8c86}, {0xe18c55b8e07d3612, 0x2ccae6ed8d6b4cd0},
    {0x588b6244c5d74470, 0x210d8fbe72672c66}, {0xd047dada84654da4, 0xc211182c85e148b3}, {0xfed3b473eeb39df8, 0x104d101e47f1f112},
    {0xbf199eb4f675f2ac, 0xce955ea0da2a682b}, {0x19c55b8d6bef4c98, 0xdbacfb2ac336178f}, {0xf5531b28858156d0, 0x58770bc4e101ab94},
    {0x8b97b65b221cc4e4, 0x497f8adb47e0ae82}};
inline constexpr F THETA{0x8187d87b4f75eff8, 0xda7b3ea2b391b469};  // the root t of K's polynomial

inline F point(u32 a) {  // omega(a), the point or symbol number a < 2^16 (public a)
  F r;
  for (a &= 0xffff; a; a &= a - 1) r += CANTOR[__builtin_ctz(a)];
  return r;
}
inline F subspace(int k, F x) {  // sigma_k(x), which vanishes on the first 2^k points
  while (k--) x = square(x) + x;
  return x;
}

// Fixed maps between the representations. A cell is 8 symbols in 16 bytes: byte j of the low word and byte j of the
// high word are the low and high bytes of symbol j. It stands for sum_j x^j symbol_j.
struct Constants {
  std::array<F, 64> theta;  // powers of THETA
  LinearMap word;           // word -> F
  LinearMap cell;           // cell -> F
  LinearMap cell_inverse;   // F -> cell
  Constants() {
    theta[0] = F(1);
    for (int i = 1; i < 64; i++) theta[i] = theta[i - 1] * THETA;
    word = LinearMap::of([&](int i) { return i < 64 ? theta[i] : F(); });
    cell = LinearMap::of([](int i) { return F::bit(i % 64 / 8) * CANTOR[i / 64 * 8 + i % 8]; });
    if (theta[63] * THETA != theta[4] + theta[3] + theta[1] + F(1) || !cell.invert(cell_inverse)) abort();
  }
};
inline const Constants& constants() {
  static const Constants c;
  return c;
}
inline F embed_word(u64 w) { return constants().word(F(w)); }
inline u16 cell_symbol(const F& cell, int j) { return (cell.lo >> 8 * j & 255) | (cell.hi >> 8 * j & 255) << 8; }
inline F coordinate(const F& a, int j) { return point(cell_symbol(constants().cell_inverse(a), j)); }  // a = sum_j x^j coordinate(a, j)
}  // namespace wallet
