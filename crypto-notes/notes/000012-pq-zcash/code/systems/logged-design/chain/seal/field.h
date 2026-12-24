// field.h: F = GF(2)[x]/(x^128 + x^7 + x^2 + x + 1), tables of products, linear maps and Keccak-p[1600, 12].
// Names follow Base.lean, Const.lean and LagrangeHelpers.lean of the Lean validator.
#pragma once
#include <immintrin.h>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
#include "constants.h"
namespace seal {
using u8 = uint8_t; using u16 = uint16_t; using u32 = uint32_t; using u64 = uint64_t;
using Bytes = std::vector<u8>;

struct alignas(16) F {
  __m128i v;
  F() : v(_mm_setzero_si128()) {}
  F(__m128i x) : v(x) {}
  F(u64 lo, u64 hi = 0) : v(_mm_set_epi64x(hi, lo)) {}
  F(int lo) : F(u64(lo)) {}
  u64 lo() const { return v[0]; }
  u64 hi() const { return v[1]; }
  bool bit(int i) const { return (u64(v[i >> 6]) >> (i & 63)) & 1; }
  bool zero() const { return _mm_testz_si128(v, v); }
  static F load(const void* p) { return _mm_loadu_si128((const __m128i*)p); }
  void store(void* p) const { _mm_storeu_si128((__m128i*)p, v); }
  static F x(int i) { return i < 64 ? F(1ULL << i, 0) : F(0ULL, 1ULL << (i - 64)); }
};
using Vec = std::vector<F>;
inline F operator+(F a, F b) { return _mm_xor_si128(a.v, b.v); }
inline F& operator+=(F& a, F b) { return a = a + b; }
inline bool operator==(F a, F b) { return (a + b).zero(); }
inline bool operator!=(F a, F b) { return !(a == b); }
inline F reduce(__m128i lo, __m128i hi) {
  const __m128i p = _mm_set_epi64x(0, 0x87);
  __m128i t = _mm_clmulepi64_si128(hi, p, 0x01);
  hi = _mm_xor_si128(hi, _mm_srli_si128(t, 8));
  return _mm_xor_si128(_mm_xor_si128(lo, _mm_slli_si128(t, 8)), _mm_clmulepi64_si128(hi, p, 0));
}
inline F operator*(F a, F b) {
  __m128i l = _mm_clmulepi64_si128(a.v, b.v, 0), h = _mm_clmulepi64_si128(a.v, b.v, 0x11);
  __m128i m = _mm_xor_si128(_mm_clmulepi64_si128(a.v, b.v, 1), _mm_clmulepi64_si128(a.v, b.v, 0x10));
  return reduce(_mm_xor_si128(l, _mm_slli_si128(m, 8)), _mm_xor_si128(h, _mm_srli_si128(m, 8)));
}
inline F& operator*=(F& a, F b) { return a = a * b; }
inline F square(F a) { return reduce(_mm_clmulepi64_si128(a.v, a.v, 0), _mm_clmulepi64_si128(a.v, a.v, 0x11)); }
/// a^(2^n)
inline F frob(F a, int n) { for (n &= 127; n; n--) a = square(a); return a; }
inline F inverse(F a) {   // a^(2^128 - 2), by an addition chain on the exponents 2^k - 1
  auto step = [](F u, int k, F w) { return frob(u, k) * w; };
  F a2 = step(a, 1, a), a3 = step(a2, 1, a), a6 = step(a3, 3, a3), a12 = step(a6, 6, a6), a24 = step(a12, 12, a12), a48 = step(a24, 24, a24);
  F a96 = step(a48, 48, a48), a120 = step(a96, 24, a24), a126 = step(a120, 6, a6);
  return square(step(a126, 1, a));
}
/// Inverses of all entries; 0 stays 0.
inline Vec inverses(const Vec& a) {
  Vec p(a.size()); F c = 1;
  for (size_t i = 0; i < a.size(); i++) { p[i] = c; if (!a[i].zero()) c *= a[i]; }
  c = inverse(c);
  for (size_t i = a.size(); i--;) if (a[i].zero()) p[i] = 0; else { p[i] *= c; c *= a[i]; }
  return p;
}
inline F power(F a, u64 n) { F r = 1; for (; n; n >>= 1, a = square(a)) if (n & 1) r *= a; return r; }

/// Four elements side by side, and sums of products that are reduced once.
using F4 = __m512i;
inline F4 load4(const F* p) { return _mm512_loadu_si512(p); }
inline void store4(F* p, F4 a) { _mm512_storeu_si512(p, a); }
inline F4 spread4(F a) { return _mm512_broadcast_i32x4(a.v); }
inline F4 add4(F4 a, F4 b) { return _mm512_xor_si512(a, b); }
inline F4 reduce4(F4 lo, F4 hi) {
  const F4 p = _mm512_set1_epi64(0x87);
  F4 t = _mm512_clmulepi64_epi128(hi, p, 0x01);
  hi = add4(hi, _mm512_bsrli_epi128(t, 8));
  return _mm512_ternarylogic_epi64(lo, _mm512_bslli_epi128(t, 8), _mm512_clmulepi64_epi128(hi, p, 0), 0x96);
}
#ifdef BLOCK_PORTABLE   // without wide products, lane by lane
struct Sum4 {
  __m128i l[4] = {}, m[4] = {}, h[4] = {};
  static __m128i lane(const F4& a, int i) { __m128i x; memcpy(&x, (const char*)&a + 16 * i, 16); return x; }
  __attribute__((always_inline)) void add(const F4& a, const F4& b) {
    #pragma GCC unroll 4
    for (int i = 0; i < 4; i++) {
      __m128i x = lane(a, i), y = lane(b, i);
      l[i] ^= _mm_clmulepi64_si128(x, y, 0); h[i] ^= _mm_clmulepi64_si128(x, y, 0x11); m[i] ^= _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 0x10);
    }
  }
  static __m128i one(__m128i l, __m128i m, __m128i h) {
    const __m128i p = _mm_set_epi64x(0, 0x87); m ^= _mm_clmulepi64_si128(h, p, 1);
    return l ^ _mm_slli_si128(m, 8) ^ _mm_clmulepi64_si128(h ^ _mm_srli_si128(m, 8), p, 0);
  }
  __attribute__((always_inline)) F4 lanes() const {
    return w2CT(_mm256_set_m128i(one(l[1], m[1], h[1]), one(l[0], m[0], h[0])), _mm256_set_m128i(one(l[3], m[3], h[3]), one(l[2], m[2], h[2])));
  }
  F total() const { return one(l[0] ^ l[1] ^ l[2] ^ l[3], m[0] ^ m[1] ^ m[2] ^ m[3], h[0] ^ h[1] ^ h[2] ^ h[3]); }
};
#else
struct Sum4 {
  F4 l = _mm512_setzero_si512(), m = l, h = l;
  void add(F4 a, F4 b) {
    l = add4(l, _mm512_clmulepi64_epi128(a, b, 0)); h = add4(h, _mm512_clmulepi64_epi128(a, b, 0x11));
    m = _mm512_ternarylogic_epi64(m, _mm512_clmulepi64_epi128(a, b, 1), _mm512_clmulepi64_epi128(a, b, 0x10), 0x96);
  }
  F4 lanes() const {   // the top word folds into the middle, whose halves then join the others
    const F4 p = _mm512_set1_epi64(0x87);
    F4 s = _mm512_shuffle_epi32(add4(m, _mm512_clmulepi64_epi128(h, p, 0x01)), _MM_PERM_BADC);
    return add4(_mm512_mask_xor_epi64(l, 0xaa, l, s), _mm512_clmulepi64_epi128(add4(h, s), p, 0));
  }
  F total() const { F t[4]; store4(t, lanes()); return t[0] + t[1] + t[2] + t[3]; }
};
#endif
inline F4 mul4(F4 a, F4 b) { Sum4 s; s.add(a, b); return s.lanes(); }
inline F dot(const F* a, const F* b, size_t n) {
  Sum4 s; size_t i = 0;
  for (; i + 4 <= n; i += 4) s.add(load4(a + i), load4(b + i));
  F r = s.total();
  for (; i < n; i++) r += a[i] * b[i];
  return r;
}
/// o_i = c a_i
inline void scale(F* o, const F* a, F c, size_t n) {
  F4 k = spread4(c); size_t i = 0;
  for (; i + 4 <= n; i += 4) store4(o + i, mul4(load4(a + i), k));
  for (; i < n; i++) o[i] = a[i] * c;
}

/// least k with n <= 2^k
inline int lg(u64 n) { return n <= 1 ? 0 : 64 - __builtin_clzll(n - 1); }
/// Entry i < 2^n is c times the product over b < n of q_b if bit b of i is set, and of p_b if not. pwt takes p = 1, and eqt p = 1 + q.
inline Vec tens(const F* p, const F* q, F c, int n) {
  Vec e(size_t(1) << n); e[0] = c;
  for (int b = 0; b < n; b++) { size_t h = size_t(1) << b; scale(&e[h], &e[0], q[b], h); scale(&e[0], &e[0], p[b], h); }
  return e;
}
inline Vec pwt(const F* q, F c, int n) {
  Vec e(size_t(1) << n); e[0] = c;
  for (int b = 0; b < n; b++) scale(&e[size_t(1) << b], &e[0], q[b], size_t(1) << b);
  return e;
}
inline Vec eqt(const F* q, F c, int n) {
  Vec e(size_t(1) << n); e[0] = c;
  for (int b = 0; b < n; b++) { size_t h = size_t(1) << b; scale(&e[h], &e[0], q[b], h); for (size_t i = 0; i < h; i++) e[i] += e[h + i]; }
  return e;
}
/// s^n(x) for s(x) = x^2 + x, and the table c X_j(x), j < 2^n, where X_j is the product of s^b over the bits b of j
inline F sb(F x, int n) { while (n--) x = square(x) + x; return x; }
inline Vec Xt(F x, F c, int n) { F s[32]; for (int b = 0; b < n; b++, x = square(x) + x) s[b] = x; return pwt(s, c, n); }

/// An F2-linear map on F, by byte tables.
struct Lin {
  F t[16][256];
  Lin() {}
  explicit Lin(const F* images) {
    for (int p = 0; p < 16; p++) for (int b = 0; b < 8; b++) for (int i = 0; i < 1 << b; i++) t[p][(1 << b) + i] = t[p][i] + images[8 * p + b];
  }
  F operator()(F a) const { u8 s[16]; a.store(s); F r, q; for (int p = 0; p < 16; p += 2) r += t[p][s[p]], q += t[p + 1][s[p + 1]]; return r + q; }
};
/// The images of the inverse map; empty if there is none.
inline Vec invert(const F* images) {
  Vec a(images, images + 128), o(128);
  for (int i = 0; i < 128; i++) o[i] = F::x(i);
  for (int k = 0; k < 128; k++) {
    int p = k; while (p < 128 && !a[p].bit(k)) p++;
    if (p == 128) return {};
    std::swap(a[p], a[k]); std::swap(o[p], o[k]);
    for (int i = 0; i < 128; i++) if (i != k && a[i].bit(k)) a[i] += a[k], o[i] += o[k];
  }
  return o;
}
template <size_t n> Vec constants(const uint64_t (&w)[n][2]) { Vec r; for (auto& x : w) r.push_back(F(x[0], x[1])); return r; }
inline const Vec CB = constants(CB_WORDS), TF = constants(TF_WORDS), DB = constants(DB_WORDS), THS = constants(THS_WORDS), IO = constants(IO_WORDS),
  OI = constants(OI_WORDS), ZE = constants(ZE_WORDS), ZI = constants(ZI_WORDS), WC = constants(WC_WORDS), DUa = constants(DUa_WORDS), DUt = constants(DUt_WORDS);
/// iota and its inverse (the stages' field), phi and its inverse (the wallet proofs' tower basis), tf and its inverse (words of columns)
inline const Lin iota(IO.data()), iotaInv(OI.data()), phi(ZE.data()), phiInv(ZI.data()), tf(TF.data()), tfInv(invert(TF.data()).data());
inline F span(const Vec& c, u64 q) { F r; for (; q; q &= q - 1) r += c[__builtin_ctzll(q)]; return r; }
inline F om(u32 q) { return span(CB, q); }          // the block proof's points
inline F wt(u32 q) { return span(WC, q & 65535); }  // the wallet proofs' points
inline F sy(u32 n) { return span(ZE, n & 65535); }  // a 16-bit symbol
inline Lin frobMap(int n) { F im[128]; for (int i = 0; i < 128; i++) im[i] = frob(F::x(i), n); return Lin(im); }
inline const Lin frob32 = frobMap(32), frob64 = frobMap(64), frob96 = frobMap(96);
/// the trace to GF(2^32)
inline F trB(F a) { F b = a + frob64(a); return b + frob32(b); }

/// Keccak-p[1600, 12]; lane x + 5y.
using State = std::array<u64, 25>;
static const u64 RC[12] = {0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008};
static const int RO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
inline u64 rot(u64 x, int n) { return n ? x << n | x >> (64 - n) : x; }
inline State keccakLin(const State& a) {
  u64 c[5]; State b;
  for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  #pragma GCC unroll 25
  for (int j = 0; j < 25; j++) { int x = (j % 5 + 3 * (j / 5)) % 5, i = x + 5 * (j % 5); b[j] = rot(a[i] ^ c[(x + 4) % 5] ^ rot(c[(x + 1) % 5], 1), RO[i]); }
  return b;
}
inline State keccakChi(const State& b) {
  State a;
  #pragma GCC unroll 25
  for (int j = 0; j < 25; j++) a[j] = b[j] ^ (~b[j / 5 * 5 + (j + 1) % 5] & b[j / 5 * 5 + (j + 2) % 5]);
  return a;
}
/// the state before round r
inline State before(State a, int r) { for (int i = 0; i < r; i++) { a = keccakChi(keccakLin(a)); a[0] ^= RC[i]; } return a; }
inline State perm(const State& a) { return before(a, 12); }
/// The input at idle sites: its state after chi of round 3 is zero.
static const State IDLE = {0x96000c9d13b6aa74, 0xe7c4a1666f8fa544, 0xaa608fef64b54b78, 0x37698edc61f066b2, 0x4a506754e66cc15d, 0xa1f4170d40961ba7,
  0x1503f86c5ec7d7e5, 0xcecbbfe33fec521c, 0xb7d76fd6f3aa0904, 0x3992d9c0e69029cb, 0x6adac18e8a5581db, 0x5d98c6db065ba967, 0xf68289215e3a7ed0,
  0x40f2c38f67f8f793, 0x246105a9b4041648, 0xe256038bc0053bec, 0x728dcae74ea11c8c, 0x17ffaa63bc48a7b1, 0x4baa10be3c7f3854, 0xfd57fa7e02b10c44,
  0x447c45ef0cbc6b96, 0x1a2281bcac834de7, 0x3c0b70fd7c40a221, 0x3b26edaae6f473d0, 0xe1051f623b2f7abc};
/// Appends the inputs of all calls of TurboSHAKE256 (domain byte 1F) on s, and gives the last output.
inline State sponge(const u8* s, size_t n, std::vector<State>& calls) {
  State a{};
  for (size_t o = 0; o <= n; o += 136) {
    u8 b[136] = {}; size_t k = n - o < 136 ? n - o : 136;
    memcpy(b, s + o, k);
    if (k < 136) b[k] ^= 0x1F, b[135] ^= 0x80;
    for (int i = 0; i < 17; i++) { u64 w; memcpy(&w, b + 8 * i, 8); a[i] ^= w; }
    calls.push_back(a); a = perm(a);
  }
  return a;
}
}
