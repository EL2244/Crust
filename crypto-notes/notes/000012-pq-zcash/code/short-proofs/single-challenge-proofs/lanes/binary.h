// The field F = GF(2)[Y]/Phi_L, held as polynomials modulo Y^L - 1, one element or eight at once.
#pragma once
#include <immintrin.h>
#include "../common/keccak.h"
struct Wide1 { __m128i p; };
struct Wide8 { __m512i even, odd; };
static inline Wide1 clmul(u64 a, u64 b) { return {_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0)}; }
static inline Wide8 clmul(U8x a, U8x b) { return {_mm512_clmulepi64_epi128((__m512i)a, (__m512i)b, 0), _mm512_clmulepi64_epi128((__m512i)a, (__m512i)b, 0x11)}; }
static inline Wide1 operator^(Wide1 a, Wide1 b) { return {_mm_xor_si128(a.p, b.p)}; }
static inline Wide8 operator^(Wide8 a, Wide8 b) { return {_mm512_xor_si512(a.even, b.even), _mm512_xor_si512(a.odd, b.odd)}; }
static inline u64 low(Wide1 a) { return _mm_cvtsi128_si64(a.p); }
static inline u64 high(Wide1 a) { return _mm_extract_epi64(a.p, 1); }
static inline U8x low(Wide8 a) { return (U8x)_mm512_unpacklo_epi64(a.even, a.odd); }
static inline U8x high(Wide8 a) { return (U8x)_mm512_unpackhi_epi64(a.even, a.odd); }

template <int L, class T> struct Fe {
  static constexpr int S = L - 128; static constexpr u64 TOP = (1ULL << S) - 1;
  T w[3];
  static Fe bit(u64 b) { return {{T{} + b, T{}, T{}}}; }
  Fe operator+(const Fe& b) const { return {{w[0] ^ b.w[0], w[1] ^ b.w[1], w[2] ^ b.w[2]}}; }
  Fe operator*(const Fe& b) const {
    auto p0 = clmul(w[0], b.w[0]), p1 = clmul(w[0], b.w[1]) ^ clmul(w[1], b.w[0]);
    auto p2 = clmul(w[0], b.w[2]) ^ clmul(w[1], b.w[1]) ^ clmul(w[2], b.w[0]);
    auto p3 = clmul(w[1], b.w[2]) ^ clmul(w[2], b.w[1]), p4 = clmul(w[2], b.w[2]);
    T r2 = high(p1) ^ low(p2), r3 = high(p2) ^ low(p3), r4 = high(p3) ^ low(p4), r5 = high(p4);
    return {{low(p0) ^ r2 >> S ^ r3 << (64 - S), high(p0) ^ low(p1) ^ r3 >> S ^ r4 << (64 - S), (r2 & TOP) ^ r4 >> S ^ r5 << (64 - S)}};
  }
  Fe timesY() const { return {{w[0] << 1 | w[2] >> (S - 1), w[1] << 1 | w[0] >> 63, (w[2] << 1 & TOP) | w[1] >> 63}}; }
  Fe complement() const { return {{~w[0], ~w[1], w[2] ^ TOP}}; }
  // The rest is for single elements.
  Fe canonical() const { return w[2] >> (S - 1) ? complement() : *this; }  // coordinates in the basis 1, Y, ..., Y^(L-2)
  int weight() const { return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]); }
  Fe even() const { return weight() & 1 ? complement() : *this; }
  bool zero() const { Fe c = canonical(); return !(c.w[0] | c.w[1] | c.w[2]); }
  int coef(int i) const { return w[i >> 6] >> (i & 63) & 1; }
  void set(int i, u64 b) { w[i >> 6] |= b << (i & 63); }
  Fe inverse() const { Fe r = bit(1), s = *this; for (int i = 1; i < L - 1; i++) s = s * s, r = r * s; return r; }
  template <class G> static Fe random(G& g) { return {{g.next(), g.next(), g.next() & TOP >> 1}}; }
};
