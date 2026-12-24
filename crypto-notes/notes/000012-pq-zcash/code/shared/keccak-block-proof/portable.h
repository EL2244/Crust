// portable.h: byte maps, and what stands in for AVX-512 and GFNI on processors that have only AVX2 and PCLMULQDQ. build.sh includes it first in that case.
#pragma once
#if !defined(__GFNI__) || !defined(__AVX512VBMI__)
#define BLOCK_PORTABLE
#include "../../systems/logged-design/chain/avx2.h"
// GCC moves halves best through a union.
union PortHalves { w2V_ v; w2H_ h[2]; };
w2I_ w2H_ portLow(w2V_ a) { PortHalves u = {a}; return u.h[0]; }
w2I_ w2H_ portHigh(w2V_ a) { PortHalves u = {a}; return u.h[1]; }
w2I_ w2V_ portJoin(w2H_ a, w2H_ b) { PortHalves u; u.h[0] = a; u.h[1] = b; return u.v; }
#define w2LO portLow
#define w2HI portHigh
#define w2CT portJoin
#define PORT_HALVES(f, a, b) ({ w2V_ x_ = (w2V_)(a), y_ = (w2V_)(b); w2CT(f(w2LO(x_), w2LO(y_)), f(w2HI(x_), w2HI(y_))); })
#undef _mm512_inserti32x4
#undef _mm_gf2p8affine_epi64_epi8
#define _mm512_unpacklo_epi16(a, b) PORT_HALVES(_mm256_unpacklo_epi16, a, b)
#define _mm512_unpackhi_epi16(a, b) PORT_HALVES(_mm256_unpackhi_epi16, a, b)
#define _mm512_store_si512 _mm512_storeu_si512
#define _mm512_inserti32x4(a, b, k) ({ w2V_ x_ = (a); (k) < 2 ? w2CT(_mm256_inserti128_si256(w2LO(x_), b, (k) & 1), w2HI(x_)) : w2CT(w2LO(x_), _mm256_inserti128_si256(w2HI(x_), b, (k) & 1)); })
#define _mm512_set_epi32(p, o, n, m, l, k, j, i, h, g, f, e, d, c, b, a) w2s32_(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p)
#define _mm512_permutexvar_epi32 w2p32_
#define _mm512_cvtepi32_epi8(a) ({ w2V_ x_ = (a); w2H_ m_ = _mm256_set1_epi32(255), s_ = _mm256_packus_epi32(w2LO(x_) & m_, w2HI(x_) & m_); \
  s_ = _mm256_permute4x64_epi64(s_, 0xd8); _mm_packus_epi16(_mm256_castsi256_si128(s_), _mm256_extracti128_si256(s_, 1)); })
#define _mm_gf2p8affine_epi64_epi8(x, a, c) _mm256_castsi256_si128(w2ga_(_mm256_castsi128_si256(x), _mm256_castsi128_si256(a), c))
#endif
#include <immintrin.h>
#include <cstdint>
#define BLOCK_INLINE inline __attribute__((always_inline))
namespace block {
/// The matrix operand of gf2p8affineqb for the map that sends bit k to image[k].
inline uint64_t byteMatrix(const uint8_t* image) {
  uint64_t m = 0;
  for (int i = 0; i < 8; i++) for (int k = 0; k < 8; k++) m |= uint64_t(image[k] >> i & 1) << (8 * (7 - i) + k);
  return m;
}
/// A linear map on bytes. Maps add word by word.
#ifndef BLOCK_PORTABLE
using ByteMap = uint64_t;
inline ByteMap byteMap(const uint8_t* image) { return byteMatrix(image); }
BLOCK_INLINE __m512i mapBytes(__m512i x, ByteMap m) { return _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(m), 0); }
BLOCK_INLINE __m256i mapBytes(__m256i x, ByteMap m) { return _mm256_gf2p8affine_epi64_epi8(x, _mm256_set1_epi64x(m), 0); }
#else
struct alignas(32) ByteMap { uint8_t low[16], high[16]; };   // the images of the two halves of a byte
inline ByteMap byteMap(const uint8_t* image) {
  ByteMap m = {};
  for (int v = 0; v < 16; v++) for (int k = 0; k < 4; k++) if (v >> k & 1) m.low[v] ^= image[k], m.high[v] ^= image[4 + k];
  return m;
}
BLOCK_INLINE __m256i mapBytes(__m256i x, const ByteMap& m) {
  const __m256i f = _mm256_set1_epi8(15), lo = _mm256_broadcastsi128_si256(*(const __m128i*)m.low), hi = _mm256_broadcastsi128_si256(*(const __m128i*)m.high);
  return _mm256_shuffle_epi8(lo, x & f) ^ _mm256_shuffle_epi8(hi, _mm256_srli_epi16(x, 4) & f);
}
BLOCK_INLINE __m512i mapBytes(__m512i x, const ByteMap& m) { return w2CT(mapBytes(w2LO(x), m), mapBytes(w2HI(x), m)); }
#endif
}
