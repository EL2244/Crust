// blake3_lanes.h: BLAKE3 compression on LB lanes (1 plain C, 4 NEON or SSE, 8 AVX2); word loads with transposition. ISA: 'c','s','a','n'.
#pragma once
#include <stdint.h>
#include <string.h>
#ifndef ISA
#if defined(__AVX2__)
#define ISA 'a'
#elif defined(__SSE4_1__)
#define ISA 's'
#elif defined(__ARM_NEON)
#define ISA 'n'
#else
#define ISA 'c'
#endif
#endif
#if ISA == 'n'
#include <arm_neon.h>
#elif ISA != 'c'
#include <immintrin.h>
#endif
#define AI static inline __attribute__((always_inline))
#define NI static __attribute__((noinline, unused))
#define UR _Pragma("GCC unroll 64")
namespace bv {
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
#if ISA == 'c'
enum { LB = 1 };
typedef u32 U;
AI U sp(u32 x) { return x; }
template <int k> AI U rr(U x) { return x >> k | x << (32 - k); }
#else
enum { LB = ISA == 'a' ? 8 : 4 };
typedef u32 U __attribute__((vector_size(4 * LB)));
AI U sp(u32 x) { return U{} + x; }
template <int k> AI U rr(U x) {
#if ISA == 'n'
  if (k == 16) return (U)vrev32q_u16((uint16x8_t)x);
  if (k == 8) return (U)vqtbl1q_u8((uint8x16_t)x, uint8x16_t{1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12});
  return (U)vsriq_n_u32(vshlq_n_u32((uint32x4_t)x, 32 - k), (uint32x4_t)x, k);
#elif ISA == 'a'
  if (k == 16)
    return (U)_mm256_shuffle_epi8((__m256i)x, _mm256_setr_epi8(2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 2,
                                                               3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13));
  if (k == 8)
    return (U)_mm256_shuffle_epi8((__m256i)x, _mm256_setr_epi8(1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 1,
                                                               2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12));
  return x >> k | x << (32 - k);
#else
  if (k == 16)
    return (U)_mm_shuffle_epi8((__m128i)x, _mm_setr_epi8(2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13));
  if (k == 8)
    return (U)_mm_shuffle_epi8((__m128i)x, _mm_setr_epi8(1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12));
  return x >> k | x << (32 - k);
#endif
}
#endif
struct WV {
  U x[8];
}; // one 32-byte word on each lane
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                          0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static long ncmp; // compressions x lanes
// o = compress(cv, a | b, counter t < 2^32, len, flags); len and flags may differ by lane; o may be cv
NI void cmp(WV &o, const WV &cv, const WV &a, const WV &b, U t, U len, U fl) {
  static constexpr u8 S[7][16] = {
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
      {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
      {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
      {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
  ncmp += LB;
  U v[16];
  UR for (int i = 0; i < 8; i++) v[i] = cv.x[i];
  UR for (int i = 0; i < 4; i++) v[8 + i] = sp(IV[i]);
  v[12] = t;
  v[13] = sp(0);
  v[14] = len;
  v[15] = fl;
#define BM_(i) (S[r][i] < 8 ? a.x[S[r][i] & 7] : b.x[S[r][i] & 7])
#define B4_(E)                                                                                                         \
  UR for (int j = 0; j < 4; j++) {                                                                                     \
    U &A = v[j], &B = v[4 + (j + e & 3)], &C = v[8 + (j + 2 * e & 3)], &D = v[12 + (j + 3 * e & 3)];                   \
    E;                                                                                                                 \
  }
  UR for (int r = 0; r < 7; r++) UR for (int e = 0; e < 2; e++){
      B4_(A += BM_(8 * e + 2 * j)) B4_(A += B) B4_(D = rr<16>(D ^ A)) B4_(C += D) B4_(B = rr<12>(B ^ C))
          B4_(A += BM_(8 * e + 2 * j + 1)) B4_(A += B) B4_(D = rr<8>(D ^ A)) B4_(C += D)
              B4_(B = rr<7>(B ^ C))} UR for (int i = 0; i < 8; i++) o.x[i] = v[i] ^ v[i + 8];
}
#if ISA == 'n'
AI void tr4(U *x) {
  uint32x4_t a = vtrn1q_u32(x[0], x[1]), b = vtrn2q_u32(x[0], x[1]), c = vtrn1q_u32(x[2], x[3]),
             d = vtrn2q_u32(x[2], x[3]);
  x[0] = (U)vtrn1q_u64((uint64x2_t)a, (uint64x2_t)c);
  x[1] = (U)vtrn1q_u64((uint64x2_t)b, (uint64x2_t)d);
  x[2] = (U)vtrn2q_u64((uint64x2_t)a, (uint64x2_t)c);
  x[3] = (U)vtrn2q_u64((uint64x2_t)b, (uint64x2_t)d);
}
#elif ISA == 's'
AI void tr4(U *x) {
  __m128i a = _mm_unpacklo_epi32((__m128i)x[0], (__m128i)x[1]), b = _mm_unpackhi_epi32((__m128i)x[0], (__m128i)x[1]),
          c = _mm_unpacklo_epi32((__m128i)x[2], (__m128i)x[3]), d = _mm_unpackhi_epi32((__m128i)x[2], (__m128i)x[3]);
  x[0] = (U)_mm_unpacklo_epi64(a, c);
  x[1] = (U)_mm_unpackhi_epi64(a, c);
  x[2] = (U)_mm_unpacklo_epi64(b, d);
  x[3] = (U)_mm_unpackhi_epi64(b, d);
}
#elif ISA == 'a'
AI void tr4(U *x) {
  __m256i a = _mm256_unpacklo_epi32((__m256i)x[0], (__m256i)x[1]),
          b = _mm256_unpackhi_epi32((__m256i)x[0], (__m256i)x[1]),
          c = _mm256_unpacklo_epi32((__m256i)x[2], (__m256i)x[3]),
          d = _mm256_unpackhi_epi32((__m256i)x[2], (__m256i)x[3]);
  x[0] = (U)_mm256_unpacklo_epi64(a, c);
  x[1] = (U)_mm256_unpackhi_epi64(a, c);
  x[2] = (U)_mm256_unpacklo_epi64(b, d);
  x[3] = (U)_mm256_unpackhi_epi64(b, d);
}
#endif
// the word at p[lane] + off, and back
AI WV ldw(const u8 *const *p, long off) {
  WV o;
#if ISA == 'c'
  memcpy(&o, p[0] + off, 32);
#else
  UR for (int h = 0; h < 2; h++) {
    UR for (int i = 0; i < 4; i++)
#if ISA == 'a'
        o.x[4 * h + i] =
        (U)_mm256_inserti128_si256(_mm256_castsi128_si256(_mm_loadu_si128((__m128i *)(p[i] + off + 16 * h))),
                                   _mm_loadu_si128((__m128i *)(p[i + 4] + off + 16 * h)), 1);
#else
        memcpy(&o.x[4 * h + i], p[i] + off + 16 * h, 16);
#endif
    tr4(o.x + 4 * h);
  }
#endif
  return o;
}
AI void stw(WV w, u8 *const *p, long off) {
#if ISA == 'c'
  memcpy(p[0] + off, &w, 32);
#else
  UR for (int h = 0; h < 2; h++) {
    tr4(w.x + 4 * h);
    UR for (int i = 0; i < LB; i++) memcpy(p[i] + off + 16 * h, (u8 *)&w.x[4 * h + i % 4] + i / 4 * 16, 16);
  }
#endif
}
AI WV spw(const void *p) {
  u32 t[8];
  memcpy(t, p, 32);
  WV o;
  UR for (int i = 0; i < 8; i++) o.x[i] = sp(t[i]);
  return o;
}
AI WV operator^(const WV &a, const WV &b) {
  WV o;
  UR for (int i = 0; i < 8; i++) o.x[i] = a.x[i] ^ b.x[i];
  return o;
}
} // namespace bv
