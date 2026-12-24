// Forced include for the portable verifier: the 512- and 256-bit intrinsics that it uses, on 128-bit registers.
// Needs SSE4.1 and PCLMULQDQ.
#include <immintrin.h>
#include <string.h>
typedef union {
  __m512i v;
  __m128i q[4];
  long long w[8];
} P512;
typedef union {
  __m256i v;
  __m128i q[2];
} P256;
typedef unsigned P32 __attribute__((vector_size(64)));
typedef unsigned long long P64 __attribute__((vector_size(64)));
#define P_INLINE static inline __attribute__((always_inline))
#define Q(x, k) (((P512){.v = (x)}).q[k])
#define EACH(e) \
  ({ \
    P512 r_; \
    _Pragma("GCC unroll 4") for (int k = 0; k < 4; k++) r_.q[k] = e; \
    r_.v; \
  })
#define EACH1(x, e) ({ P512 a = {.v = (x)}; EACH(e); })
#define P_OP2(name, e) \
  P_INLINE __m512i name(__m512i x, __m512i y) { \
    P512 a = {.v = x}, b = {.v = y}; \
    return EACH(e); \
  }
P_OP2(p_clmul0, _mm_clmulepi64_si128(a.q[k], b.q[k], 0))
P_OP2(p_clmul1, _mm_clmulepi64_si128(a.q[k], b.q[k], 1))
P_OP2(p_clmul16, _mm_clmulepi64_si128(a.q[k], b.q[k], 16))
P_OP2(p_clmul17, _mm_clmulepi64_si128(a.q[k], b.q[k], 17))
P_OP2(p_lo32, _mm_unpacklo_epi32(a.q[k], b.q[k]))
P_OP2(p_hi32, _mm_unpackhi_epi32(a.q[k], b.q[k]))
P_OP2(p_lo64, _mm_unpacklo_epi64(a.q[k], b.q[k]))
P_OP2(p_hi64, _mm_unpackhi_epi64(a.q[k], b.q[k]))
P_INLINE __m512i p_left8(__m512i x) { return EACH1(x, _mm_slli_si128(a.q[k], 8)); }
P_INLINE __m512i p_right8(__m512i x) { return EACH1(x, _mm_srli_si128(a.q[k], 8)); }
P_INLINE __m512i p_broadcast(__m128i x) { return EACH(x); }
P_INLINE __m512i p_insert(__m512i x, int mask, __m128i y) { return EACH1(x, mask >> 4 * k & 1 ? y : a.q[k]); }
P_INLINE __m512i p_shuffle(__m512i x, __m512i y, int i) {
  P512 a = {.v = x}, b = {.v = y};
  return EACH((k < 2 ? a : b).q[i >> 2 * k & 3]);
}
P_INLINE __m512i p_load(const void *p) { return EACH(_mm_loadu_si128((const __m128i *)p + k)); }
P_INLINE void p_store(void *p, __m512i x) {
  P512 a = {.v = x};
  _Pragma("GCC unroll 4") for (int k = 0; k < 4; k++) _mm_storeu_si128((__m128i *)p + k, a.q[k]);
}
P_INLINE int p_nonzero(__m512i x) {
  P512 a = {.v = x};
  int m = 0;
  for (int k = 0; k < 8; k++) m |= !!a.w[k] << k;
  return m;
}
#undef _mm512_clmulepi64_epi128
#undef _mm512_bslli_epi128
#undef _mm512_bsrli_epi128
#undef _mm512_shuffle_i32x4
#undef _mm512_shuffle_i64x2
#undef _mm512_ror_epi32
#undef _mm512_ternarylogic_epi64
#undef _mm512_extracti64x4_epi64
#undef _mm256_ternarylogic_epi64
#undef _mm256_extracti128_si256
#undef _mm512_setr_epi32
#define _mm512_clmulepi64_epi128(a, b, i) \
  ((i) == 0 ? p_clmul0(a, b) : (i) == 1 ? p_clmul1(a, b) : (i) == 16 ? p_clmul16(a, b) : p_clmul17(a, b))
#define _mm512_bslli_epi128(a, eight) p_left8(a)
#define _mm512_bsrli_epi128(a, eight) p_right8(a)
#define _mm512_broadcast_i32x4 p_broadcast
#define _mm512_mask_broadcast_i32x4 p_insert
#define _mm512_shuffle_i32x4 p_shuffle
#define _mm512_shuffle_i64x2 p_shuffle
#define _mm512_unpacklo_epi32 p_lo32
#define _mm512_unpackhi_epi32 p_hi32
#define _mm512_unpacklo_epi64 p_lo64
#define _mm512_unpackhi_epi64 p_hi64
#define _mm512_loadu_si512 p_load
#define _mm512_storeu_si512 p_store
#define _mm512_setzero_si512() ((__m512i){0})
#define _mm512_set1_epi64(x) p_broadcast(_mm_set1_epi64x(x))
#define _mm512_set1_epi32(x) p_broadcast(_mm_set1_epi32(x))
#define _mm512_setr_epi32(...) ((__m512i)(P32){__VA_ARGS__})
#define _mm512_xor_si512(a, b) ((a) ^ (b))
#define _mm512_add_epi32(a, b) ((__m512i)((P32)(a) + (P32)(b)))
#define _mm512_ror_epi32(a, n) ({ P32 x_ = (P32)(a); (__m512i)(x_ >> (n) | x_ << 32 - (n)); })
#define _mm512_ternarylogic_epi64(a, b, c, xor3) ((a) ^ (b) ^ (c))
#define _mm512_test_epi64_mask(a, b) p_nonzero((a) & (b))
#define _mm512_castsi512_si256(a) (((P256){.q = {Q(a, 0), Q(a, 1)}}).v)
#define _mm512_extracti64x4_epi64(a, one) (((P256){.q = {Q(a, 2), Q(a, 3)}}).v)
#define _mm256_xor_si256(a, b) ((a) ^ (b))
#define _mm256_castsi256_si128(a) (((P256){.v = (a)}).q[0])
#define _mm256_extracti128_si256(a, i) (((P256){.v = (a)}).q[i])
#undef _mm256_set_m128i
#define _mm256_set_m128i(h, l) (((P256){.q = {l, h}}).v)
#define _mm256_set1_epi64x(x) ((__m256i){x, x, x, x})
#define _mm256_ternarylogic_epi64(a, b, c, xor_and) ((a) ^ (b) & (c))
