// immintrin.h: the x86 intrinsics that our provers use, on AArch64 with NEON and PMULL.
// With this folder on the include path, code written for SSE4, PCLMULQDQ and BMI2 compiles unchanged, and with -DNEON_AVX2 code for AVX2.
#pragma once
#include <arm_neon.h>
#include <stdint.h>
#include <stdlib.h>
typedef long long __m128i __attribute__((vector_size(16), may_alias));
typedef long long __m128i_u __attribute__((vector_size(16), may_alias, aligned(1)));
typedef long long __m256i __attribute__((vector_size(32), may_alias)); // the wider types, for code that splits them itself
typedef long long __m512i __attribute__((vector_size(64), may_alias));
typedef uint8_t __mmask8;
typedef uint16_t __mmask16;
typedef uint64_t __mmask64;
#define NEON_FN static inline __attribute__((always_inline))
#define NEON_2(name, type, op) NEON_FN __m128i name(__m128i a, __m128i b) { return (__m128i)op((type)a, (type)b); }
NEON_2(_mm_xor_si128, uint8x16_t, veorq_u8) NEON_2(_mm_and_si128, uint8x16_t, vandq_u8) NEON_2(_mm_or_si128, uint8x16_t, vorrq_u8)
NEON_2(_mm_add_epi8, uint8x16_t, vaddq_u8) NEON_2(_mm_add_epi16, uint16x8_t, vaddq_u16) NEON_2(_mm_add_epi32, uint32x4_t, vaddq_u32)
NEON_2(_mm_add_epi64, uint64x2_t, vaddq_u64) NEON_2(_mm_sub_epi8, uint8x16_t, vsubq_u8) NEON_2(_mm_sub_epi32, uint32x4_t, vsubq_u32)
NEON_2(_mm_sub_epi64, uint64x2_t, vsubq_u64) NEON_2(_mm_cmpeq_epi8, uint8x16_t, vceqq_u8) NEON_2(_mm_cmpeq_epi32, uint32x4_t, vceqq_u32)
NEON_2(_mm_cmpeq_epi64, uint64x2_t, vceqq_u64) NEON_2(_mm_cmpgt_epi8, int8x16_t, vcgtq_s8)
NEON_2(_mm_unpacklo_epi8, uint8x16_t, vzip1q_u8) NEON_2(_mm_unpackhi_epi8, uint8x16_t, vzip2q_u8)
NEON_2(_mm_unpacklo_epi16, uint16x8_t, vzip1q_u16) NEON_2(_mm_unpackhi_epi16, uint16x8_t, vzip2q_u16)
NEON_2(_mm_unpacklo_epi32, uint32x4_t, vzip1q_u32) NEON_2(_mm_unpackhi_epi32, uint32x4_t, vzip2q_u32)
NEON_2(_mm_unpacklo_epi64, uint64x2_t, vzip1q_u64) NEON_2(_mm_unpackhi_epi64, uint64x2_t, vzip2q_u64)
NEON_FN __m128i _mm_andnot_si128(__m128i a, __m128i b) { return (__m128i)vbicq_u8((uint8x16_t)b, (uint8x16_t)a); }
NEON_FN __m128i _mm_setzero_si128(void) { return (__m128i){0, 0}; }
NEON_FN __m128i _mm_set1_epi8(char x) { return (__m128i)vdupq_n_u8(x); }
NEON_FN __m128i _mm_set1_epi16(short x) { return (__m128i)vdupq_n_u16(x); }
NEON_FN __m128i _mm_set1_epi32(int x) { return (__m128i)vdupq_n_u32(x); }
NEON_FN __m128i _mm_set1_epi64x(long long x) { return (__m128i)vdupq_n_u64(x); }
NEON_FN __m128i _mm_set_epi64x(long long hi, long long lo) { return (__m128i){lo, hi}; }
NEON_FN __m128i _mm_set_epi32(int d, int c, int b, int a) { return (__m128i)(int32x4_t){a, b, c, d}; }
NEON_FN __m128i _mm_setr_epi32(int a, int b, int c, int d) { return (__m128i)(int32x4_t){a, b, c, d}; }
NEON_FN __m128i _mm_cvtsi64_si128(long long x) { return (__m128i){x, 0}; }
NEON_FN __m128i _mm_cvtsi32_si128(int x) { return (__m128i){(uint32_t)x, 0}; }
NEON_FN long long _mm_cvtsi128_si64(__m128i a) { return a[0]; }
NEON_FN int _mm_cvtsi128_si32(__m128i a) { return (int)a[0]; }
NEON_FN __m128i _mm_loadu_si128(const void *p) { return *(const __m128i_u *)p; }
NEON_FN __m128i _mm_load_si128(const void *p) { return *(const __m128i *)p; }
NEON_FN __m128i _mm_loadl_epi64(const void *p) { return (__m128i)vcombine_u8(vld1_u8((const uint8_t *)p), vdup_n_u8(0)); }
NEON_FN void _mm_storeu_si128(void *p, __m128i a) { *(__m128i_u *)p = a; }
NEON_FN void _mm_store_si128(void *p, __m128i a) { *(__m128i *)p = a; }
NEON_FN void _mm_stream_si128(void *p, __m128i a) { *(__m128i *)p = a; }
NEON_FN void _mm_storel_epi64(void *p, __m128i a) { vst1_u8((uint8_t *)p, vget_low_u8((uint8x16_t)a)); }
// TBL gives zero for an index above 15, so bits 4 to 6 are cleared unless NEON_CLEAN_INDEX promises that they are clear
#ifdef NEON_CLEAN_INDEX
NEON_2(_mm_shuffle_epi8, uint8x16_t, vqtbl1q_u8)
#else
NEON_FN __m128i _mm_shuffle_epi8(__m128i a, __m128i i) { return (__m128i)vqtbl1q_u8((uint8x16_t)a, vandq_u8((uint8x16_t)i, vdupq_n_u8(0x8f))); }
#endif
NEON_FN __m128i _mm_blendv_epi8(__m128i a, __m128i b, __m128i m) { return (__m128i)vbslq_u8(vcltzq_s8((int8x16_t)m), (uint8x16_t)b, (uint8x16_t)a); }
#define _mm_blend_epi16(a, b, m) ((__m128i)__builtin_shufflevector((uint16x8_t)(a), (uint16x8_t)(b), ((m) & 1) * 8, ((m) >> 1 & 1) * 8 + 1, \
    ((m) >> 2 & 1) * 8 + 2, ((m) >> 3 & 1) * 8 + 3, ((m) >> 4 & 1) * 8 + 4, ((m) >> 5 & 1) * 8 + 5, ((m) >> 6 & 1) * 8 + 6, ((m) >> 7 & 1) * 8 + 7))
NEON_FN int _mm_testz_si128(__m128i a, __m128i b) { return !vmaxvq_u32((uint32x4_t)(a & b)); }
NEON_FN int _mm_movemask_epi8(__m128i a) {
    uint8x16_t w = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128}, t = vandq_u8(vcltzq_s8((int8x16_t)a), w);
    return vaddv_u8(vget_low_u8(t)) | vaddv_u8(vget_high_u8(t)) << 8;
}
NEON_FN __m128i _mm_slli_epi64(__m128i a, int n) { return (__m128i)vshlq_u64((uint64x2_t)a, vdupq_n_s64(n)); }
NEON_FN __m128i _mm_srli_epi64(__m128i a, int n) { return (__m128i)vshlq_u64((uint64x2_t)a, vdupq_n_s64(-n)); }
NEON_FN __m128i _mm_slli_epi32(__m128i a, int n) { return (__m128i)vshlq_u32((uint32x4_t)a, vdupq_n_s32(n)); }
NEON_FN __m128i _mm_srli_epi32(__m128i a, int n) { return (__m128i)vshlq_u32((uint32x4_t)a, vdupq_n_s32(-n)); }
NEON_FN __m128i _mm_slli_epi16(__m128i a, int n) { return (__m128i)vshlq_u16((uint16x8_t)a, vdupq_n_s16(n)); }
NEON_FN __m128i _mm_srli_epi16(__m128i a, int n) { return (__m128i)vshlq_u16((uint16x8_t)a, vdupq_n_s16(-n)); }
#define _mm_srli_si128(a, n) ((__m128i)vextq_u8((uint8x16_t)(a), vdupq_n_u8(0), n))
#define _mm_slli_si128(a, n) ((__m128i)vextq_u8(vdupq_n_u8(0), (uint8x16_t)(a), 16 - (n)))
#define _mm_bsrli_si128 _mm_srli_si128
#define _mm_bslli_si128 _mm_slli_si128
#define _mm_alignr_epi8(a, b, n) ((n) == 16 ? (__m128i)(a) : (__m128i)vextq_u8((uint8x16_t)(b), (uint8x16_t)(a), (n) & 15))
#define _mm_extract_epi64(a, i) ((long long)((__m128i)(a))[i])
#define _mm_extract_epi32(a, i) ((int)((int32x4_t)(a))[i])
#define _mm_insert_epi64(a, x, i) ((__m128i)vsetq_lane_u64(x, (uint64x2_t)(a), i))
#define _mm_shuffle_epi32(a, m) ((__m128i)__builtin_shufflevector((uint32x4_t)(a), (uint32x4_t)(a), (m) & 3, (m) >> 2 & 3, (m) >> 4 & 3, (m) >> 6 & 3))
#ifdef NEON_NO_CLMUL // from products of bytes (Camara, Gouvea, Lopez and Dahab), for cores without the 64-bit instruction
NEON_FN uint8x16_t neon_unwrap(uint8x16_t t, uint64_t keep) { // products that wrapped around move to the other word
    uint64x1_t lo = vget_low_u64((uint64x2_t)t), hi = vget_high_u64((uint64x2_t)t), h = hi & vcreate_u64(keep);
    return (uint8x16_t)vcombine_u64(lo ^ hi ^ h, h);
}
NEON_FN __m128i _mm_clmulepi64_si128(__m128i x, __m128i y, int m) {
    poly8x8_t a = (poly8x8_t)vcreate_u64(x[m & 1]), b = (poly8x8_t)vcreate_u64(y[m >> 4 & 1]);
#define NEON_MUL(p, q) (uint8x16_t) vmull_p8(p, q)
    uint8x16_t t1 = neon_unwrap(NEON_MUL(vext_p8(a, a, 1), b) ^ NEON_MUL(a, vext_p8(b, b, 1)), 0x0000ffffffffffff),
               t2 = neon_unwrap(NEON_MUL(vext_p8(a, a, 2), b) ^ NEON_MUL(a, vext_p8(b, b, 2)), 0x00000000ffffffff),
               t3 = neon_unwrap(NEON_MUL(vext_p8(a, a, 3), b) ^ NEON_MUL(a, vext_p8(b, b, 3)), 0x000000000000ffff),
               t4 = neon_unwrap(NEON_MUL(a, vext_p8(b, b, 4)), 0);
    return (__m128i)(NEON_MUL(a, b) ^ vextq_u8(t1, t1, 15) ^ vextq_u8(t2, t2, 14) ^ vextq_u8(t3, t3, 13) ^ vextq_u8(t4, t4, 12));
}
#else
NEON_FN __m128i _mm_clmulepi64_si128(__m128i a, __m128i b, int m) {
    if ((m & 0x11) == 0x11) return (__m128i)vreinterpretq_u64_p128(vmull_high_p64((poly64x2_t)a, (poly64x2_t)b));
    // where the halves differ, b is the one that is moved: it is usually a constant of the loop
    if (m & 1) return (__m128i)vreinterpretq_u64_p128(vmull_high_p64((poly64x2_t)a, vdupq_laneq_p64((poly64x2_t)b, 0)));
    return (__m128i)vreinterpretq_u64_p128(vmull_p64((poly64_t)a[0], (poly64_t)b[m >> 4 & 1]));
}
#endif
enum { _MM_HINT_T0 = 3, _MM_HINT_T1 = 2, _MM_HINT_T2 = 1, _MM_HINT_NTA = 0 };
#define _mm_prefetch(p, hint) __builtin_prefetch(p, 0, hint)
NEON_FN void _mm_sfence(void) {}
NEON_FN uint64_t _pdep_u64(uint64_t x, uint64_t m) {
    uint64_t r = 0;
    for (; m; m &= m - 1, x >>= 1) r |= m & -m & -(x & 1);
    return r;
}
NEON_FN uint64_t _pext_u64(uint64_t x, uint64_t m) {
    uint64_t r = 0;
    for (uint64_t b = 1; m; m &= m - 1, b += b) r |= b & -(uint64_t) !!(x & m & -m);
    return r;
}
NEON_FN void *_mm_malloc(size_t n, size_t a) { return aligned_alloc(a, (n + a - 1) / a * a); }
NEON_FN void _mm_free(void *p) { free(p); }
#ifdef NEON_AVX2
#include "avx2_on_neon.h"
#endif
