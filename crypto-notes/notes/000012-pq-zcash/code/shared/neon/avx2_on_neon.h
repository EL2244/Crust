// avx2_on_neon.h: the AVX2 intrinsics that our provers use, each on two NEON registers. Included by immintrin.h.
typedef float __m256 __attribute__((vector_size(32)));
typedef double __m256d __attribute__((vector_size(32)));
typedef long long __m256i_u __attribute__((vector_size(32), may_alias, aligned(1)));
NEON_FN __m128i _mm256_castsi256_si128(__m256i a) { return __builtin_shufflevector(a, a, 0, 1); }
NEON_FN __m128i neon_high(__m256i a) { return __builtin_shufflevector(a, a, 2, 3); }
NEON_FN __m256i _mm256_set_m128i(__m128i hi, __m128i lo) { return __builtin_shufflevector(lo, hi, 0, 1, 2, 3); }
#define NEON_LO _mm256_castsi256_si128
#define _mm256_extracti128_si256(a, i) ((i) ? neon_high(a) : NEON_LO(a))
#define NEON_WIDE(name) NEON_FN __m256i _mm256_##name(__m256i a, __m256i b) { return _mm256_set_m128i(_mm_##name(neon_high(a), neon_high(b)), _mm_##name(NEON_LO(a), NEON_LO(b))); }
#define NEON_SHIFT(name) NEON_FN __m256i _mm256_##name(__m256i a, int n) { return _mm256_set_m128i(_mm_##name(neon_high(a), n), _mm_##name(NEON_LO(a), n)); }
#define NEON_SPLAT(name, type) NEON_FN __m256i _mm256_##name(type x) { __m128i a = _mm_##name(x); return _mm256_set_m128i(a, a); }
NEON_2(_mm_adds_epu8, uint8x16_t, vqaddq_u8) NEON_2(_mm_min_epu8, uint8x16_t, vminq_u8) NEON_2(_mm_cmpeq_epi16, uint16x8_t, vceqq_u16)
NEON_2(_mm_cmpgt_epi64, int64x2_t, vcgtq_s64)
NEON_FN __m128i _mm_sllv_epi64(__m128i a, __m128i n) { return (__m128i)vshlq_u64((uint64x2_t)a, (int64x2_t)n); } // counts of at most 64
NEON_FN __m128i _mm_srlv_epi64(__m128i a, __m128i n) { return (__m128i)vshlq_u64((uint64x2_t)a, vnegq_s64((int64x2_t)n)); }
NEON_FN __m128i _mm_packs_epi16(__m128i a, __m128i b) { return (__m128i)vqmovn_high_s16(vqmovn_s16((int16x8_t)a), (int16x8_t)b); }
NEON_FN __m128i _mm_packus_epi16(__m128i a, __m128i b) { return (__m128i)vqmovun_high_s16(vqmovun_s16((int16x8_t)a), (int16x8_t)b); }
#define _mm_setr_epi8(...) ((__m128i)(int8x16_t){__VA_ARGS__})
#define _mm_blend_epi32(a, b, m) ((__m128i)__builtin_shufflevector((uint32x4_t)(a), (uint32x4_t)(b), ((m) & 1) * 4, ((m) >> 1 & 1) * 4 + 1, ((m) >> 2 & 1) * 4 + 2, ((m) >> 3 & 1) * 4 + 3))
NEON_WIDE(add_epi32) NEON_WIDE(add_epi64) NEON_WIDE(sub_epi8) NEON_WIDE(sub_epi64) NEON_WIDE(adds_epu8) NEON_WIDE(min_epu8) NEON_WIDE(shuffle_epi8)
NEON_WIDE(cmpeq_epi8) NEON_WIDE(cmpeq_epi16) NEON_WIDE(cmpeq_epi32) NEON_WIDE(cmpeq_epi64) NEON_WIDE(cmpgt_epi64) NEON_WIDE(sllv_epi64) NEON_WIDE(srlv_epi64)
NEON_WIDE(unpacklo_epi8) NEON_WIDE(unpackhi_epi8) NEON_WIDE(unpacklo_epi16) NEON_WIDE(unpackhi_epi16) NEON_WIDE(unpacklo_epi32) NEON_WIDE(unpackhi_epi32)
NEON_WIDE(unpacklo_epi64) NEON_WIDE(unpackhi_epi64) NEON_WIDE(packs_epi16) NEON_WIDE(packus_epi16)
NEON_SHIFT(slli_epi16) NEON_SHIFT(slli_epi32) NEON_SHIFT(slli_epi64) NEON_SHIFT(srli_epi16) NEON_SHIFT(srli_epi32) NEON_SHIFT(srli_epi64)
NEON_SPLAT(set1_epi8, char) NEON_SPLAT(set1_epi16, short) NEON_SPLAT(set1_epi32, int) NEON_SPLAT(set1_epi64x, long long)
NEON_FN __m256i _mm256_and_si256(__m256i a, __m256i b) { return a & b; }
NEON_FN __m256i _mm256_or_si256(__m256i a, __m256i b) { return a | b; }
NEON_FN __m256i _mm256_xor_si256(__m256i a, __m256i b) { return a ^ b; }
NEON_FN __m256i _mm256_andnot_si256(__m256i a, __m256i b) { return ~a & b; }
NEON_FN __m256i _mm256_setzero_si256(void) { return (__m256i){0, 0, 0, 0}; }
NEON_FN __m256i _mm256_broadcastsi128_si256(__m128i a) { return _mm256_set_m128i(a, a); }
NEON_FN __m256i _mm256_loadu_si256(const void *p) { return *(const __m256i_u *)p; }
NEON_FN void _mm256_storeu_si256(void *p, __m256i a) { *(__m256i_u *)p = a; }
NEON_FN void _mm256_stream_si256(void *p, __m256i a) { *(__m256i_u *)p = a; }
typedef int32_t neon_i32x8 __attribute__((vector_size(32)));
typedef int8_t neon_i8x32 __attribute__((vector_size(32)));
NEON_FN __m256i _mm256_setr_epi64x(long long a, long long b, long long c, long long d) { return (__m256i){a, b, c, d}; }
#define _mm256_setr_epi32(...) ((__m256i)(neon_i32x8){__VA_ARGS__})
#define _mm256_setr_epi8(...) ((__m256i)(neon_i8x32){__VA_ARGS__})
#define _mm256_alignr_epi8(a, b, n) _mm256_set_m128i(_mm_alignr_epi8(neon_high(a), neon_high(b), n), _mm_alignr_epi8(NEON_LO(a), NEON_LO(b), n))
#define _mm256_permute4x64_epi64(a, m) ({ __m256i a_ = (a); __builtin_shufflevector(a_, a_, (m) & 3, (m) >> 2 & 3, (m) >> 4 & 3, (m) >> 6 & 3); })
#define _mm256_permute2x128_si256(a, b, m) ((__m256i)__builtin_shufflevector((__m256i)(a), (__m256i)(b), ((m) & 3) * 2, ((m) & 3) * 2 + 1, ((m) >> 4 & 3) * 2, ((m) >> 4 & 3) * 2 + 1))
#define _mm256_shuffle_ps(a, b, m) ((__m256)__builtin_shufflevector((__m256)(a), (__m256)(b), (m) & 3, (m) >> 2 & 3, 8 + ((m) >> 4 & 3), 8 + ((m) >> 6 & 3), \
    4 + ((m) & 3), 4 + ((m) >> 2 & 3), 12 + ((m) >> 4 & 3), 12 + ((m) >> 6 & 3)))
NEON_FN __m256i _mm256_permutevar8x32_epi32(__m256i a, __m256i i) {
    neon_i32x8 x = (neon_i32x8)a, k = (neon_i32x8)i; // a constant index becomes fixed shuffles
    return (__m256i)(neon_i32x8){x[k[0] & 7], x[k[1] & 7], x[k[2] & 7], x[k[3] & 7], x[k[4] & 7], x[k[5] & 7], x[k[6] & 7], x[k[7] & 7]};
}
NEON_FN __m256i _mm256_cvtepu8_epi16(__m128i a) { return _mm256_set_m128i((__m128i)vmovl_high_u8((uint8x16_t)a), (__m128i)vmovl_u8(vget_low_u8((uint8x16_t)a))); }
NEON_FN __m256i _mm256_cvtepu16_epi64(__m128i a) { uint16x8_t x = (uint16x8_t)a; return (__m256i){x[0], x[1], x[2], x[3]}; }
NEON_FN int _mm256_movemask_epi8(__m256i a) { return _mm_movemask_epi8(NEON_LO(a)) | (unsigned)_mm_movemask_epi8(neon_high(a)) << 16; }
NEON_FN int _mm256_movemask_pd(__m256d a) { __m256i x = (__m256i)a; return (x[0] < 0) | (x[1] < 0) << 1 | (x[2] < 0) << 2 | (x[3] < 0) << 3; }
NEON_FN int _mm256_movemask_ps(__m256 a) {
    uint32x4_t w = {1, 2, 4, 8};
    return vaddvq_u32((vcltzq_s32((int32x4_t)NEON_LO((__m256i)a)) & w) | (vcltzq_s32((int32x4_t)neon_high((__m256i)a)) & w << 4));
}
NEON_FN void _mm256_maskstore_epi64(long long *p, __m256i m, __m256i a) { for (int i = 0; i < 4; i++) if (m[i] < 0) p[i] = a[i]; }
#define _mm256_i64gather_epi64(p, i, s) ({ __m256i i_ = (i); const char *p_ = (const char *)(p); \
    (__m256i){*(const long long *)(p_ + i_[0] * (s)), *(const long long *)(p_ + i_[1] * (s)), *(const long long *)(p_ + i_[2] * (s)), *(const long long *)(p_ + i_[3] * (s))}; })
