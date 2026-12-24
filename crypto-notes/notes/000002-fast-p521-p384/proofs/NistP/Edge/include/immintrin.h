/* The types of the intrinsics of x86, and those that the texts use, which are operations of the reader (ReadC.lean, intrinsic). */
#ifndef __EDGE_IMMINTRIN
#define __EDGE_IMMINTRIN
typedef long long __m256i __attribute__((vector_size(32)));
typedef long long __m128i __attribute__((vector_size(16)));
static inline __m256i _mm256_loadu_si256(const __m256i *p);
static inline __m128i _mm_loadu_si128(const __m128i *p);
static inline void _mm256_storeu_si256(__m256i *p, __m256i a);
static inline void _mm_storeu_si128(__m128i *p, __m128i a);
static inline __m256i _mm256_setzero_si256(void);
static inline __m256i _mm256_set_epi64x(long long d, long long c, long long b, long long a);
static inline __m128i _mm_set_epi64x(long long b, long long a);
static inline __m256i _mm256_set1_epi64x(long long a);
static inline __m256i _mm256_ternarylogic_epi64(__m256i a, __m256i b, __m256i c, const int imm);
static inline __m256i _mm256_maskz_ternarylogic_epi64(unsigned char k, __m256i a, __m256i b, __m256i c, const int imm);
static inline __m128i _mm_ternarylogic_epi64(__m128i a, __m128i b, __m128i c, const int imm);
static inline __m128i _mm_maskz_ternarylogic_epi64(unsigned char k, __m128i a, __m128i b, __m128i c, const int imm);
static inline __m256i _mm256_permute4x64_epi64(__m256i a, const int imm);
static inline __m256i _mm256_maskz_permutex_epi64(unsigned char k, __m256i a, const int imm);
static inline __m256i _mm256_shuffle_epi32(__m256i a, const int imm);
static inline __m128i _mm_shuffle_epi32(__m128i a, const int imm);
static inline __m256i _mm256_blend_epi32(__m256i a, __m256i b, const int imm);
static inline __m256i _mm256_rolv_epi64(__m256i a, __m256i b);
static inline __m256i _mm256_maskz_rolv_epi64(unsigned char k, __m256i a, __m256i b);
static inline __m128i _mm_rolv_epi64(__m128i a, __m128i b);
static inline __m256i _mm256_rol_epi64(__m256i a, const int imm);
static inline __m128i _mm_rol_epi64(__m128i a, const int imm);
static inline __m256i _mm256_permutex2var_epi64(__m256i a, __m256i idx, __m256i b);
static inline __m256i _mm256_maskz_xor_epi64(unsigned char k, __m256i a, __m256i b);
static inline __m128i _mm_unpacklo_epi64(__m128i a, __m128i b);
static inline __m128i _mm_unpackhi_epi64(__m128i a, __m128i b);
static inline void _mm256_zeroall(void);
#endif
