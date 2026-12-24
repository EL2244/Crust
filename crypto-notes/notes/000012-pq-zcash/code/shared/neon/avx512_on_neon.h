// avx512_on_neon.h: forced include for verifiers written with AVX-512, VBMI and GFNI. It takes the AVX2 forms of
// ../terminal-common/avx2.h, and replaces those that NEON does better. Compile with -DNEON_AVX2.
#pragma once
#include <immintrin.h>
typedef long long __m512i_u __attribute__((vector_size(64), may_alias, aligned(1)));
typedef int _MM_PERM_ENUM;
NEON_WIDE(add_epi8) NEON_WIDE(cmpgt_epi8)
NEON_FN __m256i _mm256_blendv_epi8(__m256i a, __m256i b, __m256i m) { return _mm256_set_m128i(_mm_blendv_epi8(neon_high(a), neon_high(b), neon_high(m)), _mm_blendv_epi8(NEON_LO(a), NEON_LO(b), NEON_LO(m))); }
NEON_FN __m256 _mm256_blendv_ps(__m256 a, __m256 b, __m256 m) { __m256i k = (__m256i)((neon_i32x8)m >> 31); return (__m256)(((__m256i)a & ~k) | ((__m256i)b & k)); }
NEON_FN __m256 _mm256_permutevar_ps(__m256 a, __m256i i) {
    neon_i32x8 k = (neon_i32x8)i & 3;
    return (__m256){a[k[0]], a[k[1]], a[k[2]], a[k[3]], a[4 + k[4]], a[4 + k[5]], a[4 + k[6]], a[4 + k[7]]};
}
#define _mm256_bslli_epi128(a, n) _mm256_set_m128i(_mm_slli_si128(neon_high(a), n), _mm_slli_si128(NEON_LO(a), n))
#define _mm256_bsrli_epi128(a, n) _mm256_set_m128i(_mm_srli_si128(neon_high(a), n), _mm_srli_si128(NEON_LO(a), n))
NEON_FN __m256i _mm256_maskload_epi64(const long long *p, __m256i m) { return (__m256i){m[0] < 0 ? p[0] : 0, m[1] < 0 ? p[1] : 0, m[2] < 0 ? p[2] : 0, m[3] < 0 ? p[3] : 0}; }
NEON_FN __m256i _mm256_loadu2_m128i(const void *hi, const void *lo) { return _mm256_set_m128i(_mm_loadu_si128(hi), _mm_loadu_si128(lo)); }
NEON_FN __m256i _mm256_zextsi128_si256(__m128i a) { return _mm256_set_m128i(_mm_setzero_si128(), a); }
NEON_FN int _mm256_testz_si256(__m256i a, __m256i b) { __m128i t = NEON_LO(a & b) | neon_high(a & b); return _mm_testz_si128(t, t); }
#define _mm256_store_si256 _mm256_storeu_si256
NEON_FN __m128i _mm_srai_epi32(__m128i a, int n) { return (__m128i)((int32x4_t)a >> n); }
NEON_FN __m128i _mm_ror_epi32(__m128i a, int n) { return (__m128i)((uint32x4_t)a >> n | (uint32x4_t)a << (32 - n)); }
NEON_2(_mm_sha256msg1_epu32, uint32x4_t, vsha256su0q_u32)
NEON_FN __m128i _mm_sha256msg2_epu32(__m128i a, __m128i b) { return (__m128i)vsha256su1q_u32((uint32x4_t)a, vdupq_n_u32(0), vsetq_lane_u32(0, (uint32x4_t)b, 0)); }
static inline __m128i _mm_sha256rnds2_epu32(__m128i cdgh, __m128i abef, __m128i wk) { // two rounds, in plain code
    uint32x4_t x = (uint32x4_t)cdgh, y = (uint32x4_t)abef, w = (uint32x4_t)wk;
    uint32_t a = y[3], b = y[2], c = x[3], d = x[2], e = y[1], f = y[0], g = x[1], h = x[0];
#define NEON_R(v, n) ((v) >> (n) | (v) << (32 - (n)))
    for (int i = 0; i < 2; i++) {
        uint32_t t = h + (NEON_R(e, 6) ^ NEON_R(e, 11) ^ NEON_R(e, 25)) + ((e & f) ^ (~e & g)) + w[i];
        uint32_t u = (NEON_R(a, 2) ^ NEON_R(a, 13) ^ NEON_R(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g, g = f, f = e, e = d + t, d = c, c = b, b = a, a = t + u;
    }
    return (__m128i)(uint32x4_t){f, e, b, a};
}
#include "../terminal-common/avx2.h"
NEON_FN __m128i neon_affine(__m128i x, __m128i m) {
    uint8x16_t r = vdupq_n_u8(0), at = {0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8};
    _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) r = vsliq_n_u8(vcntq_u8((uint8x16_t)x & vqtbl1q_u8((uint8x16_t)m, at + vdupq_n_u8(i))), r, 1);
    return (__m128i)r;
}
NEON_FN __m128i neon_mul8(__m128i a, __m128i b) {
    uint8x16_t l = (uint8x16_t)vmull_p8(vget_low_p8((poly8x16_t)a), vget_low_p8((poly8x16_t)b)), h = (uint8x16_t)vmull_high_p8((poly8x16_t)a, (poly8x16_t)b);
    uint8x16_t t = vuzp2q_u8(l, h), carry = {0, 1, 3, 2, 6, 7, 5, 4}; // of t times 0x1b, by the high bits of t
    t ^= vqtbl1q_u8(carry, t >> 4);
    return (__m128i)(vuzp1q_u8(l, h) ^ (uint8x16_t)vmulq_p8((poly8x16_t)t, vdupq_n_p8(0x1b)));
}
NEON_FN uint64_t neon_exchange(uint64_t word, uint64_t mask, int s) { // the bits under mask with those s places higher
    uint64_t d = (word >> s ^ word) & mask;
    return word ^ d ^ d << s;
}
// a matrix as two tables of 16 bytes, for the low and the high nibble
NEON_FN uint8x16x2_t neon_tables(uint64_t m) {
    m = neon_exchange(neon_exchange(neon_exchange(__builtin_bswap64(m), 0x00aa00aa00aa00aa, 7), 0x0000cccc0000cccc, 14), 0xf0f0f0f0, 28);
    uint8x16_t c = (uint8x16_t)vdupq_n_u64(m), v = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, low = {0}, high = {0};
    _Pragma("GCC unroll 4") for (int k = 0; k < 4; k++) {
        uint8x16_t unset = vceqzq_u8(v & vdupq_n_u8(1 << k));
        low ^= vqtbl1q_u8(c, unset | vdupq_n_u8(k)), high ^= vqtbl1q_u8(c, unset | vdupq_n_u8(4 + k));
    }
    return (uint8x16x2_t){{low, high}};
}
NEON_FN __m512i neon_lookup(__m512i x, uint8x16x2_t t) { // one matrix for all words
    E_IN(a, x);
    E_EACH(q, 4, (__m128i)(vqtbl1q_u8(t.val[0], (uint8x16_t)a.q[k] & 15) ^ vqtbl1q_u8(t.val[1], (uint8x16_t)a.q[k] >> 4)));
}
#define neon_affine_all(x, m) neon_lookup(x, neon_tables(m))
typedef struct { uint8x16x2_t low[4], high[4]; } neon_eight; // one matrix for each word
NEON_FN void neon_eight_tables(neon_eight *o, __m512i m) {
    for (int k = 0; k < 8; k++) { uint8x16x2_t t = neon_tables(m[k]); o->low[k / 2].val[k % 2] = t.val[0], o->high[k / 2].val[k % 2] = t.val[1]; }
}
NEON_FN __m512i neon_lookup_eight(__m512i x, const neon_eight *t) {
    uint8x16_t upper = {0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 16, 16};
    E_IN(a, x);
    E_EACH(q, 4, (__m128i)(vqtbl2q_u8(t->low[k], vbslq_u8(vdupq_n_u8(15), (uint8x16_t)a.q[k], upper)) ^ vqtbl2q_u8(t->high[k], vsriq_n_u8(upper, (uint8x16_t)a.q[k], 4))));
}
NEON_FN __m128i neon_multishift(__m128i control, __m128i x) {
    uint8x16_t c = (uint8x16_t)control, word = {0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8};
    int8x16_t s = (int8x16_t)(c & 7);
    return (__m128i)(vshlq_u8(vqtbl1q_u8((uint8x16_t)x, (c >> 3 & 7) | word), -s) | vshlq_u8(vqtbl1q_u8((uint8x16_t)x, (((c >> 3) + 1) & 7) | word), 8 - s));
}
E_2(neon_multishift512, q, 4, neon_multishift(a.q[k], b.q[k]))
#undef _mm512_multishift_epi64_epi8
#define _mm512_multishift_epi64_epi8 neon_multishift512
E_2(neon_affine512, q, 4, neon_affine(a.q[k], b.q[k]))
E_2(neon_mul512, q, 4, neon_mul8(a.q[k], b.q[k]))
NEON_FN __m512i neon_var8(__m512i i, __m512i x) {
    E_IN(a, i); E_IN(b, x);
    uint8x16x4_t t = {{(uint8x16_t)b.q[0], (uint8x16_t)b.q[1], (uint8x16_t)b.q[2], (uint8x16_t)b.q[3]}};
    E_EACH(q, 4, (__m128i)vqtbl4q_u8(t, (uint8x16_t)a.q[k] & 63));
}
#undef _mm512_gf2p8affine_epi64_epi8
#define _mm512_gf2p8affine_epi64_epi8(x, m, zero) neon_affine512(x, m)
#define _mm_gf2p8affine_epi64_epi8(x, m, zero) neon_affine(x, m)
#undef _mm512_gf2p8mul_epi8
#define _mm512_gf2p8mul_epi8 neon_mul512
#define _mm512_maskz_gf2p8mul_epi8(m, a, b) (e_lanes8(m) & neon_mul512(a, b))
#define e_var8 neon_var8
#define _mm512_and_si512(a, b) ((a) & (b))
#define _mm512_or_si512(a, b) ((a) | (b))
#define _mm512_andnot_si512(a, b) (~(a) & (b))
#define _mm512_sub_epi64(a, b) ((a) - (b))
#define _mm512_mullo_epi64(a, b) ((a) * (b))
#define _mm512_srai_epi64(a, n) ((a) >> (n))
#define _mm512_rol_epi32(a, n) e_ror32(a, 32 - (n))
#define _mm512_srlv_epi32(a, n) ((__m512i)((E32)(a) >> (E32)(n)))
#define _mm512_rolv_epi32(a, n) ((__m512i)((E32)(a) << ((E32)(n) & 31) | (E32)(a) >> (-(E32)(n) & 31)))
#define _mm512_set_epi64(h, g, f, e, d, c, b, a) ((__m512i){a, b, c, d, e, f, g, h})
#define _mm512_zextsi128_si512(a) e_low(_mm256_zextsi128_si256(a))
#define _mm512_cmpneq_epi64_mask(a, b) e_test64((a) ^ (b), (a) ^ (b))
#define _mm512_permutex2var_epi32(a, i, b) e_blend((__m512i)(-((E32)(i) >> 4 & 1)), e_var32(i, a), e_var32(i, b))
E_2(neon_lo8, q, 4, _mm_unpacklo_epi8(a.q[k], b.q[k])) E_2(neon_hi8, q, 4, _mm_unpackhi_epi8(a.q[k], b.q[k]))
E_2(neon_lo16, q, 4, _mm_unpacklo_epi16(a.q[k], b.q[k])) E_2(neon_hi16, q, 4, _mm_unpackhi_epi16(a.q[k], b.q[k]))
#define _mm512_unpacklo_epi8 neon_lo8
#define _mm512_unpackhi_epi8 neon_hi8
#define _mm512_unpacklo_epi16 neon_lo16
#define _mm512_unpackhi_epi16 neon_hi16
#define _mm512_movm_epi8 e_lanes8
#define _mm512_mask_xor_epi64(s, m, a, b) e_blend(e_lanes64(m), s, (a) ^ (b))
#define _mm512_maskz_xor_epi64(m, a, b) (e_lanes64(m) & ((a) ^ (b)))
#define _mm512_maskz_set1_epi64(m, x) (e_lanes64(m) & _mm512_set1_epi64(x))
#define _mm512_maskz_broadcast_i32x4(m, x) (e_lanes32(m) & _mm512_broadcast_i32x4(x))
#define _mm512_set_epi32(p, o, n, m, l, k, j, i, h, g, f, e, d, c, b, a) _mm512_setr_epi32(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p)
NEON_FN unsigned char _addcarry_u64(unsigned char c, unsigned long long a, unsigned long long b, unsigned long long *o) { unsigned __int128 s = (unsigned __int128)a + b + c; return *o = s, s >> 64; }
NEON_FN unsigned char _subborrow_u64(unsigned char c, unsigned long long a, unsigned long long b, unsigned long long *o) { unsigned __int128 s = (unsigned __int128)a - b - c; return *o = s, s >> 64 & 1; }
