// Forced include for a verifier on AVX2 with PCLMULQDQ: the AVX-512 and GFNI intrinsics that the terminals use,
// written on pairs of 256-bit registers. Compile with -march=haswell -include avx2.h, and add -mgfni -mvpclmulqdq for
// a processor that has the 256-bit forms of those instructions. The provers' kernels in assembly stay as they are,
// so such a build only checks proofs.
#include <immintrin.h>
#include <string.h>
#define AVX2_BUILD 1
#if defined(__GFNI__) && defined(__VPCLMULQDQ__)
#define E_NATIVE 1
#else
#define __GFNI__ 1
#define __VPCLMULQDQ__ 1
#endif
typedef unsigned long long e_u64;
typedef union {
  __m512i v;
  __m256i h[2];
  __m128i q[4];
  e_u64 w[8];
  unsigned d[16];
  unsigned char b[64];
} E512;
typedef e_u64 E64 __attribute__((vector_size(64)));
typedef unsigned E32 __attribute__((vector_size(64)));
#define E_FN static inline __attribute__((always_inline))
#define E_IN(a, x) E512 a; a.v = x
// the value whose parts (field f, n of them, index k) are given by e
#define E_EACH(f, n, e) E512 r; _Pragma("GCC unroll 8") for (int k = 0; k < n; k++) r.f[k] = e; return r.v
#define E_1(name, f, n, e) E_FN __m512i name(__m512i x) { E_IN(a, x); E_EACH(f, n, e); }
#define E_1I(name, f, n, e) E_FN __m512i name(__m512i x, int i) { E_IN(a, x); E_EACH(f, n, e); }
#define E_2(name, f, n, e) E_FN __m512i name(__m512i x, __m512i y) { E_IN(a, x); E_IN(b, y); E_EACH(f, n, e); }
#define E_2I(name, f, n, e) E_FN __m512i name(__m512i x, __m512i y, int i) { E_IN(a, x); E_IN(b, y); E_EACH(f, n, e); }
#define E_3(name, f, n, e) \
  E_FN __m512i name(__m512i x, __m512i y, __m512i z) { E_IN(a, x); E_IN(b, y); E_IN(c, z); E_EACH(f, n, e); }
#define E_MASK(name, n, e) \
  E_FN e_u64 name(__m512i x, __m512i y) { \
    E_IN(a, x); E_IN(b, y); e_u64 m = 0; \
    for (int k = 0; k < n; k++) m |= (e_u64)(e) << k; \
    return m; \
  }

// loads, stores and constants
E_FN __m512i e_load(const void *p) { E_EACH(h, 2, _mm256_loadu_si256((const __m256i *)p + k)); }
E_FN void e_store(void *p, __m512i x) {
  E_IN(a, x);
  _mm256_storeu_si256((__m256i *)p, a.h[0]);
  _mm256_storeu_si256((__m256i *)p + 1, a.h[1]);
}
E_FN __m512i e_twice(__m256i x) { E_EACH(h, 2, x); }
E_FN __m512i e_low(__m256i x) { E_EACH(h, 2, k ? _mm256_setzero_si256() : x); }
E_FN __m256i e_half(__m512i x, int i) { E_IN(a, x); return a.h[i]; }
E_FN __m128i e_quarter(__m512i x, int i) { E_IN(a, x); return a.q[i]; }
E_FN __m512i e_insert(__m512i x, __m256i y, int i) { E_IN(a, x); a.h[i] = y; return a.v; }
E_FN __m512i e_lanes64(int m) {
  E_EACH(h, 2, _mm256_cmpeq_epi64(_mm256_set1_epi64x(m >> 4 * k) & _mm256_setr_epi64x(1, 2, 4, 8), _mm256_setr_epi64x(1, 2, 4, 8)));
}
E_FN __m512i e_lanes32(int m) {
  __m256i s = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
  E_EACH(h, 2, _mm256_cmpeq_epi32(_mm256_set1_epi32(m >> 8 * k) & s, s));
}
E_FN __m512i e_lanes8(e_u64 m) {
  __m256i s = _mm256_set1_epi64x(0x8040201008040201), at = _mm256_setr_epi64x(0, 0x0101010101010101, 0x0202020202020202, 0x0303030303030303);
  E_EACH(h, 2, _mm256_cmpeq_epi8(_mm256_shuffle_epi8(_mm256_set1_epi32(m >> 32 * k), at) & s, s));
}
E_FN __m512i e_blend(__m512i m, __m512i x, __m512i y) { return x & ~m | y & m; }
E_FN __m512i e_mload(int m, const void *p) {
  E_IN(a, e_lanes64(m));
  E_EACH(h, 2, _mm256_maskload_epi64((const long long *)p + 4 * k, a.h[k]));
}
E_FN void e_mstore(void *p, int m, __m512i x) {
  E_IN(a, e_lanes64(m)); E_IN(b, x);
  for (int k = 0; k < 2; k++) _mm256_maskstore_epi64((long long *)p + 4 * k, a.h[k], b.h[k]);
}
E_FN __m512i e_expand32(int m, const void *p) {
  const unsigned *s = (const unsigned *)p;
  E_EACH(d, 16, m >> k & 1 ? *s++ : 0);
}
E_FN __m512i e_gather(__m512i x, const void *p, int s) {
  E_IN(a, x); E512 r;
  for (int k = 0; k < 8; k++) memcpy(r.w + k, (const char *)p + a.w[k] * s, 8);
  return r.v;
}
E_FN void e_scatter(void *p, __m512i x, __m512i y, int s) {
  E_IN(a, x); E_IN(b, y);
  for (int k = 0; k < 8; k++) memcpy((char *)p + a.w[k] * s, b.w + k, 8);
}

// arithmetic
#ifdef E_NATIVE
#define E_CLMUL(i) E_2(e_clmul##i, h, 2, _mm256_clmulepi64_epi128(a.h[k], b.h[k], i))
#else
#define E_CLMUL(i) E_2(e_clmul##i, q, 4, _mm_clmulepi64_si128(a.q[k], b.q[k], i))
#endif
E_CLMUL(0) E_CLMUL(1) E_CLMUL(16) E_CLMUL(17)
E_FN __m512i e_clmul(__m512i a, __m512i b, int i) {
  return i == 0 ? e_clmul0(a, b) : i == 1 ? e_clmul1(a, b) : i == 16 ? e_clmul16(a, b) : e_clmul17(a, b);
}
#define E_TERN(name, T) \
  E_FN T name(T a, T b, T c, int i) { \
    if (i == 0x96) return a ^ b ^ c; \
    if (i == 0x78) return a ^ b & c; \
    T r = a ^ a; \
    for (int k = 0; k < 8; k++) \
      if (i >> k & 1) r |= (k & 4 ? a : ~a) & (k & 2 ? b : ~b) & (k & 1 ? c : ~c); \
    return r; \
  }
E_TERN(e_tern, __m512i) E_TERN(e_tern256, __m256i) E_TERN(e_tern128, __m128i)
// GF2P8AFFINEQB without the constant: bit i of a result byte is the parity of x and byte 7 - i of the matrix
E_FN __m256i e_affine256(__m256i x, __m256i m) {
#ifdef E_NATIVE
  return _mm256_gf2p8affine_epi64_epi8(x, m, 0);
#endif
  const __m256i low = _mm256_set1_epi8(15), at = _mm256_setr_epi64x(0, 0x0808080808080808, 0, 0x0808080808080808),
                odd = _mm256_setr_epi64x(0xff0000ff00ffff00, 0x00ffff00ff0000ff, 0xff0000ff00ffff00, 0x00ffff00ff0000ff);
  __m256i r = _mm256_setzero_si256();
  _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) {
    __m256i t = x & _mm256_shuffle_epi8(m, at + _mm256_set1_epi8(7 - i));
    r |= _mm256_shuffle_epi8(odd & _mm256_set1_epi8(1 << i), (t ^ _mm256_srli_epi16(t, 4)) & low);
  }
  return r;
}
E_2(e_affine, h, 2, e_affine256(a.h[k], b.h[k]))
E_FN __m256i e_mul256(__m256i a, __m256i b) {
  __m256i r = _mm256_setzero_si256(), z = r;
  for (int i = 0; i < 8; i++, b = _mm256_add_epi8(b, b))
    r = _mm256_add_epi8(r, r) ^ _mm256_cmpgt_epi8(z, r) & _mm256_set1_epi8(0x1b) ^ _mm256_cmpgt_epi8(z, b) & a;
  return r;
}
E_2(e_mul, h, 2, e_mul256(a.h[k], b.h[k]))
E_3(e_madd52hi, w, 8, a.w[k] + (e_u64)((unsigned __int128)(b.w[k] << 12 >> 12) * (c.w[k] << 12 >> 12) >> 52))
E_1I(e_sl64, h, 2, _mm256_slli_epi64(a.h[k], i))
E_1I(e_sr64, h, 2, _mm256_srli_epi64(a.h[k], i))
E_FN __m512i e_ror64(__m512i x, int i) { return e_sr64(x, i & 63) | e_sl64(x, 64 - (i & 63)); }
E_1I(e_ror32, h, 2, _mm256_srli_epi32(a.h[k], i) | _mm256_slli_epi32(a.h[k], 32 - i))
E_2(e_rolv, h, 2, _mm256_sllv_epi64(a.h[k], b.h[k]) | _mm256_srlv_epi64(a.h[k], _mm256_set1_epi64x(64) - b.h[k]))
E_3(e_shrdv, h, 2, _mm256_srlv_epi64(a.h[k], c.h[k] & 63) | _mm256_sllv_epi64(b.h[k], _mm256_set1_epi64x(64) - (c.h[k] & 63)))
E_1I(e_bsl, q, 4, (__m128i)((unsigned __int128)a.q[k] << 8 * i))
E_1I(e_bsr, q, 4, (__m128i)((unsigned __int128)a.q[k] >> 8 * i))
E_1(e_bsl8, h, 2, _mm256_bslli_epi128(a.h[k], 8))
E_1(e_bsr8, h, 2, _mm256_bsrli_epi128(a.h[k], 8))
E_FN __m256i e_multishift256(__m256i c, __m256i x) {
  __m256i r = _mm256_setzero_si256();
  _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) {
    __m256i s = _mm256_srli_epi64(c, 8 * j) - 8 * j & 63; // byte j of x rotated right by s
    r |= (_mm256_srlv_epi64(x, s) | _mm256_sllv_epi64(x, 64 - s)) & (long long)(255ULL << 8 * j);
  }
  return r;
}
E_2(e_multishift, h, 2, e_multishift256(a.h[k], b.h[k]))

// permutations
E_2(e_lo64, h, 2, _mm256_unpacklo_epi64(a.h[k], b.h[k]))
E_2(e_hi64, h, 2, _mm256_unpackhi_epi64(a.h[k], b.h[k]))
E_2(e_lo32, h, 2, _mm256_unpacklo_epi32(a.h[k], b.h[k]))
E_2(e_hi32, h, 2, _mm256_unpackhi_epi32(a.h[k], b.h[k]))
E_2(e_shuffle8, h, 2, _mm256_shuffle_epi8(a.h[k], b.h[k]))
E_2I(e_shuffle128, q, 4, (k < 2 ? a : b).q[i >> 2 * k & 3])
E_1I(e_shuffle32, h, 2, (__m256i)_mm256_permutevar_ps((__m256)a.h[k], _mm256_setr_epi32(i, i >> 2, i >> 4, i >> 6, i, i >> 2, i >> 4, i >> 6)))
E_1I(e_permute64, h, 2, _mm256_permutevar8x32_epi32(a.h[k], (_mm256_setr_epi64x(i, i >> 2, i >> 4, i >> 6) & 3) * 0x200000002 + (1LL << 32)))
E_2I(e_align64, w, 8, k + i < 8 ? b.w[k + i] : a.w[k + i - 8])
E_FN __m256i e_pick32(__m256i i, E512 b) {
  return (__m256i)_mm256_blendv_ps((__m256)_mm256_permutevar8x32_epi32(b.h[0], i), (__m256)_mm256_permutevar8x32_epi32(b.h[1], i),
                                   (__m256)_mm256_slli_epi32(i, 28));
}
E_FN __m256i e_pick8(__m256i i, E512 b) {
  __m256i j = i & _mm256_set1_epi8(15), s[4];
  for (int k = 0; k < 4; k++) s[k] = _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(b.q[k]), j);
  j = _mm256_slli_epi16(i, 3);
  return _mm256_blendv_epi8(_mm256_blendv_epi8(s[0], s[1], j), _mm256_blendv_epi8(s[2], s[3], j), _mm256_slli_epi16(i, 2));
}
E_2(e_var32, h, 2, e_pick32(a.h[k], b))
E_2(e_var64, h, 2, e_pick32(_mm256_slli_epi64(a.h[k], 1) & 14 | _mm256_slli_epi64(a.h[k], 33) | 1LL << 32, b))
E_2(e_var8, h, 2, e_pick8(a.h[k], b))
E_FN __m512i e_two64(__m512i a, __m512i i, __m512i b) { return e_blend(-(i >> 3 & 1), e_var64(i, a), e_var64(i, b)); }
E_3(e_two8, h, 2, _mm256_blendv_epi8(e_pick8(b.h[k], a), e_pick8(b.h[k], c), _mm256_add_epi8(b.h[k], b.h[k])))
E_FN __m512i e_widen(__m256i x) { E_IN(a, e_low(x)); E_EACH(w, 8, a.d[k]); }
E_FN __m256i e_narrow(__m512i x) {
  E_IN(a, x); E512 r;
  for (int k = 0; k < 8; k++) r.d[k] = a.w[k];
  return r.h[0];
}
E_MASK(e_test64, 8, (a.w[k] & b.w[k]) != 0)
E_MASK(e_test32, 16, (a.d[k] & b.d[k]) != 0)
E_MASK(e_less64, 8, a.w[k] < b.w[k])
E_MASK(e_equal32, 16, a.d[k] == b.d[k])

#undef _mm512_loadu_si512
#define _mm512_loadu_si512 e_load
#undef _mm512_load_si512
#define _mm512_load_si512 e_load
#undef _mm512_storeu_si512
#define _mm512_storeu_si512 e_store
#undef _mm512_store_si512
#define _mm512_store_si512 e_store
#undef _mm512_stream_si512
#define _mm512_stream_si512 e_store
#undef _mm512_setzero_si512
#define _mm512_setzero_si512() ((__m512i){0})
#undef _mm512_set1_epi64
#define _mm512_set1_epi64(x) e_twice(_mm256_set1_epi64x(x))
#undef _mm512_set1_epi32
#define _mm512_set1_epi32(x) e_twice(_mm256_set1_epi32(x))
#undef _mm512_set1_epi8
#define _mm512_set1_epi8(x) e_twice(_mm256_set1_epi8(x))
#undef _mm512_setr_epi64
#define _mm512_setr_epi64(...) ((__m512i){__VA_ARGS__})
#undef _mm512_setr_epi32
#define _mm512_setr_epi32(...) ((__m512i)(E32){__VA_ARGS__})
#undef _mm512_broadcast_i32x4
#define _mm512_broadcast_i32x4(x) e_twice(_mm256_broadcastsi128_si256(x))
#undef _mm512_broadcast_i64x4
#define _mm512_broadcast_i64x4 e_twice
#undef _mm512_mask_broadcast_i32x4
#define _mm512_mask_broadcast_i32x4(s, m, x) e_blend(e_lanes32(m), s, _mm512_broadcast_i32x4(x))
#undef _mm512_castsi256_si512
#define _mm512_castsi256_si512 e_low
#undef _mm512_castsi512_si256
#define _mm512_castsi512_si256(x) e_half(x, 0)
#undef _mm512_castsi512_si128
#define _mm512_castsi512_si128(x) e_quarter(x, 0)
#undef _mm512_extracti64x4_epi64
#define _mm512_extracti64x4_epi64 e_half
#undef _mm512_extracti32x4_epi32
#define _mm512_extracti32x4_epi32 e_quarter
#undef _mm512_inserti64x4
#define _mm512_inserti64x4 e_insert
#undef _mm512_maskz_loadu_epi64
#define _mm512_maskz_loadu_epi64 e_mload
#undef _mm512_mask_loadu_epi64
#define _mm512_mask_loadu_epi64(s, m, p) e_blend(e_lanes64(m), s, e_mload(m, p))
#undef _mm512_mask_storeu_epi64
#define _mm512_mask_storeu_epi64 e_mstore
#undef _mm512_maskz_expandloadu_epi32
#define _mm512_maskz_expandloadu_epi32 e_expand32
#undef _mm512_i64gather_epi64
#define _mm512_i64gather_epi64 e_gather
#undef _mm512_i64scatter_epi64
#define _mm512_i64scatter_epi64 e_scatter
#undef _mm512_maskz_mov_epi8
#define _mm512_maskz_mov_epi8(m, x) (e_lanes8(m) & (x))
#undef _mm512_mask_xor_epi32
#define _mm512_mask_xor_epi32(s, m, a, b) e_blend(e_lanes32(m), s, (a) ^ (b))
#undef _mm512_clmulepi64_epi128
#define _mm512_clmulepi64_epi128 e_clmul
#undef _mm512_ternarylogic_epi64
#define _mm512_ternarylogic_epi64 e_tern
#undef _mm256_ternarylogic_epi64
#define _mm256_ternarylogic_epi64 e_tern256
#undef _mm_ternarylogic_epi64
#define _mm_ternarylogic_epi64 e_tern128
#undef _mm512_gf2p8affine_epi64_epi8
#define _mm512_gf2p8affine_epi64_epi8(x, m, zero) e_affine(x, m)
#undef _mm512_gf2p8mul_epi8
#define _mm512_gf2p8mul_epi8 e_mul
#undef _mm256_gf2p8mul_epi8
#define _mm256_gf2p8mul_epi8 e_mul256
#undef _mm512_madd52hi_epu64
#define _mm512_madd52hi_epu64 e_madd52hi
#undef _mm512_xor_si512
#define _mm512_xor_si512(a, b) ((a) ^ (b))
#undef _mm512_add_epi64
#define _mm512_add_epi64(a, b) ((a) + (b))
#undef _mm512_add_epi32
#define _mm512_add_epi32(a, b) ((__m512i)((E32)(a) + (E32)(b)))
#undef _mm512_slli_epi64
#define _mm512_slli_epi64 e_sl64
#undef _mm512_srli_epi64
#define _mm512_srli_epi64 e_sr64
#undef _mm512_ror_epi64
#define _mm512_ror_epi64 e_ror64
#undef _mm512_rol_epi64
#define _mm512_rol_epi64(x, i) e_ror64(x, 64 - (i))
#undef _mm512_ror_epi32
#define _mm512_ror_epi32 e_ror32
#undef _mm512_rolv_epi64
#define _mm512_rolv_epi64 e_rolv
#undef _mm512_shrdv_epi64
#define _mm512_shrdv_epi64 e_shrdv
#undef _mm512_shrdi_epi64
#define _mm512_shrdi_epi64(a, b, i) (e_sr64(a, i) | e_sl64(b, 64 - (i)))
#undef _mm512_shldi_epi64
#define _mm512_shldi_epi64(a, b, i) (e_sl64(a, i) | e_sr64(b, 64 - (i)))
#undef _mm_shldi_epi64
#define _mm_shldi_epi64(a, b, i) (_mm_slli_epi64(a, i) | _mm_srli_epi64(b, 64 - (i)))
#undef _mm512_bslli_epi128
#define _mm512_bslli_epi128(x, i) ((i) == 8 ? e_bsl8(x) : e_bsl(x, i))
#undef _mm512_bsrli_epi128
#define _mm512_bsrli_epi128(x, i) ((i) == 8 ? e_bsr8(x) : e_bsr(x, i))
#undef _mm512_multishift_epi64_epi8
#define _mm512_multishift_epi64_epi8 e_multishift
#undef _mm512_unpacklo_epi64
#define _mm512_unpacklo_epi64 e_lo64
#undef _mm512_unpackhi_epi64
#define _mm512_unpackhi_epi64 e_hi64
#undef _mm512_unpacklo_epi32
#define _mm512_unpacklo_epi32 e_lo32
#undef _mm512_unpackhi_epi32
#define _mm512_unpackhi_epi32 e_hi32
#undef _mm512_shuffle_epi8
#define _mm512_shuffle_epi8 e_shuffle8
#undef _mm512_shuffle_i64x2
#define _mm512_shuffle_i64x2 e_shuffle128
#undef _mm512_shuffle_i32x4
#define _mm512_shuffle_i32x4 e_shuffle128
#undef _mm512_maskz_shuffle_i64x2
#define _mm512_maskz_shuffle_i64x2(m, a, b, i) (e_lanes64(m) & e_shuffle128(a, b, i))
#undef _mm512_shuffle_epi32
#define _mm512_shuffle_epi32 e_shuffle32
#undef _mm512_permutex_epi64
#define _mm512_permutex_epi64 e_permute64
#undef _mm512_alignr_epi64
#define _mm512_alignr_epi64 e_align64
#undef _mm512_permutexvar_epi64
#define _mm512_permutexvar_epi64 e_var64
#undef _mm512_permutexvar_epi32
#define _mm512_permutexvar_epi32 e_var32
#undef _mm512_permutexvar_epi8
#define _mm512_permutexvar_epi8 e_var8
#undef _mm512_maskz_permutexvar_epi64
#define _mm512_maskz_permutexvar_epi64(m, i, x) (e_lanes64(m) & e_var64(i, x))
#undef _mm512_maskz_permutexvar_epi8
#define _mm512_maskz_permutexvar_epi8(m, i, x) (e_lanes8(m) & e_var8(i, x))
#undef _mm512_mask_permutexvar_epi8
#define _mm512_mask_permutexvar_epi8(s, m, i, x) e_blend(e_lanes8(m), s, e_var8(i, x))
#undef _mm512_permutex2var_epi64
#define _mm512_permutex2var_epi64 e_two64
#undef _mm512_permutex2var_epi8
#define _mm512_permutex2var_epi8 e_two8
#undef _mm512_maskz_permutex2var_epi64
#define _mm512_maskz_permutex2var_epi64(m, a, i, b) (e_lanes64(m) & e_two64(a, i, b))
#undef _mm512_cvtepu32_epi64
#define _mm512_cvtepu32_epi64 e_widen
#undef _mm512_cvtepi64_epi32
#define _mm512_cvtepi64_epi32 e_narrow
#undef _mm512_test_epi64_mask
#define _mm512_test_epi64_mask e_test64
#undef _mm512_test_epi32_mask
#define _mm512_test_epi32_mask e_test32
#undef _mm512_testn_epi64_mask
#define _mm512_testn_epi64_mask(a, b) (e_test64(a, b) ^ 255)
#undef _mm512_testn_epi32_mask
#define _mm512_testn_epi32_mask(a, b) (e_test32(a, b) ^ 65535)
#undef _mm512_cmplt_epu64_mask
#define _mm512_cmplt_epu64_mask e_less64
#undef _mm512_cmpeq_epi32_mask
#define _mm512_cmpeq_epi32_mask e_equal32
#undef _mm512_srli_epi32
#define _mm512_srli_epi32(x, i) ((__m512i)((E32)(x) >> (i)))
#undef _mm512_slli_epi32
#define _mm512_slli_epi32(x, i) ((__m512i)((E32)(x) << (i)))
#undef _mm512_ternarylogic_epi32
#define _mm512_ternarylogic_epi32 e_tern
#undef _mm512_set4_epi32
#define _mm512_set4_epi32(d, c, b, a) _mm512_broadcast_i32x4(_mm_set_epi32(d, c, b, a))
