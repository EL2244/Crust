// The few AVX-512BW operations that walk.cpp uses, with plain loops for other processors.
#pragma once
#if defined(__AVX512BW__) && !defined(PORTABLE)
#include <immintrin.h>
#else
#include <cstdint>
#include <cstring>
struct alignas(64) __m512i { uint16_t h[32]; };
typedef uint32_t __mmask32;
#define EACH(e) __m512i r; for (int i = 0; i < 32; i++) r.h[i] = (uint16_t)(e); return r;
static inline __m512i _mm512_set1_epi16(int c) { EACH(c) }
static inline __m512i _mm512_add_epi16(__m512i a, __m512i b) { EACH(a.h[i] + b.h[i]) }
static inline __m512i _mm512_sub_epi16(__m512i a, __m512i b) { EACH(a.h[i] - b.h[i]) }
static inline __m512i _mm512_mullo_epi16(__m512i a, __m512i b) { EACH((uint32_t)a.h[i] * b.h[i]) }
static inline __m512i _mm512_mulhi_epu16(__m512i a, __m512i b) { EACH(((uint32_t)a.h[i] * b.h[i]) >> 16) }
static inline __m512i _mm512_min_epu16(__m512i a, __m512i b) { EACH(a.h[i] < b.h[i] ? a.h[i] : b.h[i]) }
static inline __m512i _mm512_and_si512(__m512i a, __m512i b) { EACH(a.h[i] & b.h[i]) }
static inline __m512i _mm512_maskz_mov_epi16(__mmask32 m, __m512i a) { EACH((m >> i & 1) ? a.h[i] : 0) }
static inline __m512i _mm512_load_si512(const void *p) { __m512i r; memcpy(&r, p, 64); return r; }
static inline void _mm512_store_si512(void *p, __m512i v) { memcpy(p, &v, 64); }
static inline uint32_t _mm512_test_epi16_mask(__m512i a, __m512i b) { uint32_t m = 0; for (int i = 0; i < 32; i++) m |= (uint32_t)((a.h[i] & b.h[i]) != 0) << i; return m; }
#define EACH32(e) uint32_t x[16], y[16], z[16]; memcpy(x, &a, 64); memcpy(y, &b, 64); for (int i = 0; i < 16; i++) z[i] = (e); __m512i r; memcpy(&r, z, 64); return r;
static inline __m512i _mm512_add_epi32(__m512i a, __m512i b) { EACH32(x[i] + y[i]) }
static inline __m512i _mm512_srli_epi32(__m512i a, int n) { __m512i b = a; EACH32(x[i] >> n) }
static inline __m512i _mm512_set1_epi32(uint32_t c) { __m512i a = {}, b = {}; EACH32(c) }
static inline int _mm512_reduce_add_epi32(__m512i a) { uint32_t x[16], s = 0; memcpy(x, &a, 64); for (int i = 0; i < 16; i++) s += x[i]; return (int)s; }
#endif
