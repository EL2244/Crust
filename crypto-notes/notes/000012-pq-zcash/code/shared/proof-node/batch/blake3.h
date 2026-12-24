// BLAKE3 compression, scalar and 16-way (include after interface.h)
static const u32 B3IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                            0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
enum { B3S = 1, B3E = 2, B3P = 4, B3R = 8, B3K = 16 };
#define B3RD(a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q) \
  B3G(0, 4, 8, 12, m[a], m[b]) \
  B3G(1, 5, 9, 13, m[c], m[d]) \
  B3G(2, 6, 10, 14, m[e], m[f]) \
  B3G(3, 7, 11, 15, m[g], m[h]) \
  B3G(0, 5, 10, 15, m[i], m[j]) \
  B3G(1, 6, 11, 12, m[k], m[l]) \
  B3G(2, 7, 8, 13, m[n], m[o]) \
  B3G(3, 4, 9, 14, m[p], m[q])
#define B3ALL \
  B3RD(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15) \
  B3RD(2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8) \
  B3RD(3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1) \
  B3RD(10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6) \
  B3RD(12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4) \
  B3RD(9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7) \
  B3RD(11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13)
#define RR(x, k) (((x) >> (k)) | ((x) << (32 - (k))))
#define B3G(a, b, c, d, x, y) \
  v[a] += v[b] + x; \
  v[d] = RR(v[d] ^ v[a], 16); \
  v[c] += v[d]; \
  v[b] = RR(v[b] ^ v[c], 12); \
  v[a] += v[b] + y; \
  v[d] = RR(v[d] ^ v[a], 8); \
  v[c] += v[d]; \
  v[b] = RR(v[b] ^ v[c], 7);
// out: 16 words (first 8 = chaining value)
static inline void b3c(const u32 *cv, const u32 *m, u64 ctr, u32 len, u32 fl, u32 *out) {
  u32 v[16], h[8];
  for (int i = 0; i < 8; i++) h[i] = v[i] = cv[i];
  for (int i = 0; i < 4; i++) v[8 + i] = B3IV[i];
  v[12] = ctr;
  v[13] = ctr >> 32;
  v[14] = len;
  v[15] = fl;
  B3ALL
  for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[8 + i], out[8 + i] = v[8 + i] ^ h[i];
}
#undef B3G
#define A3(a, b, c) _mm512_add_epi32(_mm512_add_epi32(a, c), b)
#define B3G(a, b, c, d, x, y) \
  v[a] = A3(v[a], v[b], x); \
  v[d] = _mm512_ror_epi32(vx(v[d], v[a]), 16); \
  v[c] = _mm512_add_epi32(v[c], v[d]); \
  v[b] = _mm512_ror_epi32(vx(v[b], v[c]), 12); \
  v[a] = A3(v[a], v[b], y); \
  v[d] = _mm512_ror_epi32(vx(v[d], v[a]), 8); \
  v[c] = _mm512_add_epi32(v[c], v[d]); \
  v[b] = _mm512_ror_epi32(vx(v[b], v[c]), 7);
// 16 lanes; word i of lane l at ((u32*)&m[i])[l]; counter = ctr (32-bit per lane, high word 0); out 8 words, hi (may be 0) the other 8
static __attribute__((noinline, unused)) void b3c16(const V *cv, const V *m, V ctr, u32 len, u32 fl, V *out, V *hi) {
  V v[16];
  _Pragma("GCC unroll 8")
  for (int i = 0; i < 8; i++) v[i] = cv[i];
  _Pragma("GCC unroll 4")
  for (int i = 0; i < 4; i++) v[8 + i] = _mm512_set1_epi32(B3IV[i]);
  v[12] = ctr;
  v[13] = _mm512_setzero_si512();
  v[14] = _mm512_set1_epi32(len);
  v[15] = _mm512_set1_epi32(fl);
  B3ALL
  if (hi) {
    _Pragma("GCC unroll 8")
    for (int i = 0; i < 8; i++) hi[i] = vx(v[8 + i], cv[i]);
  }
  _Pragma("GCC unroll 8")
  for (int i = 0; i < 8; i++) out[i] = vx(v[i], v[8 + i]);
}
// 16x16 u32 transpose: row i read at s+i*st bytes
AI void b3t16(const u8 *s, size_t st, V *o) {
  V a[16], b[16];
  _Pragma("GCC unroll 8")
  for (int i = 0; i < 8; i++) {
    V x = VL(s + 2 * i * st), y = VL(s + (2 * i + 1) * st);
    a[2 * i] = _mm512_unpacklo_epi32(x, y);
    a[2 * i + 1] = _mm512_unpackhi_epi32(x, y);
  }
  _Pragma("GCC unroll 4")
  for (int i = 0; i < 4; i++) _Pragma("GCC unroll 2")
  for (int j = 0; j < 2; j++)
    b[4 * i + 2 * j] = _mm512_unpacklo_epi64(a[4 * i + j], a[4 * i + 2 + j]),
                  b[4 * i + 2 * j + 1] = _mm512_unpackhi_epi64(a[4 * i + j], a[4 * i + 2 + j]);
  _Pragma("GCC unroll 4")
  for (int j = 0; j < 4; j++) {
    V p = _mm512_shuffle_i32x4(b[j], b[4 + j], 0x88), q = _mm512_shuffle_i32x4(b[j], b[4 + j], 0xdd),
      r = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0x88), u = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0xdd);
    o[j] = _mm512_shuffle_i32x4(p, r, 0x88);
    o[4 + j] = _mm512_shuffle_i32x4(q, u, 0x88);
    o[8 + j] = _mm512_shuffle_i32x4(p, r, 0xdd);
    o[12 + j] = _mm512_shuffle_i32x4(q, u, 0xdd);
  }
}
#define IOTA16 _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)

static __attribute__((noinline, unused)) void b3g16(const V *cv, const V *m, V ctr, u32 len, u32 fl, V *out, V *hi) {
  V v[16];
  _Pragma("GCC unroll 8")
  for (int i = 0; i < 8; i++) v[i] = cv[i];
  _Pragma("GCC unroll 4")
  for (int i = 0; i < 4; i++) v[8 + i] = _mm512_set1_epi32(B3IV[i]);
  v[12] = ctr;
  v[13] = _mm512_set1_epi32(GHI);
  v[14] = _mm512_set1_epi32(len);
  v[15] = _mm512_set1_epi32(fl);
  B3ALL
  if (hi) {
    _Pragma("GCC unroll 8")
    for (int i = 0; i < 8; i++) hi[i] = vx(v[8 + i], cv[i]);
  }
  _Pragma("GCC unroll 8")
  for (int i = 0; i < 8; i++) out[i] = vx(v[i], v[8 + i]);
}
static const u32 SHK[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
#define SAD _mm512_add_epi32
#define SRR _mm512_ror_epi32
#define SX3(a, b, c) _mm512_ternarylogic_epi32(a, b, c, 0x96)
#define SBS _mm512_set4_epi32(0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203)
#define SRD(wk) \
  { \
    V t = SAD(SAD(s[(71 - i) & 7], wk), \
              SAD(SX3(SRR(s[(68 - i) & 7], 6), SRR(s[(68 - i) & 7], 11), SRR(s[(68 - i) & 7], 25)), \
                  _mm512_ternarylogic_epi32(s[(68 - i) & 7], s[(69 - i) & 7], s[(70 - i) & 7], 0xCA))); \
    s[(67 - i) & 7] = SAD(s[(67 - i) & 7], t); \
    s[(71 - i) & 7] = SAD(t, SAD(SX3(SRR(s[(64 - i) & 7], 2), SRR(s[(64 - i) & 7], 13), SRR(s[(64 - i) & 7], 22)), \
                                 _mm512_ternarylogic_epi32(s[(64 - i) & 7], s[(65 - i) & 7], s[(66 - i) & 7], 0xE8))); \
  }
static __attribute__((noinline, unused)) void s16(const V *cv, const V *m, V *out, int fin) {
  V w[16], s[8];
  _Pragma("GCC unroll 16")
  for (int i = 0; i < 16; i++) w[i] = _mm512_shuffle_epi8(m[i], SBS);
  _Pragma("GCC unroll 8")
  for (int i = 0; i < 8; i++) s[i] = cv[i];
  _Pragma("GCC unroll 64")
  for (int i = 0; i < 64; i++) {
    if (i >= 16) {
      V a = w[(i + 1) & 15], b = w[(i + 14) & 15];
      w[i & 15] = SAD(SAD(w[i & 15], w[(i + 9) & 15]), SAD(SX3(SRR(a, 7), SRR(a, 18), _mm512_srli_epi32(a, 3)),
                                                           SX3(SRR(b, 17), SRR(b, 19), _mm512_srli_epi32(b, 10))));
    }
    SRD(SAD(w[i & 15], _mm512_set1_epi32(SHK[i])))
  }
  if (fin) {
    _Pragma("GCC unroll 8")
    for (int i = 0; i < 8; i++) out[i] = _mm512_shuffle_epi8(SAD(cv[i], s[i]), SBS);
  } else {
    _Pragma("GCC unroll 8")
    for (int i = 0; i < 8; i++) out[i] = SAD(cv[i], s[i]);
  }
}
#include "foreign_oracle.h"
AI void gk16(V *k, u32 a, V i) {
  _Pragma("GCC unroll 8")
  for (int j = 0; j < 8; j++) k[j] = _mm512_set1_epi32(g_fd[j] ^ (j == 6 ? a : 0));
  k[7] = vx(k[7], i);
}
#define G16(cv, m, k, s, o, hi) g16(cv, m, GCT(k, s), o, hi, k != KB_K)
