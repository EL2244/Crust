// foreign oracle for formats of rank >= 128: half j of G' = SHA-256(tag 704 B | block 64 | cv 32 | counter 4 | j 4), a plain call; j = 1 only for kinds 2, 3
extern u32 g_sm[8];
#define FGN(c) ((c) >> 23 & 1)
static inline void shc(u32 *h, const void *p) {
  __m128i abcd = _mm_loadu_si128((void *)h), efgh = _mm_loadu_si128((void *)(h + 4)), m[4], w;
  __m128i s = _mm_shuffle_epi32(_mm_unpacklo_epi64(efgh, abcd), 0xB1), s0 = s;  // f e b a
  __m128i t = _mm_shuffle_epi32(_mm_unpackhi_epi64(efgh, abcd), 0xB1), t0 = t;  // h g d c
  _Pragma("GCC unroll 16")
  for (int i = 0; i < 16; i++) {
    if (i < 4)
      m[i] =
          _mm_shuffle_epi8(_mm_loadu_si128((__m128i *)p + i), _mm_set_epi64x(0x0c0d0e0f08090a0b, 0x0405060700010203));
    else
      m[i & 3] = _mm_sha256msg2_epu32(
          _mm_add_epi32(_mm_sha256msg1_epu32(m[i & 3], m[i + 1 & 3]), _mm_alignr_epi8(m[i + 3 & 3], m[i + 2 & 3], 4)),
          m[i + 3 & 3]);
    w = _mm_add_epi32(m[i & 3], _mm_loadu_si128((void *)(SHK + 4 * i)));
    t = _mm_sha256rnds2_epu32(t, s, w);
    s = _mm_sha256rnds2_epu32(s, t, _mm_shuffle_epi32(w, 14));
  }
  s = _mm_shuffle_epi32(_mm_add_epi32(s, s0), 0xB1);
  t = _mm_shuffle_epi32(_mm_add_epi32(t, t0), 0xB1);
  _mm_storeu_si128((void *)h, _mm_unpackhi_epi64(s, t));
  _mm_storeu_si128((void *)(h + 4), _mm_unpacklo_epi64(s, t));
}
static inline void fg1(const u32 *cv, const u32 *m, u32 c, u32 *o) {
  u32 h[16], w[16] = {0};
  memcpy(h, g_sm, 32);
  shc(h, m);
  memcpy(h + 8, h, 32);
  memcpy(w, cv, 32);
  w[8] = c;
  w[10] = 128;
  w[15] = __builtin_bswap32(8 * 808);
  shc(h, w);
  w[9] = 1;
  if ((c & 254) == 2)
    shc(h + 8, w);
  else
    memset(h + 8, 0, 32);
  for (int i = 0; i < 16; i++) o[i] = __builtin_bswap32(h[i]);
}
static inline void G1(const u32 *cv, const u32 *m, u32 c, u32 *o) {
  if (FGN(c))
    fg1(cv, m, c, o);
  else
    b3c(cv, m, c | (u64)GHI << 32, 64, GFL, o);
}
// lo = 0: the high half only (grinding)
AI void g16(const V *cv, const V *m, u32 c, V *o, V *hi, int lo) {
  if (!FGN(c)) {
    b3g16(cv, m, _mm512_set1_epi32(c), 64, GFL, o, hi);
    return;
  }
  V h[8], w[16];
  for (int i = 0; i < 8; i++) h[i] = _mm512_set1_epi32(g_sm[i]), w[i] = cv[i], w[8 + i] = _mm512_setzero_si512();
  s16(h, m, h, 0);
  w[8] = _mm512_set1_epi32(c);
  w[10] = _mm512_set1_epi32(128);
  w[15] = _mm512_set1_epi32(__builtin_bswap32(8 * 808));
  if (lo) s16(h, w, o, 1);
  if (hi) w[9] = _mm512_set1_epi32(1), s16(h, w, hi, 1);
}
