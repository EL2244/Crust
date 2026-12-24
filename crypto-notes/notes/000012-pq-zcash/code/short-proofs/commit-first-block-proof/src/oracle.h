// oracle.h: the tagged BLAKE3 oracle. G(cv, blk; t) = output block t of keyed BLAKE3 (key cv) on the 64 bytes blk. A
// call on lanes x0..19 with tag x20 = (i, kind, j, lane): t = i | j<<32 | kind<<44 | lane<<48 | u<<52 | 4<<54 kind 3:
// G(IV, x0..7; u0). 13: G(x0..3, x4..11; u0). 4, 14: y = G(x0..3, fill; u0) | (u1) | (u2). Else c = G(x0..3, x4..11;
// u0), o = G(c, x12..19; u1); kind 1: i = 0 but at u1, y4, y5, y20 = o4, o5, o6, y6..19 = G(o, fill; u2) | (u3)
#pragma once
// Word types: O1 is a 32-bit word, O8 holds eight words side by side, and O8u is an unaligned alias of O8.
// OW is the widest vector: sixteen words with AVX-512VL, else eight. OU unrolls the loops of a compression.
typedef uint32_t O1;
typedef O1 O8 __attribute__((vector_size(32)));
typedef O1 O8u __attribute__((vector_size(32), aligned(8), may_alias));
typedef char OC __attribute__((vector_size(32)));
#ifdef __AVX512VL__
typedef O1 OW __attribute__((vector_size(64)));
#else
typedef O8 OW;
#endif
#define OU _Pragma("GCC unroll 16")
// OIV: the BLAKE3 IV.
// OS: the message word order of each of the seven rounds, eight words per half-round.
static constexpr O1 OIV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                              0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static constexpr u8 OS[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
// OTAG: the prefix 4 in the top ten bits of every counter of the slice.
enum { OTAG = 4 };
// Fills the fixed block of squeezes. Word 0 is IV word 0, and word i is IV word i mod 8 rotated left by i,
// so the sixteen words are unequal.
template <class T> AI void ofl(T *f) {
  OU for (int i = 0; i < 16; i++)
    f[i] = T{} + (i ? OIV[i % 8] << i | OIV[i % 8] >> 32 - i : OIV[0]);
} // the block of squeezes
// Rotates each 32-bit word right by n. On AVX2, a byte shuffle does it when n is 8 or 16.
template <int n, class T> AI T oro(T a) {
#if !defined __AVX512VL__ && defined __AVX2__
  if constexpr (sizeof(T) > 4 && n % 8 == 0)
    return (T)_mm256_shuffle_epi8(
        (__m256i)a,
        n == 8 ? _mm256_set_epi64x(0x0c0f0e0d080b0a09, 0x0407060500030201, 0x0c0f0e0d080b0a09, 0x0407060500030201)
               : _mm256_set_epi64x(0x0d0c0f0e09080b0a, 0x0504070601000302, 0x0d0c0f0e09080b0a, 0x0504070601000302));
  else
#endif
    return a >> n | a << 32 - n;
}
// One BLAKE3 compression with n output words (8 or 16): cv h, message m, counter low word l and high word t.
// It uses block length 64 and flags 27 (chunk start, chunk end, root, keyed hash). T may be a scalar or a vector.
template <int n, class T> AI void oG(T *o, const T *h, const T *m, T l, T t) {
  T v[16];
  OU for (int i = 0; i < 12; i++)
    v[i] = i < 8 ? h[i] : T{} + OIV[i - 8];
  v[12] = l;
  v[13] = t;
  v[14] = T{} + 64;
  v[15] = T{} + 27;
  // Seven rounds as fourteen half-rounds: even ones mix the columns of v, and odd ones mix its diagonals.
  OU for (int r = 0; r < 14; r++) {
    const int q = r & 1;
    const u8 *s = OS[r / 2] + 8 * q;
#define OH(k, x, y)                                                                                                    \
  OU for (int a = 0; a < 4; a++)                                                                                       \
    v[a] = v[a] + m[s[2 * a + k]] + v[4 | a + q & 3];                                                                  \
  OU for (int a = 0; a < 4; a++)                                                                                       \
    v[12 | a + 3 * q & 3] = oro<x>(v[12 | a + 3 * q & 3] ^ v[a]);                                                      \
  OU for (int a = 0; a < 4; a++)                                                                                       \
    v[8 | a + 2 * q & 3] += v[12 | a + 3 * q & 3];                                                                     \
  OU for (int a = 0; a < 4; a++)                                                                                       \
    v[4 | a + q & 3] = oro<y>(v[4 | a + q & 3] ^ v[8 | a + 2 * q & 3]);
    OH(0, 16, 12) OH(1, 8, 7)
  }
  // Output: words 8..n-1 are v[i] xor h[i-8], and words 0..7, the new cv, are v[i] xor v[8+i].
  OU for (int i = 8; i < n; i++)
    o[i] = v[i] ^ h[i - 8];
  OU for (int i = 0; i < 8; i++)
    o[i] = v[i] ^ v[8 + i];
}
// Takes the tag's high word (kind in bits 0-7, j from bit 8, lane from bit 20). It returns counter bits 32-63:
// j, then kind (low four bits) at 12, lane at 16, and the prefix at 22. Callers OR u in at bit 20.
template <class T> AI T oth(T a) {
  return a >> 8 & 4095 | (a & 15) << 12 | (a >> 20 & 15) << 16 | OTAG << 22;
} // high half of t from the high half of the tag
// oG kept out of line, for the callers below.
template <int n, class T> static __attribute__((noinline)) void oN(T *o, const T *h, const T *m, T l, T t) {
  oG<n>(o, h, m, l, t);
}
// Class of a call, from the low four bits of its kind: 1 for a step, 3 for a node, 2 for a squeeze (kinds 4, 14),
// 4 for a short last column call (kind 13), and 0 for a pair of compressions (kind 2 and all others).
AI int ocl(int k) { return "\0\1\0\3\2\0\0\0\0\0\0\0\0\4\2\0"[k & 15]; }
// Runs one tagged call of class c on 21 lanes x, given as 42 words with the tag in x[40], x[41]. Output y follows
// the header: 8 words for classes 3 and 4, three 16-word squeezes for class 2, 8 words for a pair (class 0),
// and 44 words for a transcript step (class 1).
template <class T> AI void oF(T *y, const T *x, int c) {
  T z[16] = {}, l = x[40], t = oth(x[41]), e[16], f[16];
  ofl(f);
  if (c > 2) {
    OU for (int i = 0; i < 8; i++)
      z[i] = T{} + OIV[i];
    c > 3 ? oN<8>(y, x, x + 8, l, t) : oN<8>(y, z, x, l, t);
  } else if (c > 1)
    for (int u = 0; u < 3; u++) oN<16>(y + 16 * u, x, f, l, t | u << 20);
  else if (oN<8>(e, x, x + 8, c ? z[0] : l, t), !c)
    oN<8>(y, e, x + 24, l, t | 1 << 20);
  else {
    oN<16>(e, e, x + 24, l, t | 1 << 20);
    for (int u = 2; u < 4; u++) oN<16>(y + 16 * u - 20, e, f, z[0], t | u << 20);
    OU for (int i = 0; i < 14; i++)
      y[i + i / 12 * 28] = e[i];
    y[42] = y[43] = z[0];
  }
}
// Applies the tagged call to one 25-lane state in place. The call's kind is read from the tag s[20].
static void ob1(u64 *s) {
  O1 y[50] = {};
  oF(y, (O1 *)s, ocl(s[20] >> 32));
  memcpy(s, y, 200);
}
// Eight calls at once. p holds, for each lane, the eight calls' values side by side. The lanes are split into
// low and high words for oF, and the 25 output lanes are written back in place in the same order.
static void ob8(void *p) {
  O8 x[42], y[50], o[50] = {};
  O8u *s = (O8u *)p;
  for (int i = 0; i < 21; i++)
    x[2 * i] = __builtin_shuffle(s[2 * i], s[2 * i + 1], O8{0, 2, 8, 10, 4, 6, 12, 14}),
          x[2 * i + 1] = __builtin_shuffle(s[2 * i], s[2 * i + 1], O8{1, 3, 9, 11, 5, 7, 13, 15});
  O8 k;
  int m = 0;
  for (int i = 0; i < 8; i++) m |= 1 << (k[i] = ocl(x[41][i]));
  int n = m & 6 ? 50 : 8; // eight calls side by side, one pass a class
  if (m & m - 1)
    for (; m; m &= m - 1) {
      int c = __builtin_ctz(m);
      memset(y, 0, sizeof y);
      oF(y, x, c);
      for (int i = 0; i < n; i++) o[i] |= y[i] & (O8)(k == c);
    }
  else
    oF(o, x, k[0]);
  for (int i = 0; i < 50; i += 2)
    s[i] = __builtin_shuffle(o[i], o[i + 1], O8{0, 8, 1, 9, 4, 12, 5, 13}),
    s[i + 1] = __builtin_shuffle(o[i], o[i + 1], O8{2, 10, 3, 11, 6, 14, 7, 15});
}
// Nonce search of a transcript step x. c is the cv after its first compression (u0, counter low word 0),
// t is the counter's high word, and m is the second message block (lanes 12..19).
struct ON {
  O1 c[8], t;
  const O1 *m;
  ON(const u64 *x) : t(oth<O1>(x[20] >> 32)), m((O1 *)(x + 12)) {
    oN<8, O1>(c, (O1 *)x, (O1 *)x + 8, 0, t);
  }
  // nonce search of a step: least nonce in [a, e) with the bits k of o6 zero, else e
  __attribute__((noinline)) u64 find(u64 a, u64 e, O1 k) const {
    constexpr O1 n = sizeof(OW) / 4;
    OW h[8], w[16], o[16], l;
    OU for (int i = 0; i < 16; i++)
      w[i] = OW{} + m[i], h[i / 2] = OW{} + c[i / 2];
    OU for (int i = 0; i < n; i++)
      l[i] = a + i;
    for (; a < e; a += n, l += n) {
      oG<16>(o, h, w, l, OW{} + (t | 1 << 20));
#ifdef __AVX512VL__
      int z = _mm512_testn_epi32_mask((__m512i)o[12], _mm512_set1_epi32(k));
#else
      int z = _mm256_movemask_ps((__m256)((o[12] & k) == 0));
#endif
      if (z) return std::min(e, a + __builtin_ctz(z));
    }
    return e;
  }
#ifdef __AVX512VL__
  // Like find, but a hit must also give q squeezed positions whose bits mk lie below n, and must then satisfy ok,
  // which sees the positions as words of x from lane 6. Returns the first such nonce, scanning up from a, else e.
  template <class A> u64 findq(u64 a, u64 e, O1 k, int q, O1 mk, O1 n, A ok) const {
    OW h[8], w[16], o[32], l, z[16];
    ofl(z);
    O1 b[32];
    int nb = 0;
    OU for (int i = 0; i < 16; i++)
      w[i] = OW{} + m[i], h[i / 2] = OW{} + c[i / 2], l[i] = a + i;
    while (a < e || nb) {
      for (; a < e && nb < 16; a += 16, l += 16) {
        oG<16>(o, h, w, l, OW{} + (t | 1 << 20));
        if (int y = _mm512_testn_epi32_mask((V)o[12], _mm512_set1_epi32(k)))
          VS(b + nb, _mm512_maskz_compress_epi32(y, (V)l)), nb += __builtin_popcount(y);
      } // hits by sixteen: q positions (& mk) below n, then ok
      // For a batch of up to sixteen hits: the second compression (u1), whose squeezes u = 2, 3, ... give the
      // positions. Hits with a position out of range are dropped.
      int y = nb < 16 ? (1 << nb) - 1 : 65535;
      OW s[8];
      oN<8>(s, h, w, (OW)VL(b), OW{} + (t | 1 << 20));
      for (int i = 0; i < q && y; i++) {
        if (i % 16 == 0) oN<16>(o + i, s, z, OW{}, OW{} + (t | i / 16 + 2 << 20));
        y = _mm512_mask_cmplt_epu32_mask(y, (V)(o[i] & mk), _mm512_set1_epi32(n));
      }
      // Offer the surviving hits to ok, in nonce order.
      for (; y; y &= y - 1) {
        u64 x[25];
        int j = __builtin_ctz(y);
        for (int i = 0; i < q; i++) ((O1 *)(x + 6))[i] = o[i][j];
        if (ok(x)) return b[j];
      }
      // Shift the remaining hits to the front of the buffer.
      nb = std::max(0, nb - 16);
      VS(b, VL(b + 16));
    }
    return e;
  }
#endif
  // Recomputes the q positions of nonce a: squeezes u = 2, 3, ... of the second compression, written into o from
  // lane 6.
  void pos(u64 a, u64 *o, int q) const {
    O1 e[8], z[16];
    ofl(z);
    oN<8, O1>(e, c, m, a, t | 1 << 20);
    for (int u = 0; 16 * u < q; u++) oN<16, O1>((O1 *)(o + 6 + 8 * u), e, z, 0, t | u + 2 << 20);
  }
};
#ifdef __AVX512VL__
// Splits sixteen 64-bit lanes, eight in a and eight in b, into one vector of low words and one of high words.
AI void oin(OW *o, V a, V b) {
  o[0] = (OW)_mm512_shuffle_ps((__m512)a, (__m512)b, 0x88);
  o[1] = (OW)_mm512_shuffle_ps((__m512)a, (__m512)b, 0xdd);
}
// Inverse of oin: rejoins the eight output words of sixteen calls into four 64-bit lanes, eight vectors in all.
AI void oout(V *o, const OW *y) {
  OU for (int i = 0; i < 4; i++)
    o[i] = _mm512_unpacklo_epi32((V)y[2 * i], (V)y[2 * i + 1]),
    o[4 + i] = _mm512_unpackhi_epi32((V)y[2 * i], (V)y[2 * i + 1]);
}
// sixteen calls: a[g], b[g] = groups of four lanes of two octets; o = both digests
static void oc16(V *o, V *const *a, V *const *b, V s, V t, int sh) {
  // s, t hold the tags of the sixteen calls. a[0] and b[0] are the keys, and a[1..4], b[1..4] are the two message
  // blocks.
  OW h[8], m[16], g[2];
  oin(g, s, t);
  g[1] = oth(g[1]);
  OU for (int i = 0; i < 4; i++)
    oin(h + 2 * i, a[0][i], b[0][i]);
  // One compression per u, with u = 0 and u = 1 chained through the cv. sh = 1 runs only u = 0, the short last call.
  for (int u = 0; u < 2 - sh; u++) {
    OU for (int i = 0; i < 8; i++)
      oin(m + 2 * i, a[1 + 2 * u + i / 4][i % 4], b[1 + 2 * u + i / 4][i % 4]);
    oG<8>(h, h, m, g[0], g[1] | u << 20);
  }
  oout(o, h);
}
// Sixteen tree nodes G(IV, left||right). a[i] and a[8+i] hold message lane i for calls 0-7 and 8-15,
// and s, t hold the tags. o receives the digests.
static void on16(V *o, const V *a, V s, V t) {
  OW h[8], m[16], g[2];
  oin(g, s, t);
  OU for (int i = 0; i < 8; i++)
    oin(m + 2 * i, a[i], a[8 + i]), h[i] = OW{} + OIV[i];
  oG<8>(h, h, m, g[0], oth(g[1]));
  oout(o, h);
}
#endif
