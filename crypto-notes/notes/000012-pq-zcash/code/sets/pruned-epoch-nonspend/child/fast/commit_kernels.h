// commit_kernels.h: kernels of the commitment (vector BLAKE3, additive FFT over k, ternary trees)
#pragma once
#include "field.h"
#include "arena.h"
#ifdef W16
enum { NL = 4, PW = 7 };
typedef __m128i VI;
#define IN_(n) _mm_##n
#define BQ(x) (x)
#elif defined PORT
#define IN_(n) _mm256_##n
#define BQ _mm256_broadcastsi128_si256
typedef __m256i VI;
enum { NL = 8, PW = 7 };
#else
enum { NL = 16, PW = 15 };
#endif
typedef u32 VU __attribute__((vector_size(4 * NL)));
typedef u64 VQ __attribute__((vector_size(4 * NL)));
typedef u8 VB __attribute__((vector_size(4 * NL)));
enum { NQ = NL / 2 };
static void *pbig(size_t n) {
  n = n + 4159 & ~4095ul;
  u8 *p = (u8 *)ar::get(n, 1);
  *(size_t *)p = n;
  return p + 64;
}
static void unbig(void *q) {
  if (!q) return;
  u8 *p = (u8 *)q - 64;
  ar::put(p);
}
#define UN _Pragma("GCC unroll 16")
template <int n> AI VU ror(VU x) {
#ifdef __aarch64__
  if (n == 16) return (VU)vrev32q_u16((uint16x8_t)x);
  if (n % 8) return (VU)vsriq_n_u32(vshlq_n_u32((uint32x4_t)x, 32 - n), (uint32x4_t)x, n);
#endif
#ifdef PORT
  if (n % 8 == 0) {
    VU p;
    UN for (int i = 0; i < NL; i++) p[i] = i % 4 * 0x04040404 + (n > 8 ? 0x01000302 : 0x00030201);
    return (VU)IN_(shuffle_epi8)((VI)x, (VI)p);
  }
#endif
  return x >> n | x << 32 - n;
}
static constexpr u8 SCH[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
#define GG(a, b, c, d, x, y)                                                                                                               \
  v[a] += v[b] + x;                                                                                                                        \
  v[d] = ror<16>(v[d] ^ v[a]);                                                                                                             \
  v[c] += v[d];                                                                                                                            \
  v[b] = ror<12>(v[b] ^ v[c]);                                                                                                             \
  v[a] += v[b] + y;                                                                                                                        \
  v[d] = ror<8>(v[d] ^ v[a]);                                                                                                              \
  v[c] += v[d];                                                                                                                            \
  v[b] = ror<7>(v[b] ^ v[c]);
// o = first half; returns the low 32 bits of word 7. m0, m1 = the halves of the block
static __attribute__((noinline)) VU GVx(VU *o, const VU *h, const VU *m0, const VU *m1, u64 T, VU ix = VU{}) {
  VU v[16], m[16], z = {}, h6 = h[6];
  UN for (int i = 0; i < 8; i++) v[i] = h[i], m[i] = m0[i], m[8 + i] = m1[i];
  UN for (int i = 0; i < 4; i++) v[8 + i] = z + IV4[i];
  v[12] = TAGS ? ix + (u32)T : z + (u32)T;
  v[13] = z + (u32)(T >> 32);
  v[14] = z + 64;
  v[15] = z + 27;
  UN for (int r = 0; r < 7; r++) {
    const u8 *s = SCH[r];
    GG(0, 4, 8, 12, m[s[0]], m[s[1]])
    GG(1, 5, 9, 13, m[s[2]], m[s[3]]) GG(2, 6, 10, 14, m[s[4]], m[s[5]]) GG(3, 7, 11, 15, m[s[6]], m[s[7]])
        GG(0, 5, 10, 15, m[s[8]], m[s[9]]) GG(1, 6, 11, 12, m[s[10]], m[s[11]]) GG(2, 7, 8, 13, m[s[12]], m[s[13]])
            GG(3, 4, 9, 14, m[s[14]], m[s[15]])
  }
  UN for (int i = 0; i < 8; i++) o[i] = v[i] ^ v[i + 8];
  return v[14] ^ h6;
}
// o[0..7] = transpose of NL pieces of 32 B, p[i] + off
AI void tr8(VU *o, const u64 *const *p, int off) {
#ifdef W16
  VI a[8], b[8];
  UN for (int i = 0; i < 8; i++) a[i] = _mm_loadu_si128((VI *)(p[i % 4] + off + i / 4 * 2));
#define U32(h) _mm_unpack##h##_epi32
#define U64(h) _mm_unpack##h##_epi64
#elif defined PORT
  typedef __m256i V;
  V a[8], b[8];
  UN for (int i = 0; i < 8; i++) a[i] =
      _mm256_loadu2_m128i((__m128i *)(p[i % 4 + 4] + off + i / 4 * 2), (__m128i *)(p[i % 4] + off + i / 4 * 2));
#define U32(h) _mm256_unpack##h##_epi32
#define U64(h) _mm256_unpack##h##_epi64
#else
  typedef __m512i V;
  V a[8], b[8];
  UN for (int i = 0; i < 4; i++) {
    V x = _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu_si256((__m256i *)(p[i] + off))),
                             _mm256_loadu_si256((__m256i *)(p[i + 4] + off)), 1),
      y = _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu_si256((__m256i *)(p[i + 8] + off))),
                             _mm256_loadu_si256((__m256i *)(p[i + 12] + off)), 1);
    a[i] = _mm512_shuffle_i64x2(x, y, 0x88);
    a[i + 4] = _mm512_shuffle_i64x2(x, y, 0xdd);
  }
#define U32(h) _mm512_unpack##h##_epi32
#define U64(h) _mm512_unpack##h##_epi64
#endif
  UN for (int q = 0; q < 8; q += 4) {
    b[0] = U32(lo)(a[q], a[q + 1]);
    b[1] = U32(hi)(a[q], a[q + 1]);
    b[2] = U32(lo)(a[q + 2], a[q + 3]);
    b[3] = U32(hi)(a[q + 2], a[q + 3]);
    o[q] = (VU)U64(lo)(b[0], b[2]);
    o[q + 1] = (VU)U64(hi)(b[0], b[2]);
    o[q + 2] = (VU)U64(lo)(b[1], b[3]);
    o[q + 3] = (VU)U64(hi)(b[1], b[3]);
  }
}
struct UR {
  VQ e, o;
}; // unreduced products of even and odd words
#ifdef W16
typedef __m128i TW;
AI TW tw(u64 t) { return _mm_cvtsi64_si128(t); }
AI UR clv(VQ x, TW t) { return {(VQ)_mm_clmulepi64_si128((VI)x, t, 0), (VQ)_mm_clmulepi64_si128((VI)x, t, 1)}; }
#elif defined PORT
typedef __m128i TW;
AI TW tw(u64 t) { return _mm_cvtsi64_si128(t); }
AI UR clv(VQ x, TW t) {
  __m128i a = _mm256_castsi256_si128((__m256i)x), b;
  {
    VQ y = x;
    asm("" : "+m"(y));
    b = ((__m128i *)&y)[1];
    __m128i p = _mm_clmulepi64_si128(t, b, 0), q = _mm_clmulepi64_si128(t, b, 16);
    asm("" : "+m"(p), "+m"(q));
    return {(VQ)_mm256_set_m128i(p, _mm_clmulepi64_si128(a, t, 0)), (VQ)_mm256_set_m128i(q, _mm_clmulepi64_si128(a, t, 1))};
  }
}
typedef __m256i VI;
#else
typedef __m512i TW;
AI TW tw(u64 t) { return _mm512_set1_epi64(t); }
AI UR clv(VQ x, TW t) { return {(VQ)_mm512_clmulepi64_epi128((TW)x, t, 0), (VQ)_mm512_clmulepi64_epi128((TW)x, t, 1)}; }
typedef __m512i VI;
#endif
AI VQ rdv(UR p) {
  VQ l = (VQ)U64(lo)((VI)p.e, (VI)p.o), h = (VQ)U64(hi)((VI)p.e, (VI)p.o);
  h ^= h >> 61 ^ h >> 60;
  h ^= h + h;
  return l ^ h ^ h << 3;
}
AI VQ mv(VQ x, TW t) { return rdv(clv(x, t)); }
static u64 OMT[4][256];
AI u64 omf(u64 x) { return OMT[0][x & 255] ^ OMT[1][x >> 8 & 255] ^ OMT[2][x >> 16 & 255] ^ OMT[3][x >> 24 & 255]; }
#ifndef LB
#define LB 6
#endif
struct Part {
  u64 *src = 0, *gs = 0, *buf = 0;
  long kc = 0;
  int w = 0, dl = 0;
  u64 lv = ~0ull;
}; // src[kc][w] coefficients, w multiple of 8; this part is a function of x >> dl; src = 0: zero rows; lv: bit i = some coefficient = i mod
   // 64 lies in a used row
// one or two butterfly levels on 2^lv points at base; s = source (kc valid points) or in place
static void bf1(VQ *d, const VQ *s, long h, long val, u64 t) {
  TW T = tw(t);
  long n = std::max(0L, std::min(h, val - h));
  for (long i = 0; i < n; i++) {
    VQ b = s[i + h], a = s[i] ^ mv(b, T);
    d[i] = a;
    d[i + h] = a ^ b;
  }
  for (long i = n; i < h; i++) d[i] = d[i + h] = i < val ? s[i] : VQ{};
}
AI void bf2(VQ *d, long q, u64 t, u64 t0) {
  TW T = tw(t), A = tw(t0), B = tw(t0 ^ CB[1]);
  for (long i = 0; i < q; i++) {
    VQ c = d[i + 2 * q], e = d[i + 3 * q], a = d[i] ^ mv(c, T), b = d[i + q] ^ mv(e, T);
    c ^= a;
    e ^= b;
    a ^= mv(b, A);
    c ^= mv(e, B);
    d[i] = a;
    d[i + q] = a ^ b;
    d[i + 2 * q] = c;
    d[i + 3 * q] = c ^ e;
  }
}
template <int C> static void bf3(VQ *d, const VQ *s, long q, long val, long y) {
  TW T[7];
  for (int j = 0; j < 7; j++) T[j] = tw(omf(j < 1 ? y >> 2 : j < 3 ? (y >> 1) + 2 * j - 2 : y + 2 * j - 6));
  for (long i = 0; i < q; i++) {
    VQ a[8];
    UN for (int j = 0; j < 4; j++) {
      a[j] = s[i + j * q];
      if (!C || i + (j + 4) * q < val) a[j + 4] = s[i + (j + 4) * q], a[j] ^= mv(a[j + 4], T[0]), a[j + 4] ^= a[j];
      else a[j + 4] = a[j];
    } // three levels; y = x >> lowest level; C: val >= 4q valid
    UN for (int j = 0; j < 4; j++) {
      int u = j / 2 * 4 + j % 2;
      a[u] ^= mv(a[u + 2], T[1 + j / 2]);
      a[u + 2] ^= a[u];
    }
    UN for (int j = 0; j < 4; j++) {
      a[2 * j] ^= mv(a[2 * j + 1], T[3 + j]);
      d[i + 2 * j * q] = a[2 * j];
      d[i + (2 * j + 1) * q] = a[2 * j] ^ a[2 * j + 1];
    }
  }
}
template <int NV> AI void ffs(VQ *d, int lv, long x, int nv_) {
  const int nv = NV ? NV : nv_;
  int l = lv;
  if (l & 1) bf1(d, d, nv << l - 1, nv << l, omf(x >> l - 1)), l--;
  for (; l; l -= 2) {
    u64 a = omf(x >> l - 1), b = omf(x >> l - 2);
    if (l == 2)
      for (int i = 0; i < 1 << lv - 2; i++) bf2(d + 4 * nv * i, nv, a ^ OMT[0][2 * i], b ^ OMT[0][4 * i]);
    else
      for (int i = 0; i < 1 << lv - l; i++) bf2(d + (nv * i << l), nv << l - 2, a ^ OMT[0][2 * i], b ^ OMT[0][4 * i]);
  }
}
static void ffti(VQ *d, int lv, long x, int nv) {
  if (lv <= 0) return;
  if (lv > 8) {
    bf1(d, d, (long)nv << lv - 1, (long)nv << lv, omf(x >> lv - 1));
    ffti(d, lv - 1, x, nv);
    ffti(d + ((long)nv << lv - 1), lv - 1, x + (1 << lv - 1), nv);
  } else if (nv == 16 / NQ) ffs<16 / NQ>(d, lv, x, 0);
  else ffs<0>(d, lv, x, nv);
}
#ifdef PORT
static void gb1(VQ *d, const VQ *s, long h, long val, u64 y) { bf1(d, s, h, val, omf(y)); }
static void gb2(VQ *d, long q, int, long y) { bf2(d, q, omf(y >> 1), omf(y)); }
#define gb3 bf3
#define gfs ffti
#else
#include "gfni.h"
#endif
static int cap(int d) { return d % 3 > 0; } // two tops a stratum in place of the last binary node
// F2-linear maps of words with no address read from the data; c[z] = image of bit z; n a multiple of 32 (16 with GFNI or W16)
#ifdef PORT
static void nb(__m128i *o, const u64 *c, int n) {
  for (int j = 0; j < 2 * n * n; j++) {
    u8 *q = (u8 *)(o + j);
    q[0] = 0;
    for (int e = 1; e < 16; e++) q[e] = q[e & e - 1] ^ c[j / n * 4 + __builtin_ctz(e)] >> j % n * 8;
  }
} // o[n nibble + output byte]
AI void sh8(VI *x, int n) {
  UN for (int l = 0; l < n; l++) {
    VI b[8];
    UN for (int i = 0; i < 4; i++) b[2 * i] = IN_(unpacklo_epi8)(x[i], x[i + 4]), b[2 * i + 1] = IN_(unpackhi_epi8)(x[i], x[i + 4]);
    UN for (int i = 0; i < 8; i++) x[i] = b[i];
  }
}
static void lmp(VI *x, const __m128i *m) {
  VI y[8] = {}, k = IN_(set1_epi8)(15);
  sh8(x, 4);
  for (int j = 0; j < 8; j++, m += 16) {
    VI l = x[j] & k, h = IN_(srli_epi16)(x[j], 4) & k;
    UN for (int o = 0; o < 8; o++) y[o] ^= IN_(shuffle_epi8)(BQ(m[o]), l) ^ IN_(shuffle_epi8)(BQ(m[8 + o]), h);
  }
  memcpy(x, y, sizeof y);
} // words in, byte planes out
struct Lm {
  __m128i t[128];
  void mk(const u64 *c) { nb(t, c, 8); }
  void run(u64 *d, const u64 *s, long n) {
    for (long i = 0; i < n; i += 8 * NQ) {
      VI x[8];
      memcpy(x, s + i, sizeof x);
      lmp(x, t);
      sh8(x, 3);
      memcpy(d + i, x, sizeof x);
    }
  }
};
#else
struct Lm {
  VQ t[16];
  void mk(const u64 *c) {
    for (int j = 0; j < 128; j++) t[j / 8][j % 8] = gmat(c, 2 * (j & 3) + j / 64, 2 * (j & 3 ^ j / 16 % 4) + j / 8 % 2);
  }
  void run(u64 *d, const u64 *s, long n) {
    for (long i = 0; i < n; i += 16) {
      Un x;
      memcpy(&x, s + i, 128);
      x = gper(gcv(gper(x, GP), t), GP + 2);
      memcpy(d + i, &x, 128);
    }
  }
};
#endif
static int ncol(int w) { return 1 + std::max(0, (w - 12 + 7) / 8); }
#define TN(a, b) TG(K_NODE, a, b)
#include "encode.h"
struct Tree {
  int lu = 0, um = 1, lv, t, d, jd, jt, mc, w;
  vector<Part> p;
  vector<VU *> a;
  vector<int> hb;
  long nx;
  int nz;
  VU pre[8]; // lv level, t strata, d depth, jd idle bits, jt idle bits used in the tree, mc compact bits, w words a column; a[g] = nodes on hb[g] low bits
  static void get(const VU *a, long i, u64 *o) {
    for (int j = 0; j < 8; j++) ((u32 *)o)[j] = a[i / NL * 8 + j][i % NL];
  }
  static void put(VU *a, long i, const u64 *o) {
    for (int j = 0; j < 8; j++) a[i / NL * 8 + j][i % NL] = ((u32 *)o)[j];
  }
  long ix(int g, long s, long x) { return (s << std::max(0, hb[g] - jt)) + ((x & (1L << hb[g]) - 1) >> jt); }
  static VU lane() {
    VU r;
    for (int i = 0; i < NL; i++) r[i] = i;
    return r;
  }
  void hcol(const u64 *c, u64 *o, u64 x) {
    u64 b[8], y[8];
    memcpy(y, c, 32);
    for (int j = 0; j < ncol(w); j++) {
      for (int i = 0; i < 8; i++) b[i] = 4 + 8 * j + i < w ? c[4 + 8 * j + i] : 0;
      G(y, b, TG(K_COL, lv, j) | x * TAGS, y);
    }
    memcpy(o, y, 32);
  }
  void hash(long x, long c0, long n) {
    for (long e = x + n; x < e && x < nx; x += NL) {
      VU h[8], m[16], *o = a[0] + x / NL * 8;
      int q = 0, of = 0, lq = -1;
      const u64 *pt[NL];
      auto nxt = [&](VU *y, int real) {
        while (q < p.size() && of == p[q].w) q++, of = 0;
        if (real) {
          if (q >= p.size() || !p[q].src) memset(y, 0, 8 * sizeof(VU));
          else {
            if (lq != q) {
              lq = q;
              for (int i = 0; i < NL; i++) pt[i] = p[q].buf + ((x + i - c0) >> p[q].dl) * p[q].w;
            }
            tr8(y, pt, of);
          }
        }
        of += 4;
      };
      nxt(h, !nz);
      for (int j = 0; j < ncol(w); j++) {
        nxt(m, j >= nz);
        nxt(m + 8, j >= nz);
        if (j >= nz) GVx(j == ncol(w) - 1 ? o : h, j && j == nz ? pre : h, m, m + 8, TG(K_COL, lv, j), lane() + (u32)x << jt);
      }
    }
  }
  void rec(int l, long x, long c0, int first) {
    if (x >= nx) return;
    if (l <= LB && !first) {
      for (auto &q : p)
        if (q.src && !(x & (1L << q.dl) - 1)) gfs((VQ *)(q.buf + ((x - c0) >> q.dl) * q.w), std::max(0, l - q.dl), x >> q.dl, q.w / NQ);
      hash(x, c0, 1L << l);
      return;
    }
    int two = !first && l > LB + 1;
    if (l > LB + 2) {
      two = 2;
      for (auto &q : p)
        if (q.src && (l - q.dl < 3 && l > q.dl || first && q.kc < 1L << l - q.dl - 1)) two = !first;
    }
    for (auto &q : p)
      if (q.src) {
        int e = l - q.dl, nv = q.w / NQ;
        long y = x >> q.dl;
        VQ *b = (VQ *)(q.buf + ((x - c0) >> q.dl) * q.w);
        if (two > 1) {
          if (first) gb3<1>(b, (VQ *)q.gs, (long)nv << e - 3, q.kc * nv, y >> e - 3);
          else if (e > 0) gb3<0>(b, b, (long)nv << e - 3, 0, y >> e - 3);
        } else if (first) gb1(b, (VQ *)q.gs, (long)nv << e - 1, q.kc * nv, y >> e - 1);
        else if (two && e > 1) gb2(b, nv << e - 2, 1, y >> e - 2);
        else if (e > 0 && !(x & (1L << q.dl) - 1)) gb1(b, b, (long)nv << e - 1, (long)nv << e, y >> e - 1);
      }
    for (int i = 0; i < 2 << two; i++) rec(l - 1 - two, x + ((long)i << l - 1 - two), c0, 0);
  }
  void col(long x, u64 *c) {
    long y = x >> jd;
    for (auto &q : p) {
      memset(c, 0, 8 * q.w);
      if (q.src) {
        vector<u64> X(q.kc);
        X[0] = 1;
        for (long i = 0; i < q.kc; i++) {
          if (i) X[i] = km(X[i & i - 1], om(y >> q.dl >> __builtin_ctzl(i)));
          TW T = tw(X[i]);
          for (int j = 0; j < q.w / NQ; j++) ((VQ *)c)[j] ^= mv(((VQ *)(q.src + i * q.w))[j], T);
        }
      }
      c += q.w;
    }
  } // plain evaluation, small sizes
  static int ar(int h) { return h >= 3 ? 3 : 1; }
  void node(int g, u64 (*c)[4], int n, u64 *o, u64 (*mid)[4], u64 x) {
    u64 b[8] = {}, y[8];
    x *= TAGS;
    if (n == 1) {
      memcpy(b, c[1], 32);
      G(c[0], b, TN(lv, 2 * g) | x, y);
      memcpy(o, y, 32);
      return;
    }
    static const u8 I[3][3] = {{0, 1, 2}, {4, 5, 6}, {3, 7, 8}};
    for (int j = 0; j < 3; j++) {
      memcpy(b, c[I[j][1]], 32);
      memcpy(b + 4, c[I[j][2]], 32);
      G(c[I[j][0]], b, TN(lv, 2 * g) | x | TAGS * (j > 1 ? 5 : j) << hb[g + 1], y);
      memcpy(mid[j], y, 32);
    }
    G(mid[0], mid[1], TN(lv, 2 * g + 1) | x, y);
    memcpy(o, y, 32);
  } // child 4p+2q+r, c[8] = 0
  void build() {
    jt = mc || TAGS ? std::min(jd, d) : d;
    nx = (long)t << d - jt;
    for (int h = d;; h -= ar(h)) {
      hb.push_back(h);
      a.push_back((VU *)pbig(32 * (((long)t << std::max(0, h - jt)) + NL)));
      if (h == cap(d)) break;
    }
    int wp = 0, wl = 0;
    for (auto &q : p) wp += q.w, wl += q.src ? q.w >> q.dl : 0;
    if (!mc && !TAGS || jd > d || nx % NL) {
      u64 *c = (u64 *)pbig(8 * wp), o[4];
      for (long i = 0; i < nx; i++) {
        if (mc || !i || TAGS) col(i << jt, c), hcol(c, o, i << jt);
        put(a[0], i, o);
      }
      unbig(c);
    } else if (TAGS && mc < 18 && nx <= 1 << 23 && wp <= 192 && WD(mc > 5, (-w & 63) < 13 && mc > 7) && (4 * wl >= 3 * w || mc > 12))
      en::tree(a[0], p, w, mc, nx, lv, jt, 1, 0, lu, um);
    else if (WD(0, NL == 8 && mc > 8 && TAGS && p.size() == 1 && en::narrow(a[0], p[0], w, mc, nx, lv, jt)))
      ;
    else {
      int mc = std::max(this->mc, 5), z = 0;
      for (auto &q : p) {
        if (q.src) break;
        z += q.w;
      }
      nz = z < 12 || TAGS ? 0 : std::min(ncol(w) - 1, 1 + (z - 12) / 8);
      VU zz[8] = {};
      for (int j = 0; j < nz; j++) GVx(pre, j ? pre : zz, zz, zz, TG(K_COL, lv, j));
      for (auto &q : p) q.gs = q.src;
#ifndef PORT
      for (auto &q : p)
        if (q.src) {
          q.gs = (u64 *)pbig(8 * q.w * q.kc + 4096) + 256;
          for (long i = 0; i < q.kc * q.w / 16; i++) ((Un *)q.gs)[i] = gcv(gper(((Un *)q.src)[i], GP), GC[1]);
        }
#endif
      _Pragma("omp parallel") {
        Tree L = *this;
        _Pragma("omp critical") for (auto &q : L.p) if (q.src) q.buf = (u64 *)pbig((8L * q.w << mc - q.dl) + 4096);
        _Pragma("omp for schedule(dynamic)") for (long c = 0; c < nx; c += 1L << mc) L.rec(mc, c, c, 1);
        _Pragma("omp critical") for (auto &q : L.p) unbig(q.buf);
      }
      for (auto &q : p)
        if (q.gs != q.src) unbig(q.gs - 256);
    }
    for (int g = 0; g + 1 < hb.size(); g++) {
      int h = hb[g + 1], n = hb[g] - h;
      long m = 1L << std::max(0, h - jt);
      if (h >= jt && m >= NL) {
        VU z[8] = {};
#ifdef __aarch64__
        if (m >= 16 && TAGS) {
          _Pragma("omp parallel for schedule(dynamic, 64)") for (long j = 0; j < t * m; j += 16) {
            long s = j / m, i = j % m;
            en::V c[24], md[24], cn[2];
            auto get = [&](int p, int k) {
              VU *q = a[g] + ((s * m << n) + k * m + i) / 4 * 8;
              for (int e = 0; e < 32; e++) ((VU *)(c + 8 * p + e % 8))[e / 8] = k < 8 ? q[e] : VU{};
            };
            auto call = [&](en::V *o, en::V *in, u64 T, u32 x) {
              for (int e = 0; e < 4; e++) ((VU *)cn)[e] = (lane() + (u32)(i + 4 * e) << jt) + (u32)(s << d) + x + (u32)T, ((VU *)cn)[4 + e] = VU{} + (u32)(T >> 32);
              en::b3_half(o, in, in + 8, cn, 64, 27);
            };
            if (n == 1) get(0, 0), get(1, 1), get(2, 8), call(md, c, TN(lv, 2 * g), 0);
            else {
              get(0, 0), get(1, 1), get(2, 2), call(md, c, TN(lv, 2 * g), 0);
              get(0, 4), get(1, 5), get(2, 6), call(md + 8, c, TN(lv, 2 * g), 1u << h);
              get(0, 3), get(1, 7), get(2, 8), call(md + 16, c, TN(lv, 2 * g), 5u << h);
              call(md, md, TN(lv, 2 * g + 1), 0);
            }
            for (int e = 0; e < 32; e++) a[g + 1][j / 4 * 8 + e] = ((VU *)(md + e % 8))[e / 8];
          }
          continue;
        }
#endif
        _Pragma("omp parallel for") for (long s = 0; s < t; s++) for (long i = 0; i < m; i += NL) {
          VU md[24];
          auto c = [&](int k) { return a[g] + ((s * m << n) + k * m + i) / NL * 8; };
          VU *o = a[g + 1] + (s * m + i) / NL * 8;
          u64 T = TN(lv, 2 * g);
          VU x = (lane() + (u32)i << jt) + (u32)(s << d);
          if (n == 1) GVx(o, c(0), c(1), z, T, x);
          else
            GVx(md, c(0), c(1), c(2), T, x), GVx(md + 8, c(4), c(5), c(6), T, x + (1u << h)), GVx(md + 16, c(3), c(7), z, T, x + (5u << h)),
                GVx(o, md, md + 8, md + 16, TN(lv, 2 * g + 1), x);
        }
      } else
        for (long s = 0; s < t; s++)
          for (long i = 0; i < m; i++) {
            u64 c[9][4] = {}, o[4], md[3][4];
            if (!mc && s && !TAGS) get(a[g + 1], 0, o);
            else {
              for (int k = 0; k < 1 << n; k++) get(a[g], ix(g, s, (long)k << h | i << jt), c[k]);
              node(g, c, n, o, md, s << d | i << jt);
            }
            put(a[g + 1], s * m + i, o);
          }
    }
  }
  void tops(vector<u64> &o) {
    int c = cap(d);
    o.resize(4 * t << c);
    for (int s = 0; s < t << c; s++) get(a.back(), ix(hb.size() - 1, s >> c, s & c), &o[4 * s]);
  }
  void path(Tr &T, long s, long x) {
    if (TAGS) x &= -(1L << jt);
    for (int g = 0; g + 1 < hb.size(); g++) {
      int h = hb[g + 1], n = hb[g] - h, k = x >> h & (1 << n) - 1;
      u64 c[9][4] = {}, o[4], md[3][4];
      for (int j = 0; j < 1 << n; j++) get(a[g], ix(g, s, (long)j << h | x & (1L << h) - 1), c[j]);
      if (n == 1) {
        T.raw(c[k ^ 1], 4);
        continue;
      }
      node(g, c, n, o, md, s << d | x & (1L << h) - 1);
      static const u8 I[3][3] = {{0, 1, 2}, {4, 5, 6}, {3, 7, 8}};
      int b = k % 4 == 3 ? 2 : k / 4;
      for (int j = 0; j < 3; j++)
        if (I[b][j] != k) T.raw(c[I[b][j]], 4);
      for (int j = 0; j < 3; j++)
        if (j != b) T.raw(md[j], 4);
    }
  }
  void rel() {
    for (auto x : a) unbig(x);
    a.clear();
    hb.clear();
    for (auto &q : p) unbig(q.src);
    p.clear();
  }
};
// message ending in a nonce word; low g bits of the ground word are 0 (least nonce)
template <int P> static u32 gr(const u32 *h, const u32 *b, u64 T, u32 c, u32 k) {
  VU z = {}, n;
  for (int i = 0; i < NL; i++) n[i] = c + i;
  for (u32 e = c + 1024; c < e; c += NL, n += z + (u32)NL) {
    VU v[16], m[16];
    UN for (int i = 0; i < 16; i++) m[i] = i < 2 * P   ? z + b[i]
                                           : i > 2 * P ? z
                                                       : n,
                                    v[i] = z + (i < 8    ? h[i]
                                                : i < 12 ? IV4[i - 8]
                                                : i < 14 ? (u32)(T >> i % 2 * 32)
                                                : i < 15 ? 64
                                                         : 27); // least nonce in [c, c + 1024), nonce = word P
    UN for (int r = 0; r < 7; r++) {
      const u8 *s = SCH[r];
      GG(0, 4, 8, 12, m[s[0]], m[s[1]])
      GG(1, 5, 9, 13, m[s[2]], m[s[3]]) GG(2, 6, 10, 14, m[s[4]], m[s[5]]) GG(3, 7, 11, 15, m[s[6]], m[s[7]])
          GG(0, 5, 10, 15, m[s[8]], m[s[9]]) GG(1, 6, 11, 12, m[s[10]], m[s[11]]) GG(2, 7, 8, 13, m[s[12]], m[s[13]])
              GG(3, 4, 9, 14, m[s[14]], m[s[15]])
    }
    VU y = (v[14] ^ h[6]) & k;
#ifdef PORT
    u32 a = IN_(movemask_epi8)((VI)(y == z));
    if (a) return c + __builtin_ctz(a) / 4;
#else
    u32 a = _mm512_testn_epi32_mask((VI)y, (VI)y);
#endif
    if (a) return c + __builtin_ctz(a);
  }
  return ~0u;
}
#ifdef __aarch64__
extern "C" void b3_full(void *o, const void *key, const void *message, const void *counter, u32 length, u32 flags);
static u32 gr16(int P, const u32 *h, const u32 *b, u64 T, u32 c, u32 k) {
  VU key[32], m[64], cn[8], o[64];
  for (int i = 0; i < 64; i++) m[i] = VU{} + (i / 4 < 2 * P ? b[i / 4] : 0);
  for (int i = 0; i < 32; i++) key[i] = VU{} + h[i / 4];
  for (int i = 0; i < 8; i++) cn[i] = VU{} + (u32)(T >> i / 4 * 32);
  for (u32 e = c + 1024; c < e; c += 16) {
    for (int i = 0; i < 4; i++) m[8 * P + i] = VU{0, 1, 2, 3} + (c + 4 * i);
    b3_full(o, key, m, cn, 64, 27);
    for (int i = 0; i < 4; i++)
      if (u32 a = _mm_movemask_epi8((VI)((o[56 + i] & k) == VU{}))) return c + 4 * i + __builtin_ctz(a) / 4;
  }
  return ~0u;
}
#endif
static u32 (*const GR[8])(const u32 *, const u32 *, u64, u32, u32) = {gr<0>, gr<1>, gr<2>, gr<3>, gr<4>, gr<5>, gr<6>, gr<7>};
static E grind(Tr &T, vector<u64> m, int g) {
  int L = m.size(), f = L / 8 * 8;
  T.pf.insert(T.pf.end(), m.begin(), m.begin() + f);
  if (f) T.absorb(m.data(), f);
  u64 b[8] = {};
  memcpy(b, m.data() + f, 8 * (L - f));
  volatile u32 best = ~0u;
  u32 nx = 0;
  u64 tg = TG(K_STEP, T.n);
  _Pragma("omp parallel") for (;;) {
    u32 c0 = __atomic_fetch_add(&nx, 1024, __ATOMIC_RELAXED), hit = ~0u;
    if (c0 > best) break;
#if defined LIBRARY || defined CAPPED
    if (c0 >= 64ull << g) STOP;
#endif
#ifdef __aarch64__
    hit = gr16(L - f, (u32 *)T.st, (u32 *)b, tg, c0, (1u << g) - 1);
#else
    hit = GR[L - f]((u32 *)T.st, (u32 *)b, tg, c0, (1u << g) - 1);
#endif
    if (~hit) { _Pragma("omp critical") if (hit < best) best = hit; }
  }
  b[L - f] = best;
  return T.send(b, L - f + 1);
}
