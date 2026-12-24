// commit_kernels.h: kernels of the commitment (vector BLAKE3, additive FFT over k, ternary trees)
#pragma once
#include "field.h"
#include <sys/mman.h>
#ifdef PORT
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
  u8 *p = (u8 *)mmap(0, n, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (n >= 2 << 20) madvise(p, n, MADV_HUGEPAGE);
  *(size_t *)p = n;
  return p + 64;
}
static void unbig(void *q) {
  if (!q) return;
  u8 *p = (u8 *)q - 64;
  munmap(p, *(size_t *)p);
}
#define UN _Pragma("GCC unroll 16")
template <int n> AI VU ror(VU x) {
#ifdef PORT
  if (n == 16)
    return (VU)_mm256_shuffle_epi8((__m256i)x, _mm256_setr_epi8(2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4,
                                                                5, 10, 11, 8, 9, 14, 15, 12, 13));
  if (n == 8)
    return (VU)_mm256_shuffle_epi8((__m256i)x, _mm256_setr_epi8(1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 1, 2, 3, 0, 5, 6, 7,
                                                                4, 9, 10, 11, 8, 13, 14, 15, 12));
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
#ifdef EXTRACT
  VU hh[8], t0 = v[12];
  for (int i = 0; i < 8; i++) hh[i] = h[i];
#endif

  UN for (int r = 0; r < 7; r++) {
    const u8 *s = SCH[r];
    GG(0, 4, 8, 12, m[s[0]], m[s[1]])
    GG(1, 5, 9, 13, m[s[2]], m[s[3]]) GG(2, 6, 10, 14, m[s[4]], m[s[5]]) GG(3, 7, 11, 15, m[s[6]], m[s[7]])
        GG(0, 5, 10, 15, m[s[8]], m[s[9]]) GG(1, 6, 11, 12, m[s[10]], m[s[11]]) GG(2, 7, 8, 13, m[s[12]], m[s[13]])
            GG(3, 4, 9, 14, m[s[14]], m[s[15]])
  }
  UN for (int i = 0; i < 8; i++) o[i] = v[i] ^ v[i + 8];
#ifdef EXTRACT
  if (lg_on && (T >> 32 & 15) > 3)
    for (int j = 0; j < NL; j++) {
      LE_ e;
      e.T = T >> 32 << 32 | t0[j];
      for (int i = 0; i < 8; i++) ((u32 *)e.in)[i] = hh[i][j], ((u32 *)e.o)[i] = o[i][j];
      for (int i = 0; i < 16; i++) ((u32 *)e.in)[8 + i] = m[i][j];
      LG_.push_back(e);
    }
#endif
  return v[14] ^ h6;
}
// o[0..7] = transpose of NL pieces of 32 B, p[i] + off
AI void tr8(VU *o, const u64 *const *p, int off) {
#ifdef PORT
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
#ifdef PORT
typedef __m128i TW;
AI TW tw(u64 t) { return _mm_cvtsi64_si128(t); }
AI UR clv(VQ x, TW t) {
  __m128i a = _mm256_castsi256_si128((__m256i)x), b = _mm256_extracti128_si256((__m256i)x, 1);
  return {(VQ)_mm256_set_m128i(_mm_clmulepi64_si128(b, t, 0), _mm_clmulepi64_si128(a, t, 0)),
          (VQ)_mm256_set_m128i(_mm_clmulepi64_si128(b, t, 1), _mm_clmulepi64_si128(a, t, 1))};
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
}; // src[kc][w] coefficients, w multiple of 8; this part is a function of x >> dl; src = 0: zero rows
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
static int ncol(int w) { return 1 + std::max(0, (w - 12 + 7) / 8); }
#define TN(a, b) TG(K_NODE, a, b)
struct Tree {
  int lv, t, d, jd, jt, mc, w;
  vector<Part> p;
  vector<VU *> a;
  vector<int> hb;
  long nx;
  int nz;
  VU pre[8]; // level, strata, depth, idle bits, idle bits used in the tree, compact bits, words a column; a[g] = nodes on hb[g] low bits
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
    int wp = 0;
    for (auto &q : p) wp += q.w;
    if (!mc && !TAGS || jd > d || nx % NL) {
      u64 *c = (u64 *)pbig(8 * wp), o[4];
      for (long i = 0; i < nx; i++) {
        if (mc || !i || TAGS) col(i << jt, c), hcol(c, o, i << jt);
        put(a[0], i, o);
      }
      unbig(c);
    } else {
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
    if (TAGS) x &= -1L << jt;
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
static E grind(Tr &T, vector<u64> m, int g) {
  int L = m.size(), f = L / 8 * 8;
  T.pf.insert(T.pf.end(), m.begin(), m.begin() + f);
  if (f) T.absorb(m.data(), f);
  u64 b[8] = {};
  memcpy(b, m.data() + f, 8 * (L - f));
  VU h[8], x[16], o[8], z = {}, ln;
  for (int i = 0; i < 16; i++) {
    x[i] = z + ((u32 *)b)[i];
    if (i < 8) h[i] = z + ((u32 *)T.st)[i];
    if (i < NL) ln[i] = i;
  }
  for (u32 c = 0;; c += NL) {
    x[2 * (L - f)] = ln + c;
    VU r = GVx(o, h, x, x + 8, TG(K_STEP, T.n)) & (1u << g) - 1;
    VU e = (VU)(r == z);
    u32 any = 0;
    for (int i = 0; i < NL; i++) any |= e[i];
    if (any) {
      int i = 0;
      while (r[i]) i++;
      b[L - f] = c + i;
      break;
    }
  }
  return T.send(b, L - f + 1);
}
