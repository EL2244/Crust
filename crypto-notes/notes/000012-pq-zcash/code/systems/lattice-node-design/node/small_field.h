// 64-bit field q=2^64-2^32+1, cubic extension x^3=7, BLAKE3 trees, interleaved RS
#pragma once
#include "field.h"
#include <algorithm>
typedef unsigned u32;
typedef __m512i VI;
typedef u32 W16 __attribute__((vector_size(64)));
const u64 GQ = 0xffffffff00000001ULL, GE = 0xffffffffULL;
static inline u64 gr(u128 x) {
  u64 lo = x, hi = x >> 64, t = lo - (hi >> 32);
  if (lo < (hi >> 32)) t -= GE;
  u64 r = t + (hi & GE) * GE;
  if (r < t) r += GE;
  return r >= GQ ? r - GQ : r;
}
static inline u64 gm(u64 a, u64 b) { return gr((u128)a * b); }
static inline u64 gs(u64 a, u64 b) { return a - b + (a < b ? GQ : 0); }
static inline u64 ga(u64 a, u64 b) { return gs(a, GQ - b); }
static inline u64 gi(i64 x) { return x < 0 ? GQ + x : x; }
static inline u64 gi128(__int128 x) { return x < 0 ? gs(0, gr(-x)) : gr(x); }
static u64 gpw(u64 a, u64 e) {
  u64 r = 1;
  for (; e; e >>= 1) {
    if (e & 1) r = gm(r, a);
    a = gm(a, a);
  }
  return r;
}
struct X {
  u64 a, b, c;
};
static const X X0 = {0, 0, 0}, X1 = {1, 0, 0};
static inline X operator+(const X& x, const X& y) { return X{ga(x.a, y.a), ga(x.b, y.b), ga(x.c, y.c)}; }
static inline X operator-(const X& x, const X& y) { return X{gs(x.a, y.a), gs(x.b, y.b), gs(x.c, y.c)}; }
static inline X operator*(const X& x, u64 s) { return X{gm(x.a, s), gm(x.b, s), gm(x.c, s)}; }
static inline X operator*(const X& x, const X& y) {
  u64 b = gm(y.b, 7), c = gm(y.c, 7);
  return X{ga(ga(gm(x.a, y.a), gm(x.b, c)), gm(x.c, b)), ga(ga(gm(x.a, y.b), gm(x.b, y.a)), gm(x.c, c)),
           ga(ga(gm(x.a, y.c), gm(x.b, y.b)), gm(x.c, y.a))};
}
static inline bool operator!=(const X& x, const X& y) { return x.a != y.a || x.b != y.b || x.c != y.c; }
#define SV _mm512_set1_epi64
static inline VI vgm(VI a, VI b, VI bh) {
  VI m = SV(GE), ah = _mm512_srli_epi64(a, 32), ll = _mm512_mul_epu32(a, b), lh = _mm512_mul_epu32(a, bh),
     hl = _mm512_mul_epu32(ah, b), hh = _mm512_mul_epu32(ah, bh);
  VI t0 = _mm512_add_epi64(hl, _mm512_srli_epi64(ll, 32)), t1 = _mm512_add_epi64(lh, _mm512_and_si512(t0, m)),
     hi = _mm512_add_epi64(_mm512_add_epi64(hh, _mm512_srli_epi64(t0, 32)), _mm512_srli_epi64(t1, 32)),
     lo = _mm512_mask_shuffle_epi32(ll, 0xaaaa, t1, (_MM_PERM_ENUM)0xa0);
  VI h = _mm512_srli_epi64(hi, 32), t = _mm512_sub_epi64(lo, h);
  t = _mm512_mask_sub_epi64(t, _mm512_cmplt_epu64_mask(lo, h), t, m);
  VI r = _mm512_add_epi64(t, _mm512_mul_epu32(hi, m));
  r = _mm512_mask_add_epi64(r, _mm512_cmplt_epu64_mask(r, t), r, m);
  return _mm512_min_epu64(r, _mm512_add_epi64(r, m));
}
static inline VI vgs(VI a, VI b) {
  VI s = _mm512_sub_epi64(a, b);
  return _mm512_mask_add_epi64(s, _mm512_cmplt_epu64_mask(a, b), s, SV(GQ));
}
static inline VI vga(VI a, VI b) { return vgs(a, _mm512_sub_epi64(SV(GQ), b)); }
const int DMX = 21;
static u64* GT;  // GT[k]=w^bitrev(k); prefix-closed: serves every domain 2^D, D<=DMX
static void ginit(int D) {
  GT = al<u64>(1 << (D - 1));
  GT[0] = 1;
  for (int s = 0; s < D - 1; s++) {
    u64 w = gpw(7, (GQ - 1) >> (s + 2));
    for (int k = 0; k < 1 << s; k++) GT[(1 << s) + k] = gm(GT[k], w);
  }
}
static u64 gpt(u32 q) {
  static u64 w[24];
  if (!w[0])
    for (int s = 0; s < 24; s++) w[s] = gpw(7, (GQ - 1) >> (s + 2));
  u64 t = 1;
  for (int s = 0; q >> (s + 1); s++)
    if (q >> (s + 1) & 1) t = gm(t, w[s]);
  return q & 1 ? gs(0, t) : t;
}  // point of leaf q
static inline VI lga(VI a, VI t) {
  VI s = _mm512_add_epi64(a, t);
  return _mm512_mask_add_epi64(s, _mm512_cmplt_epu64_mask(s, t), s, SV(GE));
}  // a any word, t canonical
static inline VI can(VI r) { return _mm512_min_epu64(r, _mm512_add_epi64(r, SV(GE))); }
template <int c>
static inline __attribute__((always_inline)) void r4(VI* a, int l, u32 k) {
  VI w = SV(GT[k]), wh = SV(GT[k] >> 32), u = SV(GT[2 * k]), uh = SV(GT[2 * k] >> 32), v = SV(GT[2 * k + 1]),
     vh = SV(GT[2 * k + 1] >> 32);
  for (int j = 0; j < l; j++) {
    VI t = vgm(a[j + 2 * l], w, wh), s = vgm(a[j + 3 * l], w, wh), x0 = lga(a[j], t), x2 = vgs(a[j], t),
       x1 = vgm(lga(a[j + l], s), u, uh), x3 = vgm(vgs(a[j + l], s), v, vh);
    if (c) {
      x0 = can(x0);
      x2 = can(x2);
    }
    a[j] = c ? vga(x0, x1) : lga(x0, x1);
    a[j + l] = vgs(x0, x1);
    a[j + 2 * l] = c ? vga(x2, x3) : lga(x2, x3);
    a[j + 3 * l] = vgs(x2, x3);
  }
}
static void n4(VI* a, int n, u32 k) {
  if (n == 16) {
    r4<0>(a, 4, k);
    for (int i = 0; i < 4; i++) r4<1>(a + 4 * i, 1, 4 * k + i);
    return;
  }
  r4<0>(a, n / 4, k);
  for (int i = 0; i < 4; i++) n4(a + i * n / 4, n / 4, 4 * k + i);
}
static void nt(VI* a, const VI* c, int m, int n, u32 k) {
  if (__builtin_ctz(n) & 1) {
    int l = n / 2;
    VI w = SV(GT[k]), wh = SV(GT[k] >> 32);
    for (int j = 0; j < m - l; j++) {
      VI t = vgm(c[j + l], w, wh);
      a[j] = lga(c[j], t);
      a[j + l] = vgs(c[j], t);
    }
    for (int j = m - l; j < l; j++) a[j] = a[j + l] = c[j];
    n4(a, l, 2 * k);
    n4(a + l, l, 2 * k + 1);
  } else {
    memcpy(a, c, 64 * m);
    memset(a + m, 0, 64 * (n - m));
    n4(a, n, k);
  }
}  // n/2<m<=n
static const u32 BIV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                           0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
template <class V>
static inline __attribute__((always_inline)) void b3(V* cv, const V* m0, V ctr, u32 fl) {
  V z = ctr - ctr, s[16], m[16], t[16];
  for (int i = 0; i < 8; i++) s[i] = cv[i];
  for (int i = 0; i < 4; i++) s[8 + i] = z + BIV[i];
  s[12] = ctr;
  s[13] = z;
  s[14] = z + 64u;
  s[15] = z + fl;
  for (int i = 0; i < 16; i++) m[i] = m0[i];
#define RO(x, n) ((x) >> n | (x) << (32 - n))
#define GG(a, b, c, d, x, y)  \
  s[a] += s[b] + x;           \
  s[d] = RO(s[d] ^ s[a], 16); \
  s[c] += s[d];               \
  s[b] = RO(s[b] ^ s[c], 12); \
  s[a] += s[b] + y;           \
  s[d] = RO(s[d] ^ s[a], 8);  \
  s[c] += s[d];               \
  s[b] = RO(s[b] ^ s[c], 7);
  static const int pm[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
#pragma GCC unroll 7
  for (int r = 0; r < 7; r++) {
    GG(0, 4, 8, 12, m[0], m[1])
    GG(1, 5, 9, 13, m[2], m[3])
    GG(2, 6, 10, 14, m[4], m[5]) GG(3, 7, 11, 15, m[6], m[7]) GG(0, 5, 10, 15, m[8], m[9])
        GG(1, 6, 11, 12, m[10], m[11]) GG(2, 7, 8, 13, m[12], m[13]) GG(3, 4, 9, 14, m[14], m[15])
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++) t[i] = m[pm[i]];
#pragma GCC unroll 16
    for (int i = 0; i < 16; i++) m[i] = t[i];
  }
  for (int i = 0; i < 8; i++) cv[i] = s[i] ^ s[i + 8];
}
static inline void tr16(const VI* r, W16* o) {
  VI a[16], b[16];
  for (int i = 0; i < 8; i++) {
    a[2 * i] = _mm512_unpacklo_epi32(r[2 * i], r[2 * i + 1]);
    a[2 * i + 1] = _mm512_unpackhi_epi32(r[2 * i], r[2 * i + 1]);
  }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 2; j++) {
      b[4 * i + 2 * j] = _mm512_unpacklo_epi64(a[4 * i + j], a[4 * i + j + 2]);
      b[4 * i + 2 * j + 1] = _mm512_unpackhi_epi64(a[4 * i + j], a[4 * i + j + 2]);
    }
  for (int j = 0; j < 4; j++) {
    VI p = _mm512_shuffle_i32x4(b[j], b[4 + j], 0x88), q = _mm512_shuffle_i32x4(b[j], b[4 + j], 0xdd),
       s = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0x88), t = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0xdd);
    o[j] = (W16)_mm512_shuffle_i32x4(p, s, 0x88);
    o[4 + j] = (W16)_mm512_shuffle_i32x4(q, t, 0x88);
    o[8 + j] = (W16)_mm512_shuffle_i32x4(p, s, 0xdd);
    o[12 + j] = (W16)_mm512_shuffle_i32x4(q, t, 0xdd);
  }
}
struct Dg {
  u32 w[8];
};
static Dg hleaf(const u64* x, int ns) {
  Dg d;
  memcpy(d.w, BIV, 32);
  for (int s = 0; s < ns; s++) {
    u32 m[16];
    memcpy(m, x + 8 * s, 64);
    b3<u32>(d.w, m, 0, (s == 0) | (s == ns - 1) * 10);
  }
  return d;
}  // BLAKE3 of 64*ns bytes, for ns<=16 (one chunk); seal.h uses ns<=8
static Dg hnode(const Dg& a, const Dg& b) {
  Dg d;
  u32 m[16];
  memcpy(d.w, BIV, 32);
  memcpy(m, &a, 32);
  memcpy(m + 8, &b, 32);
  b3<u32>(d.w, m, 0, 27);
  return d;
}  // keyed BLAKE3 of the 64 bytes, key = IV words
static void prg(const unsigned char* k, void* o, size_t n, u32 c0 = 0) {
  u32 kw[8];
  memcpy(kw, k, 32);
  W16 z = {}, m[16] = {}, ix;
  for (int q = 0; q < 16; q++) ix[q] = c0 + q;
  for (size_t i = 0; i < n; i += 512, ix += 16u) {
    W16 cv[8];
    for (int q = 0; q < 8; q++) cv[q] = z + kw[q];
    m[0] = ix;
    b3<W16>(cv, m, z, 27);
    memcpy((char*)o + i, cv, 512);
  }
}  // keyed; n rounded up to 512
struct Tree {
  int D, n, ns, Dm = 0;
  const u64* m;
  Dg* t = 0;  // m: n rows of 8*ns words; leaf q = the 8*ns column polynomials at gpt(q)
  void build(const u64* m_, int n_, int ns_, int D_) {
    m = m_;
    n = n_;
    ns = ns_;
    D = D_;
    if (D > Dm) t = al<Dg>(2 << (Dm = D));
    int lg = 4;
    while (1 << lg < n) lg++;
    int N = 1 << lg;
    static VI *a = al<VI>(1 << 15), *c = al<VI>(9 << 14);
    static W16* cv = al<W16>(1 << 14);
    W16 z = {};
    for (int s = 0; s < ns; s++)
      for (int i = 0; i < n; i++) c[s * n + i] = _mm512_loadu_si512(m + 8 * (i * ns + s));
    for (int j = 0; j < 1 << (D - lg); j++) {
      for (int s = 0; s < ns; s++) {
        nt(a, c + s * n, n, N, j);
        for (int g = 0; g < N / 16; g++) {
          W16 w[16], *v = cv + 8 * g;
          tr16(a + 16 * g, w);
          if (!s)
            for (int q = 0; q < 8; q++) v[q] = z + BIV[q];
          b3<W16>(v, w, z, (s == 0) | (s == ns - 1) * 10);
        }
      }
      for (int g = 0; g < N / 16; g++) out(cv + 8 * g, t + (1 << D) + j * N + 16 * g);
    }
    for (int l = D - 1; l >= 0; l--) {
      if (l < 4)
        for (int i = 1 << l; i < 2 << l; i++) t[i] = hnode(t[2 * i], t[2 * i + 1]);
      else
        for (int i = 1 << l; i < 2 << l; i += 16) {
          W16 w[16], v[8];
          tr16((const VI*)(t + 2 * i), w);
          for (int q = 0; q < 8; q++) v[q] = z + BIV[q];
          b3<W16>(v, w, z, 27);
          out(v, t + i);
        }
    }
  }
  static inline void out(const W16* v, Dg* o) {
    VI r[16];
    W16 w[16];
    for (int i = 0; i < 8; i++) r[i] = r[i + 8] = (VI)v[i];
    tr16(r, w);
    for (int i = 0; i < 16; i++) memcpy(o + i, &w[i], 32);
  }
  void leaf(u32 q, u64* o) {
    u64 x = gpt(q);
    int h = ns > 4 ? 1 : 4;
    u64 y = gpw(x, h);
    VI w = SV(y), wh = SV(y >> 32), a[16];
    int L = ns * h;
    for (int s = 0; s < L; s++) a[s] = SV(0);
    for (int i = (n - 1) / h * h; i >= 0; i -= h)
      for (int s = 0; s < L; s++)
        a[s] = vga(vgm(a[s], w, wh), i * ns + s < n * ns ? _mm512_loadu_si512(m + 8 * (i * ns + s)) : SV(0));
    for (int s = 0; s < ns; s++) {
      VI r = a[(h - 1) * ns + s];
      for (int k = h - 2; k >= 0; k--) r = vga(vgm(r, SV(x), SV(x >> 32)), a[k * ns + s]);
      _mm512_storeu_si512(o + 8 * s, r);
    }
  }
};
// o[l][u] = sum_row c[l][row]*x[row][u]; xp holds row pairs interleaved; |c|<=16, n even
static void imat(const int16_t* c, int L, const int16_t* xp, int n, i64* o) {
  memset(o, 0, L * 512);
  for (int b = 0; b < n; b += 256) {
    int e = std::min(n, b + 256);
    for (int l = 0; l < L; l += 4) {
      VI a[16];
      for (auto& x : a) x = SV(0);
      for (int i = b; i < e; i += 2) {
        const VI* x = (const VI*)(xp + 64 * i);
        for (int k = 0; k < 4; k++) {
          VI w = _mm512_set1_epi32(*(const int*)(c + (size_t)(l + k) * n + i));
          for (int q = 0; q < 4; q++) a[4 * k + q] = _mm512_dpwssd_epi32(a[4 * k + q], x[q], w);
        }
      }
      const int* p = (const int*)a;
      for (int k = 0; k < 256; k++) o[64 * l + k] += p[k];
    }
  }
}
