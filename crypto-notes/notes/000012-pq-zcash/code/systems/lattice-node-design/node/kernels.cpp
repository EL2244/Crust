// kernels of kernels.h and vectors.h
#include "vectors.h"
#include "kernels.h"
#include <algorithm>
typedef __m512d D;
typedef __m512i I;
F *KA, *KB, TW[64];
double commit_maxerr = 0;
#include <sys/mman.h>
const int H = 32, BR = 64, GG = BR / 8, NL = 8, LB = (255 + NL) / NL, KL = KAP * NL, KMAX = 42;
int commit_redone = 0;
extern char __bss_start[], _end[];  // zeroed arena on huge pages (never freed); the same advice for static tables
void* hugeal(size_t b) {
  static char *p, *e;
  if (!p) {
    size_t x = ((size_t)__bss_start + 4095) & ~4095ULL;
    madvise((void*)x, ((size_t)_end - x) & ~4095ULL, MADV_HUGEPAGE);
  }
  b = (b + 127 + 1024) & ~63ULL;
  if (!p || p + b > e) {
    size_t n = std::max(b, (size_t)16 << 20) + (2 << 20);
    p = (char*)mmap(0, n, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    e = p + n;
    p = (char*)(((size_t)p + (2 << 20) - 1) >> 21 << 21);
    madvise(p, e - p, MADV_HUGEPAGE);
  }
  p += b;
  return p - b;
}
template <class T>
static T* hal(size_t n) {
  size_t b = (n * sizeof(T) + (4 << 20)) >> 21 << 21;
  void* p = aligned_alloc(2 << 20, b);
  madvise(p, b, MADV_HUGEPAGE);
  memset(p, 0, b);
  return (T*)p;
}
static double tr[H], ti[H], wr[H], wi[H], *key, *accs;
static D* Sb;
static u64 *B43, *bk;
static int NPT;
static inline void fw(D* r, D* m) {
  for (int j = 1; j < H; j++) {
    D a = r[j], b = m[j], c = _mm512_set1_pd(tr[j]), s = _mm512_set1_pd(ti[j]);
    r[j] = _mm512_fmsub_pd(a, c, b * s);
    m[j] = _mm512_fmadd_pd(a, s, b * c);
  }
#pragma GCC unroll 5
  for (int l = H / 2, st = 1; l >= 1; l /= 2, st *= 2)
    for (int b = 0; b < H; b += 2 * l)
      for (int j = 0; j < l; j++) {
        D ar = r[b + j], ai = m[b + j], br = r[b + j + l], bi = m[b + j + l];
        r[b + j] = ar + br;
        m[b + j] = ai + bi;
        if (j == 0) {
          r[b + l] = ar - br;
          m[b + l] = ai - bi;
        } else if (j * st == H / 4) {
          r[b + j + l] = bi - ai;
          m[b + j + l] = ar - br;
        } else {
          D xr = ar - br, xi = ai - bi, c = _mm512_set1_pd(wr[j * st]), s = _mm512_set1_pd(wi[j * st]);
          r[b + j + l] = _mm512_fmsub_pd(xr, c, xi * s);
          m[b + j + l] = _mm512_fmadd_pd(xr, s, xi * c);
        }
      }
}
static inline void bw(D* r, D* m) {
  for (int l = 1, st = H / 2; l < H; l *= 2, st /= 2)
    for (int b = 0; b < H; b += 2 * l)
      for (int j = 0; j < l; j++) {
        D c = _mm512_set1_pd(wr[j * st]), s = _mm512_set1_pd(-wi[j * st]);
        D br = r[b + j + l], bi = m[b + j + l];
        D xr = br * c - bi * s, xi = br * s + bi * c, ar = r[b + j], ai = m[b + j];
        r[b + j] = ar + xr;
        m[b + j] = ai + xi;
        r[b + j + l] = ar - xr;
        m[b + j + l] = ai - xi;
      }
  for (int j = 0; j < H; j++) {
    D a = r[j], b = m[j], c = _mm512_set1_pd(tr[j] / H), s = _mm512_set1_pd(-ti[j] / H);
    r[j] = a * c - b * s;
    m[j] = a * s + b * c;
  }
}
// signed 320-bit value (t[4] signed, |value|<2^316) mod p, as a raw word
static inline F red5(const u64* t) {
  i64 hi = (i64)(t[4] << 2 | t[3] >> 62);
  u64 a = hi < 0 ? -(u64)hi : hi;
  u128 c = (u128)a * P0;
  F m;
  m.l[0] = c;
  c = (c >> 64) + (u128)a * P1;
  m.l[1] = c;
  m.l[2] = c >> 64;
  m.l[3] = 0;
  F lo = {{t[0], t[1], t[2], t[3] & (P3 - 1)}};
  return hi < 0 ? lo + m : lo - m;
}
template <int L, int n>
static inline F comb(const i64* o, int st) {
  u64 t[5];
  __int128 c = 0;
#pragma GCC unroll 4
  for (int w = 0; w < 4; w++) {
#pragma GCC unroll 10
    for (int l = 0; l < n; l++)
      if (l * L / 64 == w) c += (__int128)o[l * st] << (l * L % 64);
    t[w] = (u64)c;
    c >>= 64;
  }
  t[4] = (u64)c;
  return red5(t);
}
static inline F comb32(I a, I b) {  // 32 signed int32 at weights 256^b
  I x = _mm512_add_epi64(_mm512_srai_epi64(_mm512_slli_epi64(a, 32), 32),
                         _mm512_slli_epi64(_mm512_srai_epi64(a, 32), 8)),
    y = _mm512_add_epi64(_mm512_srai_epi64(_mm512_slli_epi64(b, 32), 32),
                         _mm512_slli_epi64(_mm512_srai_epi64(b, 32), 8));
  I e = _mm512_permutex2var_epi64(x, _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0), y),
    o = _mm512_permutex2var_epi64(x, _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1), y);
  alignas(64) i64 q[8];
  _mm512_store_si512(q, _mm512_add_epi64(e, _mm512_slli_epi64(o, 16)));
  return comb<32, 8>(q, 1);
}
static inline u64 bitsat(const F& a, int p, int L) {
  int w = p >> 6, s = p & 63;
  u64 x = a.l[w] >> s;
  if (s + L > 64 && w < 3) x |= a.l[w + 1] << (64 - s);
  return x & ((1ULL << L) - 1);
}
static void keytab2();
static void keytab() {
  static i64 lim[8][64][NL];
  for (int rho = 0; rho < KAP; rho++)
    for (int i = 0; i < NR; i += 8) {
      for (int e = 0; e < 8; e++)
        for (int u = 0; u < 64; u++) {
          const F& a = KA[((size_t)rho * NR + i + e) * 64 + u];
          i64 c = 0;
          for (int l = 0; l < NL; l++) {
            i64 x = bitsat(a, LB * l, LB) + c;
            c = (l < NL - 1 && x >= (1LL << (LB - 1)));
            lim[e][u][l] = x - (c << LB);
          }
        }
      for (int l = 0; l < NL; l++) {
        alignas(64) double r[H][8], m[H][8];
        for (int j = 0; j < H; j++)
          for (int e = 0; e < 8; e++) {
            r[j][e] = lim[e][j][l];
            m[j][e] = lim[e][j + H][l];
          }
        fw((D*)r, (D*)m);
        int w = rho * NL + l;
        for (int j = 0; j < H; j++) {
          double* p =
              key + (((((size_t)(i / BR) * H + j) * (KL / 2) + w / 2) * GG + (i % BR) / 8) * 4 + (w & 1) * 2) * 8;
          memcpy(p, r[j], 64);
          memcpy(p + 8, m[j], 64);
        }
      }
    }
  NPT = 1;
  for (int i = 0; i < NC; i++)
    if (KB[i].l[1] | KB[i].l[2] | KB[i].l[3]) NPT = 3;
  for (int hf = 0; hf < 2 * NR; hf++)
    for (int u = 0; u < 32; u++)
      for (int l = 0; l < 6; l++)
        B43[((size_t)(l / 2) * 2 * NR + hf) * 64 + (l & 1) * 32 + u] = bitsat(KB[hf * 32 + u], 43 * l, 43);
  keytab2();
}
void (*key_edit)() = 0;
void keygen() {
  for (int j = 0; j < H; j++) {
    tr[j] = cosl(M_PIl * j / 64);
    ti[j] = sinl(M_PIl * j / 64);
    wr[j] = cosl(2 * M_PIl * j / H);
    wi[j] = sinl(2 * M_PIl * j / H);
  }
  u64 e[4] = {(P0 - 1) >> 7 | P1 << 57, P1 >> 7, P3 << 57, P3 >> 7};
  F psi = fpow(fu(5), e, 4);
  if (fpow(psi, 64) != -F1) abort();
  for (int k = 0; k < 64; k++) {
    int b = 0;
    for (int j = 0; j < 6; j++) b |= (k >> j & 1) << (5 - j);
    TW[k] = fpow(psi, b);
  }
  KA = al<F>((size_t)KAP * NC);
  KB = al<F>(NC);
  for (size_t i = 0; i < (size_t)KAP * NC; i++) KA[i] = hashF(TAGA, i);
  for (int i = 0; i < NC; i++) {
    F h = hashF(TAGB, i & (NC / 2 - 1));
    int j = 0;
    while (h.l[j] >= -59ULL) j++;
    KB[i] = raw(h.l[j]);
  }  // the halves of KB are equal, so that low and high columns have one name function; each digest reads one half
  if (key_edit) key_edit();
  key = hal<double>((size_t)KL * NC);
  accs = hal<double>((size_t)H * (KL / 2) * KMAX * 4 + 64);
  Sb = hal<D>((size_t)H * (GG * KMAX * 2 + 1));
  B43 = hal<u64>((size_t)NC * 6);
  bk = hal<u64>(256 * 384);
  keytab();
}
static inline void tr8(const int8_t* s, int8_t* o) {
  I r[8], a[8], b[8];
  for (int e = 0; e < 8; e++) r[e] = _mm512_loadu_si512(s + e * 64);
  for (int e = 0; e < 4; e++) {
    a[2 * e] = _mm512_unpacklo_epi8(r[2 * e], r[2 * e + 1]);
    a[2 * e + 1] = _mm512_unpackhi_epi8(r[2 * e], r[2 * e + 1]);
  }
  for (int e = 0; e < 2; e++) {
    b[4 * e] = _mm512_unpacklo_epi16(a[4 * e], a[4 * e + 2]);
    b[4 * e + 1] = _mm512_unpackhi_epi16(a[4 * e], a[4 * e + 2]);
    b[4 * e + 2] = _mm512_unpacklo_epi16(a[4 * e + 1], a[4 * e + 3]);
    b[4 * e + 3] = _mm512_unpackhi_epi16(a[4 * e + 1], a[4 * e + 3]);
  }
  for (int e = 0; e < 4; e++) {
    _mm512_store_si512(o + 128 * e, _mm512_unpacklo_epi32(b[e], b[e + 4]));
    _mm512_store_si512(o + 128 * e + 64, _mm512_unpackhi_epi32(b[e], b[e + 4]));
  }
}
static inline D ldu(const int8_t* o, int u) {
  return _mm512_cvtepi32_pd(
      _mm256_cvtepi8_epi32(_mm_loadl_epi64((const __m128i*)(o + ((u >> 1) & 7) * 64 + (u >> 4) * 16 + (u & 1) * 8))));
}
static inline D h2(D a, D b) { return _mm512_unpacklo_pd(a, b) + _mm512_unpackhi_pd(a, b); }
static inline D h4(D a, D b) { return _mm512_shuffle_f64x2(a, b, 0x88) + _mm512_shuffle_f64x2(a, b, 0xdd); }
#define FM(x, a, b) asm("vfmadd231pd %2,%1,%0" : "+v"(x) : "v"(a), "v"(b))
#define FN(x, a, b) asm("vfnmadd231pd %2,%1,%0" : "+v"(x) : "v"(a), "v"(b))
template <int nc, int np>
static __attribute__((noinline)) void tl(const double* kp, const D* S, int st, double* ac, const int* act,
                                         const char* pf) {
  for (int w = 0; w < KL / 2; w++, ac += KMAX * 4) {
    D x[24];
#pragma GCC unroll 24
    for (int e = 0; e < 24; e++) x[e] = _mm512_setzero_pd();
    const D* s = S;
#pragma GCC unroll 1
    for (int g = 0; g < GG; g++, kp += 32, s += st, pf += 64 * np) {
#pragma GCC unroll 4
      for (int e = 0; e < np; e++) _mm_prefetch(pf + 64 * e, _MM_HINT_T1);
      D a0 = _mm512_load_pd(kp), a1 = _mm512_load_pd(kp + 8), a2 = _mm512_load_pd(kp + 16),
        a3 = _mm512_load_pd(kp + 24);
#pragma GCC unroll 6
      for (int v = 0; v < nc; v++) {
        D sr = s[v * 2];
        FM(x[v * 4], a0, sr);
        FM(x[v * 4 + 1], a1, sr);
        FM(x[v * 4 + 2], a2, sr);
        FM(x[v * 4 + 3], a3, sr);
      }
#pragma GCC unroll 6
      for (int v = 0; v < nc; v++) {
        D si = s[v * 2 + 1];
        FN(x[v * 4], a1, si);
        FM(x[v * 4 + 1], a0, si);
        FN(x[v * 4 + 2], a3, si);
        FM(x[v * 4 + 3], a2, si);
      }
    }
#pragma GCC unroll 3
    for (int v = 0; v < nc; v += 2) {
      D* y = x + v * 4;
      D o = h4(h4(h2(y[0], y[1]), h2(y[2], y[3])), h4(h2(y[4], y[5]), h2(y[6], y[7])));
      double* p = ac + act[v] * 4;
      _mm256_store_pd(p, _mm256_load_pd(p) + _mm512_castpd512_pd256(o));
      if (v + 1 < nc) {
        p = ac + act[v + 1] * 4;
        _mm256_store_pd(p, _mm256_load_pd(p) + _mm512_extractf64x4_pd(o, 1));
      }
    }
  }
}
template <int nc>
static void tiles(const double* kp, const D* S, int st, double* ac, const int* act, const double* pf, int np) {
  (np == 0 ? tl<nc, 0> : np == 1 ? tl<nc, 1> : np == 2 ? tl<nc, 2> : tl<nc, 4>)(kp, S, st, ac, act, (const char*)pf);
}
// forward transform of 8 rows in two register passes (radix 4, then radix 8); same arithmetic as fw
#define AI static inline __attribute__((always_inline))
AI void bt(D& ar, D& ai, D& br, D& bi, int e) {
  D xr = ar - br, xi = ai - bi;
  ar = ar + br;
  if (e == H / 4) {
    br = bi - ai;
    ai = ai + bi;
    bi = xr;
    return;
  }
  ai = ai + bi;
  if (e == 0) {
    br = xr;
    bi = xi;
  } else {
    D c = _mm512_set1_pd(wr[e]), s = _mm512_set1_pd(wi[e]);
    br = _mm512_fmsub_pd(xr, c, xi * s);
    bi = _mm512_fmadd_pd(xr, s, xi * c);
  }
}
static inline void tr16(const int16_t* s, int16_t* o) {
  for (int h = 0; h < 2; h++) {
    I r[8], a[8], b[8];
    for (int e = 0; e < 8; e++) r[e] = _mm512_loadu_si512(s + e * 64 + 32 * h);
    for (int e = 0; e < 4; e++) {
      a[2 * e] = _mm512_unpacklo_epi16(r[2 * e], r[2 * e + 1]);
      a[2 * e + 1] = _mm512_unpackhi_epi16(r[2 * e], r[2 * e + 1]);
    }
    for (int e = 0; e < 2; e++) {
      b[4 * e] = _mm512_unpacklo_epi32(a[4 * e], a[4 * e + 2]);
      b[4 * e + 1] = _mm512_unpackhi_epi32(a[4 * e], a[4 * e + 2]);
      b[4 * e + 2] = _mm512_unpacklo_epi32(a[4 * e + 1], a[4 * e + 3]);
      b[4 * e + 3] = _mm512_unpackhi_epi32(a[4 * e + 1], a[4 * e + 3]);
    }
    for (int e = 0; e < 4; e++) {
      _mm512_store_si512(o + 256 * h + 64 * e, _mm512_unpacklo_epi64(b[e], b[e + 4]));
      _mm512_store_si512(o + 256 * h + 64 * e + 32, _mm512_unpackhi_epi64(b[e], b[e + 4]));
    }
  }
}
static inline D ldu(const int16_t* o, int u) {
  return _mm512_cvtepi32_pd(
      _mm256_cvtepi16_epi32(_mm_load_si128((const __m128i*)(o + (u >> 5) * 256 + (u & 7) * 32 + ((u >> 3) & 3) * 8))));
}
static inline void tr8(const int16_t* s, int16_t* o) { tr16(s, o); }
static inline void tr8(const int32_t* s, int32_t* o) {
  for (int h = 0; h < 4; h++) {
    I r[8], a[8];
    for (int e = 0; e < 8; e++) r[e] = _mm512_loadu_si512(s + e * 64 + 16 * h);
    for (int e = 0; e < 4; e++) {
      a[2 * e] = _mm512_unpacklo_epi32(r[2 * e], r[2 * e + 1]);
      a[2 * e + 1] = _mm512_unpackhi_epi32(r[2 * e], r[2 * e + 1]);
    }
    for (int e = 0; e < 2; e++)
      for (int j = 0; j < 2; j++) {
        _mm512_store_si512(o + 128 * h + 64 * e + 32 * j, _mm512_unpacklo_epi64(a[4 * e + j], a[4 * e + 2 + j]));
        _mm512_store_si512(o + 128 * h + 64 * e + 32 * j + 16, _mm512_unpackhi_epi64(a[4 * e + j], a[4 * e + 2 + j]));
      }
  }
}
static inline D ldu(const int32_t* o, int u) {
  const int32_t* p = o + (u >> 4) * 128 + (u & 3) * 16 + ((u >> 2) & 3) * 4;
  return _mm512_cvtepi32_pd(_mm256_loadu2_m128i((const __m128i*)(p + 64), (const __m128i*)p));
}
template <class T>
static __attribute__((noinline)) void fw8(const T* c, D* s, int ss) {
  alignas(64) T o[512];
  tr8(c, o);
  D R[H], M[H];
#pragma GCC unroll 8
  for (int j = 0; j < 8; j++) {
    D r[4], m[4];
#pragma GCC unroll 4
    for (int q = 0; q < 4; q++) {
      int u = j + 8 * q;
      D a = ldu(o, u), b = ldu(o, u + H);
      if (u) {
        D c = _mm512_set1_pd(tr[u]), t = _mm512_set1_pd(ti[u]);
        r[q] = _mm512_fmsub_pd(a, c, b * t);
        m[q] = _mm512_fmadd_pd(a, t, b * c);
      } else {
        r[q] = a;
        m[q] = b;
      }
    }
    bt(r[0], m[0], r[2], m[2], j);
    bt(r[1], m[1], r[3], m[3], j + 8);
    bt(r[0], m[0], r[1], m[1], 2 * j);
    bt(r[2], m[2], r[3], m[3], 2 * j);
#pragma GCC unroll 4
    for (int q = 0; q < 4; q++) {
      R[j + 8 * q] = r[q];
      M[j + 8 * q] = m[q];
    }
  }
#pragma GCC unroll 1
  for (int b = 0; b < H; b += 8) {
    D r[8], m[8];
#pragma GCC unroll 8
    for (int j = 0; j < 8; j++) {
      r[j] = R[b + j];
      m[j] = M[b + j];
    }
#pragma GCC unroll 4
    for (int j = 0; j < 4; j++) bt(r[j], m[j], r[j + 4], m[j + 4], 4 * j);
#pragma GCC unroll 4
    for (int j = 0; j < 4; j++) {
      int x = (j & 1) + (j & 2) * 2;
      bt(r[x], m[x], r[x + 2], m[x + 2], 8 * (j & 1));
    }
#pragma GCC unroll 4
    for (int j = 0; j < 8; j += 2) bt(r[j], m[j], r[j + 1], m[j + 1], 0);
#pragma GCC unroll 8
    for (int j = 0; j < 8; j++) {
      s[(b + j) * ss] = r[j];
      s[(b + j) * ss + 1] = m[j];
    }
  }
}
static void commit0(const Col* cols, int k, F* U, double* err,
                    u64 w16 = 0) {  // bit c of w16: column c holds int16 cells
  if (k > KMAX) abort();
  if (!k) return;
  for (int i = 0; i < H * (KL / 2); i++) memset(accs + i * KMAX * 4, 0, k * 32);
  static int dir = 0;
  dir ^= 1;  // alternate the sweep direction: the tail of the last sweep is still in cache
  for (int b0 = 0; b0 < NR / BR; b0++) {
    int b = dir ? b0 : NR / BR - 1 - b0;
    int act[KMAX], na = 0;
    for (int c = 0; c < k; c++) {
      I o = _mm512_setzero_si512();
      for (int i = 0, w = BR << (w16 >> c & 1); i < w; i++)
        o = _mm512_or_si512(o, _mm512_loadu_si512((const I*)cols[c] + b * w + i));
      if (_mm512_test_epi64_mask(o, o)) act[na++] = c;
    }
    if (!na) continue;
    int ss = GG * na * 2 + 1;
    for (int g = 0; g < GG; g++)
      for (int a = 0; a < na; a++)
        if (w16 >> act[a] & 1) fw8((const int16_t*)cols[act[a]] + (b * BR + g * 8) * 64, Sb + (g * na + a) * 2, ss);
        else fw8(cols[act[a]] + (b * BR + g * 8) * 64, Sb + (g * na + a) * 2, ss);
    int nt = (na + 5) / 6;
    for (int j = 0; j < H; j++) {
      const double* kp = key + ((size_t)b * H + j) * (KL / 2) * GG * 32;
      double* ac = accs + (size_t)j * (KL / 2) * KMAX * 4;
      for (int t = 0, a = 0; t < nt; t++) {
        int nc = (na - a + nt - t - 1) / (nt - t);
        const D* S = Sb + j * ss + a * 2;
        int q0 = std::min(4, (4 * t + nt - 1) / nt), np = std::min(4, (4 * t + 3 + nt) / nt) - q0;
        const double* pf = kp + (KL / 2) * GG * 8 * (4 + q0);
        if (j == H - 1 && !dir && b) pf -= (size_t)H * KL * GG * 32;
        switch (nc) {
          case 1: tiles<1>(kp, S, na * 2, ac, act + a, pf, np); break;
          case 2: tiles<2>(kp, S, na * 2, ac, act + a, pf, np); break;
          case 3: tiles<3>(kp, S, na * 2, ac, act + a, pf, np); break;
          case 4: tiles<4>(kp, S, na * 2, ac, act + a, pf, np); break;
          case 5: tiles<5>(kp, S, na * 2, ac, act + a, pf, np); break;
          default: tiles<6>(kp, S, na * 2, ac, act + a, pf, np);
        }
        a += nc;
      }
    }
  }
  const int q = KMAX * 4;
  I ix = _mm512_set_epi64(3 * q + 2, 3 * q, 2 * q + 2, 2 * q, q + 2, q, 2, 0);
  for (int c = 0; c < k; c++) {
    D er = _mm512_setzero_pd(), mg = er;
    alignas(64) i64 o[64][(KL + 7) / 8 * 8];
    for (int w = 0; w < KL; w += 8) {
      D r[H], m[H];
      for (int j = 0; j < H; j++) {
        const double* p = accs + ((size_t)j * (KL / 2) + w / 2) * q + c * 4;
        r[j] = _mm512_i64gather_pd(ix, p, 8);
        m[j] = _mm512_i64gather_pd(ix, p + 1, 8);
      }
      bw(r, m);
      for (int j = 0; j < H; j++) {
        I x = _mm512_cvtpd_epi64(r[j]), y = _mm512_cvtpd_epi64(m[j]);
        er = _mm512_max_pd(er, _mm512_max_pd(_mm512_abs_pd(r[j] - _mm512_cvtepi64_pd(x)),
                                             _mm512_abs_pd(m[j] - _mm512_cvtepi64_pd(y))));
        mg = _mm512_max_pd(mg, _mm512_max_pd(_mm512_abs_pd(r[j]), _mm512_abs_pd(m[j])));
        _mm512_store_si512(&o[j][w], x);
        _mm512_store_si512(&o[j + H][w], y);
      }
    }
    for (int rho = 0; rho < KAP; rho++) {
      F* u = U + c * 256 + rho * 64;
      for (int j = 0; j < 64; j++) u[j] = comb<LB, NL>(&o[j][rho * NL], 1);
      ntt64(u);
    }
    err[c] = _mm512_reduce_max_pd(mg) > 0x1.1p49 ? 1 : _mm512_reduce_max_pd(er);
  }
}
bool commit_defer = 0;  // set: the caller checks these handles under phi itself
void commit(const Col* cols, int k, F* U) {
  double e[KMAX];
  commit0(cols, k, U, e);
  F y[KMAX];
  if (!commit_defer) {
    chkcols(cols, k, y);
    for (int c = 0; c < k; c++)
      if (y[c] != chkU(U + c * 256)) e[c] = 1;
  }  // every handle is verified exactly (error 1/p)
  // a column that loses the rounding margin is redone in four base-4 digit columns
  for (int c = 0; c < k; c++) {
    if (e[c] > 0.2) {
      commit_redone++;
      static int8_t* d = al<int8_t>(4 * NC);
      Col p[4] = {d, d + NC, d + 2 * NC, d + 3 * NC};
      for (int i = 0; i < NC; i++) {
        int x = cols[c][i];
        for (int t = 0; t < 3; t++) {
          int l = ((x + 2) & 3) - 2;
          d[t * NC + i] = l;
          x = (x - l) >> 2;
        }
        d[3 * NC + i] = x;
      }
      F u[1024], f = fu(4);
      double g[4];
      commit0(p, 4, u, g);
      e[c] = *std::max_element(g, g + 4);
      if (e[c] > 0.25) {
        fprintf(stderr, "commit: rounding margin lost\n");
        abort();
      }
      for (int i = 0; i < 256; i++) U[c * 256 + i] = u[i] + f * (u[256 + i] + f * (u[512 + i] + f * u[768 + i]));
      if (!commit_defer && y[c] != chkU(U + c * 256)) {
        fprintf(stderr, "commit: exact check failed\n");
        abort();
      }
    }
    if (e[c] > commit_maxerr) commit_maxerr = e[c];
  }
}
// exact check of given handles under a private uniform functional phi on F^256 (error 1/p per false handle)
static F PHI[256];
static uint8_t* CW;
void chkinit() {
  FILE* f = fopen("/dev/urandom", "r");
  if (!f || fread(PHI, 32, 256, f) != 256) abort();
  fclose(f);
  for (auto& x : PHI) x.l[3] &= P3 - 1;
  if (!CW) CW = hal<uint8_t>((size_t)NC * 32);
  for (int i = 0; i < NR; i++) {
    F a[256], w[64];
    for (int r = 0; r < KAP; r++) {
      memcpy(a + r * 64, KA + ((size_t)r * NR + i) * 64, 2048);
      ntt64(a + r * 64);
    }
    vmul(a, a, PHI, 256);
    for (int u = 0; u < 64; u++) w[u] = a[u] + a[64 + u] + a[128 + u] + a[192 + u];
    ntt64T(w);
    for (int u = 0; u < 64; u++)
      for (int b = 0; b < 32; b++) CW[((size_t)i * 16 + u / 4) * 128 + b * 4 + (u & 3)] = ((uint8_t*)&w[u])[b];
  }
}
template <int nc>
static void ck(const Col* c, int g0, F* o) {
  I x[2 * nc], z = _mm512_setzero_si512();
  for (auto& e : x) e = z;
  for (int e = 0; e < nc; e++)
    for (int g = 0; g < 128; g++) z = _mm512_or_si512(z, _mm512_loadu_si512(c[e] + 4 * g0 + 64 * g));
  if (!_mm512_test_epi64_mask(z, z)) return;
  for (int g = g0; g < g0 + 2048; g++) {
    _mm_prefetch((const char*)CW + (size_t)g * 128 + 2048, _MM_HINT_T0);
    _mm_prefetch((const char*)CW + (size_t)g * 128 + 2112, _MM_HINT_T0);
    I w0 = _mm512_load_si512(CW + (size_t)g * 128), w1 = _mm512_load_si512(CW + (size_t)g * 128 + 64);
#pragma GCC unroll 6
    for (int e = 0; e < nc; e++) {
      I v = _mm512_set1_epi32(((const int32_t*)c[e])[g]);
      x[2 * e] = _mm512_dpbusd_epi32(x[2 * e], w0, v);
      x[2 * e + 1] = _mm512_dpbusd_epi32(x[2 * e + 1], w1, v);
    }
  }
  for (int e = 0; e < nc; e++) o[e] += comb32(x[2 * e], x[2 * e + 1]);
}
void chkcols(const Col* c, int k, F* o) {
  if (!CW) chkinit();
  for (int j = 0; j < k; j++) o[j] = F0;
  for (int g = 0; g < NC / 4; g += 2048)
    for (int j = 0; j < k;) {
      int n = k - j;
      if (n >= 6) {
        ck<6>(c + j, g, o + j);
        j += 6;
      } else if (n >= 4) {
        ck<4>(c + j, g, o + j);
        j += 4;
      } else if (n >= 2) {
        ck<2>(c + j, g, o + j);
        j += 2;
      } else {
        ck<1>(c + j, g, o + j);
        j++;
      }
    }
}
F chkU(const F* U) {
  if (!CW) chkinit();
  return vdot(U, PHI, 256);
}
bool commit_check(const Col* c, int k, const F* U) {
  F o[KMAX];
  chkcols(c, k, o);
  bool ok = 1;
  for (int j = 0; j < k; j++) ok &= o[j] == chkU(U + j * 256);
  return ok;
}
// exact: 43-bit limbs, at most 2^17 summands a coefficient, so every lane stays below 2^60
void prehashN(int n, const F* const* el, const int* cnt, const int* row0, F* const* T) {
  if (n > 8) abort();
  alignas(64) static u64 t[8][6][72];
  static I tab[64][4];
  memset(t, 0, n * sizeof t[0]);
  I* S = (I*)bk;
  int h0 = 2 * NR, h1 = 0;
  for (int c = 0; c < n; c++) {
    if (cnt[c] & 1 || row0[c] & 7) abort();
    h0 = std::min(h0, 2 * row0[c]);
    h1 = std::max(h1, 2 * row0[c] + 8 * cnt[c]);
  }
  for (int pt = 0; pt < NPT; pt++) {
    memset(S, 0, n * 16384);
    for (int h = h0; h < h1; h += 16)
      for (int l = 0; l < 2; l++) {
        const I* k = (const I*)B43 + ((size_t)pt * 2 * NR + h) * 8 +
                     4 * l;  // subset sums of four key elements, one bit position of 16 words a step
        for (int g = 0; g < 4; g++)
          for (int e = 0; e < 4; e++) {
            const I* p = k + g * 32 + e;
            for (int x = 0; x < 4; x++) _mm_prefetch((const char*)(p + 256 + 8 * x), _MM_HINT_T1);
            I a = p[0], b = p[8], c = p[16], d = p[24], x[4] = {_mm512_setzero_si512(), a, b, _mm512_add_epi64(a, b)},
              f = _mm512_add_epi64(c, d);
#pragma GCC unroll 4
            for (int m = 0; m < 4; m++) {
              tab[g * 16 + m][e] = x[m];
              tab[g * 16 + 4 + m][e] = _mm512_add_epi64(x[m], c);
              tab[g * 16 + 8 + m][e] = _mm512_add_epi64(x[m], d);
              tab[g * 16 + 12 + m][e] = _mm512_add_epi64(x[m], f);
            }
          }
        for (int c = 0; c < n; c++) {
          int o = h - 2 * row0[c];
          if (o < 0 || o >= 8 * cnt[c]) continue;
          I v = _mm512_loadu_si512((const uint32_t*)el[c] + o);
          if (!_mm512_test_epi32_mask(v, v)) continue;
          I* a = S + c * 256 + l * 128 + 124;
          for (int u = 0; u < 32; u++, a -= 4) {
            unsigned m = _mm512_movepi32_mask(v);
            v = _mm512_add_epi32(v, v);
            const I *p0 = tab[m & 15], *p1 = tab[16 + (m >> 4 & 15)], *p2 = tab[32 + (m >> 8 & 15)],
                    *p3 = tab[48 + (m >> 12)];
            I r[4];
#pragma GCC unroll 4
            for (int e = 0; e < 4; e++)
              r[e] = _mm512_add_epi64(_mm512_add_epi64(_mm512_add_epi64(a[e], p0[e]), p1[e]),
                                      _mm512_add_epi64(p2[e], p3[e]));
#pragma GCC unroll 4
            for (int e = 0; e < 4; e++) a[e] = r[e];
          }
        }
      }
    for (int c = 0; c < n; c++)
      for (int u = 0; u < 32; u++)
        for (int e = 0; e < 8; e++) {
          u64* d = t[c][2 * pt + (e >> 2)] + u + 8 * (e & 3);
          _mm512_storeu_si512(d,
                              _mm512_add_epi64(_mm512_loadu_si512(d), S[c * 256 + (e >> 2) * 128 + u * 4 + (e & 3)]));
        }
  }
  for (int c = 0; c < n; c++)
    for (int j = 0; j < 64; j++) T[c][j] = comb<43, 6>((i64*)&t[c][0][j], 72);
}
void prehash(const F* el, int cnt, int row0, F* T) { prehashN(1, &el, &cnt, &row0, &T); }
void fold(const Col* cols, int k, const int8_t* c, int32_t* z) {
  static int8_t* M = al<int8_t>(KMAX * 4096);
  alignas(64) int32_t cor[64] = {0}, cj[KMAX][64] = {};
  for (int j = 0; j < k; j++)
    for (int u = 0; u < 64; u++)
      for (int o = 0; o < 64; o++) {
        int a = o - u, v = a >= 0 ? c[j * 64 + a] : -c[j * 64 + a + 64];
        M[((j * 16 + u / 4) * 64 + o) * 4 + u % 4] = v;
        cor[o] -= 128 * v;
        cj[j][o] += 128 * v;
      }
  for (int i = 0; i < NR; i += 6) {
    int nr = NR - i < 6 ? NR - i : 6;
    static I sk[4];
    memset(sk, 0, 256);
    I x[24];
    for (int e = 0; e < 24; e++) x[e] = _mm512_load_si512(cor + (e & 3) * 16);
    for (int j = 0; j < k; j++) {
      alignas(64) int32_t s[6][16];
      I o = _mm512_setzero_si512();
      for (int r = 0; r < 6; r++) {
        I t = _mm512_loadu_si512(cols[j] + (i + (r < nr ? r : 0)) * 64);
        o = _mm512_or_si512(o, t);
        _mm512_store_si512(s[r], _mm512_xor_si512(t, _mm512_set1_epi8(-128)));
      }
      if (!_mm512_test_epi64_mask(o, o)) {
        for (int v = 0; v < 4; v++) sk[v] = _mm512_add_epi32(sk[v], _mm512_load_si512(cj[j] + 16 * v));
        continue;
      }
      for (int g = 0; g < 16; g++) {
        I m[4];
        for (int v = 0; v < 4; v++) m[v] = _mm512_load_si512(M + ((j * 16 + g) * 4 + v) * 64);
#pragma GCC unroll 6
        for (int r = 0; r < 6; r++) {
          I b = _mm512_set1_epi32(s[r][g]);
#pragma GCC unroll 4
          for (int v = 0; v < 4; v++) x[r * 4 + v] = _mm512_dpbusd_epi32(x[r * 4 + v], b, m[v]);
        }
      }
    }
    alignas(64) int32_t o[384];
    for (int e = 0; e < 24; e++) _mm512_store_si512(o + e * 16, _mm512_add_epi32(x[e], sk[e & 3]));
    memcpy(z + i * 64, o, nr * 256);
  }
}
static uint8_t* WB;
static void mkWB(const F* w) {
  static F* lw = al<F>(NR);
  if (!WB) WB = al<uint8_t>(NR * 32);
  if (!memcmp(lw, w, NR * 32)) return;
  memcpy(lw, w, NR * 32);
  for (int i = 0; i < NR; i++) {
    const uint8_t* s = (const uint8_t*)&w[i];
    uint8_t* d = WB + (i / 4) * 128 + (i & 3);
    for (int b = 0; b < 32; b++) d[b * 4] = s[b];
  }
}
static void ev1(const int8_t* col, int st, I* acc) {
  for (int e = 0; e < 128; e++) acc[e] = _mm512_setzero_si512();
  for (int b = 0; b < NR; b += 128) {
    alignas(64) int32_t t[32][64];
    I o = _mm512_setzero_si512();
    for (int g = 0; g < 32; g++) {
      const int8_t* s = col + (size_t)(b + 4 * g) * st;
      I r0 = _mm512_loadu_si512(s), r1 = _mm512_loadu_si512(s + st), r2 = _mm512_loadu_si512(s + 2 * st),
        r3 = _mm512_loadu_si512(s + 3 * st);
      o = _mm512_or_si512(_mm512_or_si512(o, r0), _mm512_ternarylogic_epi64(r1, r2, r3, 0xfe));
      I a0 = _mm512_unpacklo_epi8(r0, r1), a1 = _mm512_unpackhi_epi8(r0, r1), a2 = _mm512_unpacklo_epi8(r2, r3),
        a3 = _mm512_unpackhi_epi8(r2, r3);
      _mm512_store_si512(t[g], _mm512_unpacklo_epi16(a0, a2));
      _mm512_store_si512(t[g] + 16, _mm512_unpackhi_epi16(a0, a2));
      _mm512_store_si512(t[g] + 32, _mm512_unpacklo_epi16(a1, a3));
      _mm512_store_si512(t[g] + 48, _mm512_unpackhi_epi16(a1, a3));
    }
    if (!_mm512_test_epi64_mask(o, o)) continue;
    for (int p = 0; p < 64; p += 8) {
      I x[16];
      for (int e = 0; e < 16; e++) x[e] = acc[p * 2 + e];
      for (int g = 0; g < 32; g++) {
        I w0 = _mm512_load_si512(WB + (b / 4 + g) * 128), w1 = _mm512_load_si512(WB + (b / 4 + g) * 128 + 64);
#pragma GCC unroll 8
        for (int e = 0; e < 8; e++) {
          I c = _mm512_set1_epi32(t[g][p + e]);
          x[2 * e] = _mm512_dpbusd_epi32(x[2 * e], w0, c);
          x[2 * e + 1] = _mm512_dpbusd_epi32(x[2 * e + 1], w1, c);
        }
      }
      for (int e = 0; e < 16; e++) acc[p * 2 + e] = x[e];
    }
  }
}
static inline int pos2u(int p) { return 16 * ((p >> 2) & 3) + 4 * (p >> 4) + (p & 3); }
void evalV(const Col* cols, int k, const F* w, F* V) {
  mkWB(w);
  I acc[128];
  for (int j = 0; j < k; j++) {
    ev1(cols[j], 64, acc);
    for (int p = 0; p < 64; p++) V[j * 64 + pos2u(p)] = comb32(acc[2 * p], acc[2 * p + 1]);
  }
}
static inline void mkW16(int16_t* W, const F* w, int n) {
  for (int u = 0; u < n; u++) {
    const uint8_t* s = (const uint8_t*)&w[u];
    for (int b = 0; b < 32; b++) W[(u / 2) * 64 + b * 2 + (u & 1)] = s[b];
  }
}
void lanes16(const int16_t* z, const F* w, F* f) {
  alignas(64) int16_t W[2048];
  mkW16(W, w, 64);
  for (int i = 0; i < NR; i += 8) {
    I x[16];
    for (int e = 0; e < 16; e++) x[e] = _mm512_setzero_si512();
    const int32_t* s = (const int32_t*)(z + i * 64);
    for (int p = 0; p < 32; p++) {
      I w0 = _mm512_load_si512(W + p * 64), w1 = _mm512_load_si512(W + p * 64 + 32);
#pragma GCC unroll 8
      for (int e = 0; e < 8; e++) {
        I c = _mm512_set1_epi32(s[e * 32 + p]);
        x[2 * e] = _mm512_dpwssd_epi32(x[2 * e], w0, c);
        x[2 * e + 1] = _mm512_dpwssd_epi32(x[2 * e + 1], w1, c);
      }
    }
    for (int e = 0; e < 8; e++) f[i + e] = comb32(x[2 * e], x[2 * e + 1]);
  }
}
static inline I to43(const F& a) {
  return _mm512_set_epi64(0, 0, bitsat(a, 215, 43), bitsat(a, 172, 43), bitsat(a, 129, 43), bitsat(a, 86, 43),
                          bitsat(a, 43, 43), bitsat(a, 0, 43));
}
static inline F fr43(I x) {
  alignas(64) i64 q[8];
  _mm512_store_si512(q, x);
  return comb<43, 6>(q, 1);
}
void lanesb(const u64* b, const F* w, F* f) {
  static I* t = al<I>(2048);
  for (int q = 0; q < 8; q++) {
    I* s = t + q * 256;
    s[0] = _mm512_setzero_si512();
    for (int e = 0; e < 8; e++) {
      I v = to43(w[q * 8 + e]);
      for (int p = 0; p < (1 << e); p++) s[p + (1 << e)] = _mm512_add_epi64(s[p], v);
    }
  }
  for (int i = 0; i < NR; i++) {
    u64 x = b[i];
    if (!x) {
      f[i] = F0;
      continue;
    }
    I a = t[x & 255];
    for (int q = 1; q < 8; q++) a = _mm512_add_epi64(a, t[q * 256 + (x >> (8 * q) & 255)]);
    f[i] = fr43(a);
  }
}
bool digits(const int16_t* z, int8_t* a, int8_t* b, u64& nu) {
  I s = _mm512_setzero_si512(), mx = s;
  for (int i = 0; i < NC; i += 32) {
    I x = _mm512_loadu_si512(z + i), l = _mm512_srai_epi16(_mm512_slli_epi16(x, 8), 8), q = _mm512_madd_epi16(x, x);
    _mm256_storeu_si256((__m256i*)(a + i), _mm512_cvtepi16_epi8(x));
    _mm256_storeu_si256((__m256i*)(b + i), _mm512_cvtepi16_epi8(_mm512_srai_epi16(_mm512_sub_epi16(x, l), 8)));
    mx = _mm512_max_epi16(mx, x);
    s = _mm512_add_epi64(s, _mm512_add_epi64(_mm512_srli_epi64(q, 32), _mm512_maskz_mov_epi32(0x5555, q)));
  }
  nu = _mm512_reduce_add_epi64(s);
  return !_mm512_cmpge_epi16_mask(mx, _mm512_set1_epi16(32640));
}
void cells(int8_t* c, const F* e, int n) {
  const I O = _mm512_set1_epi8(-128), A = _mm512_set1_epi64(-1);
  int i = 0;
  for (; i + 2 <= n; i += 2) {
    I x = _mm512_add_epi64(_mm512_loadu_si512(e + i), O);
    unsigned g = _mm512_cmplt_epu64_mask(x, O) & 0x77, p = _mm512_cmpeq_epi64_mask(x, A) & 0x77;
    _mm512_storeu_si512(c + 32 * i, _mm512_xor_si512(_mm512_mask_sub_epi64(x, (2 * g + p) ^ p, x, A), O));
  }
  if (i < n) el2cells(c + 32 * i, e[i]);
}

void shortness(const int16_t* z, const u64* ze, i64* y) {
  alignas(64) static int32_t a[32][816];
  static const int32_t pr[4] = {0, 1, 65536, 65537};
  memset(a, 0, sizeof a);
  memset(y, 0, 8 * (NR + 8));
  u64 am = 0;
  for (int t = 0; t < 32; t++) {
    {
      I o = _mm512_setzero_si512();
      for (int i = 0; i < 8192; i += 32) o = _mm512_or_si512(o, _mm512_loadu_si512(z + 8192 * t + i));
      if (!_mm512_test_epi64_mask(o, o)) continue;
      am |= 1ULL << t;
    }
    I u[16][16];
    for (int p = 0; p < 16; p++)
      for (int x = 0; x < 16; x++) {
        const int16_t* s = z + 256 * (32 * t + 2 * p) + 16 * x;
        u[p][x] =
            _mm512_or_si512(_mm512_cvtepu16_epi32(_mm256_loadu_si256((__m256i*)s)),
                            _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((__m256i*)(s + 256))), 16));
      }
    I o = _mm512_setzero_si512();
    for (int p = 0; p < 16; p++)
      for (int x = 8; x < 16; x++) o = _mm512_or_si512(o, u[p][x]);
    for (int h = 0, e = _mm512_test_epi64_mask(o, o) ? 16 : 8; h < e; h += 8)
      for (int j = 0; j < DD / 2; j++) {
        I v[16];
        for (auto& e : v) e = _mm512_setzero_si512();
        u64 m = ze[j], n = ze[j + DD / 2];
        for (int p = 0; p < 16; p++, m >>= 2, n >>= 2) {
          I b = _mm512_set1_epi32(pr[m & 3]), c = _mm512_set1_epi32(pr[n & 3]);
#pragma GCC unroll 8
          for (int x = 0; x < 8; x++) {
            I w = u[p][h + x];
            v[x] = _mm512_dpwssd_epi32(v[x], b, w);
            v[8 + x] = _mm512_dpwssd_epi32(v[8 + x], c, w);
          }
        }
#pragma GCC unroll 16
        for (int x = 0; x < 16; x++) {
          int32_t* o = a[t] + 4 * j + (x >> 3) * 2 * DD + 16 * (h + (x & 7));
          _mm512_storeu_si512(o, _mm512_add_epi32(v[x], _mm512_loadu_si512(o)));
        }
      }
  }
  for (int c = 0; c < 800; c += 160)
    for (int j = 0; j < DD; j++) {
      I v[10];
      for (auto& e : v) e = _mm512_setzero_si512();
      for (u64 m = ze[j] >> 32 & am; m; m &= m - 1) {
        const int32_t* q = a[__builtin_ctzll(m)] + c;  // |sum| <= 2^31
#pragma GCC unroll 10
        for (int x = 0; x < 10; x++) v[x] = _mm512_add_epi32(v[x], _mm512_load_si512(q + 16 * x));
      }
#pragma GCC unroll 10
      for (int x = 0; x < 10; x++) {
        i64* o = y + 9 * j + c + 16 * x;
        _mm512_storeu_si512(
            o, _mm512_add_epi64(_mm512_loadu_si512(o), _mm512_cvtepi32_epi64(_mm512_castsi512_si256(v[x]))));
        _mm512_storeu_si512(o + 8, _mm512_add_epi64(_mm512_loadu_si512(o + 8),
                                                    _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(v[x], 1))));
      }
    }
}
// 8-lane field kernels: 5x52-bit limbs; IFMA, or its emulation by double FMA
#define S1 _mm512_set1_epi64
#define AD _mm512_add_epi64
#define SB _mm512_sub_epi64
#define IL static inline __attribute__((always_inline))
const u64 M52 = (1ULL << 52) - 1, Q0 = P0 & M52, Q1 = (P0 >> 52 | P1 << 12) & M52, Q2 = P1 >> 40, QI = PI & M52;
struct E {
  I l[5];
};
#ifdef __AVX512IFMA__
typedef I L;
const u64 BL = 0, BH = 0;
IL L cv(I x) { return x; }
IL void mad(I& lo, I& hi, L a, L b) {
  lo = _mm512_madd52lo_epu64(lo, a, b);
  hi = _mm512_madd52hi_epu64(hi, a, b);
}
IL I mq(I t) { return _mm512_madd52lo_epu64(_mm512_setzero_si512(), t, S1(QI)); }
#else
typedef D L;
const u64 BL = 0x4330000000000000ULL, BH = 0x4670000000000000ULL;
IL L cv(I x) { return _mm512_cvtepu64_pd(x); }
IL void mad(I& lo, I& hi, L a, L b) {
  D h = _mm512_fmadd_round_pd(a, b, _mm512_set1_pd(0x1p104), _MM_FROUND_TO_ZERO | _MM_FROUND_NO_EXC),
    l = _mm512_fmadd_pd(a, b, _mm512_set1_pd(0x1p104 + 0x1p52) - h);
  lo = AD(lo, _mm512_castpd_si512(l));
  hi = AD(hi, _mm512_castpd_si512(h));
}
IL I mq(I t) {
  return _mm512_and_si512(SB(_mm512_slli_epi64(_mm512_mul_epu32(t, S1((PI >> 32) + 1)), 32), t), S1(M52));
}  // QI = k*2^32-1
#endif
struct EL {
  L l[5];
};
IL EL cv(const E& a) {
  EL o;
  for (int i = 0; i < 5; i++) o.l[i] = cv(a.l[i]);
  return o;
}
constexpr u64 bias(int k, int kind) {
  u64 s = 0;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) {
      int n = kind == 0 ? 1 : kind == 1 ? i == j : kind == 2 ? i < j : kind == 3 ? j < 3 : i < 2;
      if (n && i + j == k) s += BL;
      if (n && i + j + 1 == k) s += BH;
    }
  return s;
}
template <int s>
IL E to52(I a, I b, I c, I d) {
  E o;
  I m = S1(M52);
  o.l[0] = _mm512_and_si512(s ? _mm512_slli_epi64(a, s) : a, m);
#ifdef __AVX512VBMI2__
  o.l[1] = _mm512_and_si512(_mm512_shrdi_epi64(a, b, 52 - s), m);
  o.l[2] = _mm512_and_si512(_mm512_shrdi_epi64(b, c, 40 - s), m);
  o.l[3] = _mm512_and_si512(_mm512_shrdi_epi64(c, d, 28 - s), m);
#else
  o.l[1] = _mm512_ternarylogic_epi64(_mm512_srli_epi64(a, 52 - s), _mm512_slli_epi64(b, 12 + s), m, 0xa8);
  o.l[2] = _mm512_ternarylogic_epi64(_mm512_srli_epi64(b, 40 - s), _mm512_slli_epi64(c, 24 + s), m, 0xa8);
  o.l[3] = _mm512_ternarylogic_epi64(_mm512_srli_epi64(c, 28 - s), _mm512_slli_epi64(d, 36 + s), m, 0xa8);
#endif
  o.l[4] = _mm512_srli_epi64(d, 16 - s);
  return o;
}
template <int s, int st>
IL E ld(const F* p) {
  I z[4];
  for (int i = 0; i < 4; i++)
    z[i] = st == 1 ? _mm512_loadu_si512(p + 2 * i)
                   : _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu_si256((const __m256i*)(p + 2 * i * st))),
                                        _mm256_loadu_si256((const __m256i*)(p + (2 * i + 1) * st)), 1);
  I a = _mm512_unpacklo_epi64(z[0], z[1]), b = _mm512_unpackhi_epi64(z[0], z[1]), c = _mm512_unpacklo_epi64(z[2], z[3]),
    d = _mm512_unpackhi_epi64(z[2], z[3]);  // lane order 0,2,1,3,4,6,5,7
  return to52<s>(_mm512_shuffle_i64x2(a, c, 0x88), _mm512_shuffle_i64x2(b, d, 0x88), _mm512_shuffle_i64x2(a, c, 0xdd),
                 _mm512_shuffle_i64x2(b, d, 0xdd));
}
template <int s>
IL E bc(const F& a) {
  return to52<s>(S1(a.l[0]), S1(a.l[1]), S1(a.l[2]), S1(a.l[3]));
}
IL E nrm(E a) {
  for (int i = 0; i < 4; i++) {
    a.l[i + 1] = AD(a.l[i + 1], _mm512_srai_epi64(a.l[i], 52));
    a.l[i] = _mm512_and_si512(a.l[i], S1(M52));
  }
  return a;
}
IL E dif(const E& b, const E& a) {
  E o;
  const u64 q[5] = {Q0, Q1, Q2, 0, 1ULL << 46};
  for (int i = 0; i < 5; i++) {
    o.l[i] = SB(b.l[i], a.l[i]);
    if (q[i]) o.l[i] = AD(o.l[i], S1(q[i]));
  }
  return nrm(o);
}  // b-a+p
template <int big>
IL E cn(E a) {
  I h = _mm512_srli_epi64(AD(a.l[4], _mm512_srli_epi64(a.l[3], 52)), 46);
  const u64 q[3] = {Q0, Q1, Q2};  // canonical store of a nonnegative value < 8p (big: < 1024p)
  for (int i = 0; i < 3; i++)
    a.l[i] = SB(a.l[i], big ? _mm512_mullo_epi64(h, S1(q[i]))
                            : _mm512_permutexvar_epi64(h, _mm512_set_epi64(7 * q[i], 6 * q[i], 5 * q[i], 4 * q[i],
                                                                           3 * q[i], 2 * q[i], q[i], 0)));
  a.l[4] = SB(a.l[4], _mm512_slli_epi64(h, 46));
  a = nrm(a);
  if (__builtin_expect(_mm512_test_epi64_mask(a.l[4], S1(~0ULL << 46)), 0)) {
    I g = _mm512_srai_epi64(a.l[4], 46);
    E b = a;
    for (int i = 0; i < 3; i++) b.l[i] = SB(a.l[i], _mm512_mullo_epi64(g, S1(q[i])));
    b.l[4] = SB(a.l[4], _mm512_slli_epi64(g, 46));
    b = nrm(b);
    __mmask8 k = _mm512_movepi64_mask(b.l[4]);
    for (int i = 0; i < 5; i++) a.l[i] = _mm512_mask_blend_epi64(k, b.l[i], a.l[i]);
  }  // g in {-1,0,1}
  return a;
}
IL void pk(F* p, const E& a) {
  I w0 = _mm512_or_si512(a.l[0], _mm512_slli_epi64(a.l[1], 52)),
    w1 = _mm512_or_si512(_mm512_srli_epi64(a.l[1], 12), _mm512_slli_epi64(a.l[2], 40)),
    w2 = _mm512_or_si512(_mm512_srli_epi64(a.l[2], 24), _mm512_slli_epi64(a.l[3], 28)),
    w3 = _mm512_or_si512(_mm512_srli_epi64(a.l[3], 36), _mm512_slli_epi64(a.l[4], 16));
  I x = _mm512_unpacklo_epi64(w0, w1), y = _mm512_unpackhi_epi64(w0, w1), u = _mm512_unpacklo_epi64(w2, w3),
    v = _mm512_unpackhi_epi64(w2, w3), i0 = _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0),
    i1 = _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4);
  _mm512_storeu_si512(p, _mm512_permutex2var_epi64(x, i0, u));
  _mm512_storeu_si512(p + 2, _mm512_permutex2var_epi64(y, i0, v));
  _mm512_storeu_si512(p + 4, _mm512_permutex2var_epi64(x, i1, u));
  _mm512_storeu_si512(p + 6, _mm512_permutex2var_epi64(y, i1, v));
}
template <int big>
IL void st(F* p, const E& a) {
  pk(p, cn<big>(a));
}
IL void wd(I* t, const EL& a, const EL& b) {
#pragma GCC unroll 5
  for (int i = 0; i < 5; i++)
#pragma GCC unroll 5
    for (int j = 0; j < 5; j++) mad(t[i + j], t[i + j + 1], a.l[i], b.l[j]);
}
IL void wsq(I* t, I* c, const EL& a) {
#pragma GCC unroll 5
  for (int i = 0; i < 5; i++) {
    mad(t[2 * i], t[2 * i + 1], a.l[i], a.l[i]);
#pragma GCC unroll 5
    for (int j = i + 1; j < 5; j++) mad(c[i + j], c[i + j + 1], a.l[i], a.l[j]);
  }
}
IL E mr(I* t) {  // t/2^260 mod p, limbs not normalised; t already holds -bias(.,3)
#pragma GCC unroll 5
  for (int i = 0; i < 5; i++) {
    I m = mq(t[i]);
    L x = cv(m);
    mad(t[i], t[i + 1], x, cv(S1(Q0)));
    mad(t[i + 1], t[i + 2], x, cv(S1(Q1)));
    mad(t[i + 2], t[i + 3], x, cv(S1(Q2)));
#ifdef __AVX512IFMA__
    mad(t[i + 4], t[i + 5], m, S1(1ULL << 46));
#else
    t[i + 4] = AD(t[i + 4], _mm512_and_si512(_mm512_slli_epi64(m, 46), S1(M52)));
    t[i + 5] = AD(t[i + 5], _mm512_srli_epi64(m, 6));
#endif
    t[i + 1] = AD(t[i + 1], _mm512_srli_epi64(t[i], 52));
  }
  E o;
  for (int i = 0; i < 5; i++) o.l[i] = t[5 + i];
  return o;
}
#define U10 _Pragma("GCC unroll 11")
IL E vm(const EL& a, const EL& b) {
  I t[10];
  U10 for (int k = 0; k < 10; k++) t[k] = S1(0 - bias(k, 0) - bias(k, 3));
  wd(t, a, b);
  return mr(t);
}
IL E vma(const E& c, const EL& a, const EL& b) {
  I t[10];
  U10 for (int k = 0; k < 10; k++) {
    t[k] = S1(0 - bias(k, 0) - bias(k, 3));
    if (k >= 5) t[k] = BL ? AD(t[k], c.l[k - 5]) : c.l[k - 5];
  }
  wd(t, a, b);
  return mr(t);
}
IL E vs(const EL& a) {
  I t[10], c[10];
  U10 for (int k = 0; k < 10; k++) {
    c[k] = _mm512_setzero_si512();
    t[k] = S1(0 - bias(k, 1) - 2 * bias(k, 2) - bias(k, 3));
  }
  wsq(t, c, a);
  U10 for (int k = 1; k < 9; k++) t[k] = AD(t[k], AD(c[k], c[k]));
  return mr(t);
}
struct WA {
  I t[11];
  inline __attribute__((always_inline)) void z() { U10 for (int k = 0; k < 11; k++) t[k] = _mm512_setzero_si512(); }
  template <int kind>
  inline __attribute__((always_inline)) void fl(u64 n) {
    U10 for (int k = 0; k < 10; k++) {
      if (BL) t[k] = SB(t[k], S1(n * bias(k, kind)));
      t[k + 1] = AD(t[k + 1], _mm512_srli_epi64(t[k], 52));
      t[k] = _mm512_and_si512(t[k], S1(M52));
    }
  }
};
IL void toacc(Acc& a, const u64* q, int st) {
  u128 c = 0;
  U10 for (int w = 0; w < 9; w++) {
    U10 for (int l = 0; l < 11; l++) if (l * 52 / 64 == w) c += (u128)q[l * st] << (l * 52 % 64);
    a.t[w] = c;
    c >>= 64;
  }
}
IL I r2(I a, I b) { return AD(_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b)); }
IL I r4(I a, I b) { return AD(_mm512_shuffle_i64x2(a, b, 0x88), _mm512_shuffle_i64x2(a, b, 0xdd)); }
IL Acc hs(const WA& w) {
  alignas(64) u64 q[16];
  const I* t = w.t;
  _mm512_store_si512(q, r4(r4(r2(t[0], t[1]), r2(t[2], t[3])), r4(r2(t[4], t[5]), r2(t[6], t[7]))));
  I x = r4(r2(t[8], t[9]), r2(t[10], t[10]));
  _mm512_store_si512(q + 8, r4(x, x));
  Acc a;
  toacc(a, q, 1);
  return a;
}
// an entry of B has two limbs
const int BK = 4, BP = 2;
static const F C16 = fu(16);
struct E2 {
  L l[2];
};
static E2 *KR, *KC;
IL E2 c2(const E& a) { return E2{{cv(a.l[0]), cv(a.l[1])}}; }
IL void wd2(I* t, const E2& a, const EL& b) {
  U10 for (int i = 0; i < 2; i++) { U10 for (int j = 0; j < 5; j++) mad(t[i + j], t[i + j + 1], a.l[i], b.l[j]); }
}
static void keytab2() {
  if (!KR) {
    KR = al<E2>(NC / 8 + 512);
    KC = al<E2>(NC / 8 + 512);
  }
  for (int i = 0; i < NC; i++)
    if (KB[i].l[1] | KB[i].l[2] | KB[i].l[3]) abort();
  for (int i = 0; i < NC / 8; i++) KR[i] = c2(ld<0, 1>(KB + i * 8));
  for (int i = 0; i < NR; i += 8)
    for (int u = 0; u < 64; u++) KC[i * 8 + u] = c2(ld<0, 64>(KB + i * 64 + u));
}
void vfold(F* o, const F* a, int n, const F& r) {
  EL R = cv(bc<4>(r));
  int i = 0;
  for (; i + 8 <= n; i += 8) {
    E x = ld<0, 2>(a + 2 * i), d = dif(ld<0, 2>(a + 2 * i + 1), x);
    st<0>(o + i, vma(x, cv(d), R));
  }
  for (; i < n; i++) o[i] = a[2 * i] + r * (a[2 * i + 1] - a[2 * i]);
}
void vmul(F* o, const F* a, const F* b, int n) {
  int i = 0;
  for (; i + 8 <= n; i += 8) st<0>(o + i, vm(cv(ld<0, 1>(a + i)), cv(ld<4, 1>(b + i))));
  for (; i < n; i++) o[i] = a[i] * b[i];
}
void vscale(F* o, const F* a, const F& r, int n) {
  F s = r;
  EL R = cv(bc<4>(r));
  int i = 0;
  for (; i + 8 <= n; i += 8) st<0>(o + i, vm(cv(ld<0, 1>(a + i)), R));
  for (; i < n; i++) o[i] = a[i] * s;
}
void vaxpy(F* o, const F* a, const F* b, const F& r, int n) {
  F s = r;
  EL R = cv(bc<4>(r));
  int i = 0;
  for (; i + 8 <= n; i += 8) st<0>(o + i, vma(ld<0, 1>(a + i), cv(ld<0, 1>(b + i)), R));
  for (; i < n; i++) o[i] = a[i] + s * b[i];
}
static void foldAB(F* o, const F* a, const F* b, const F& r, int n) {
  EL R = cv(bc<4>(r));
  int i = 0;
  for (; i + 8 <= n; i += 8) {
    E x = ld<0, 1>(a + i), d = dif(ld<0, 1>(b + i), x);
    st<0>(o + i, vma(x, cv(d), R));
  }
  for (; i < n; i++) o[i] = a[i] + r * (b[i] - a[i]);
}
F vdot(const F* a, const F* b, int n) {
  WA s;
  s.z();
  int i = 0;
  while (i + 8 <= n) {
    int m = std::min(256, (n - i) / 8);
    for (int e = 0; e < m; e++, i += 8) wd(s.t, cv(ld<0, 1>(a + i)), cv(ld<0, 1>(b + i)));
    s.fl<0>(m);
  }
  Acc t = hs(s);
  for (; i < n; i++) t.mac(a[i], b[i]);
  return t.red();
}
template <int w>
static void vp(const F* a, const F* b, int n, F* c0, F* c2, const F* wt) {
  WA s, t;
  s.z();
  t.z();
  int i = 0;
  while (i + 8 <= n) {
    int m = std::min(256, (n - i) / 8);
    for (int e = 0; e < m; e++, i += 8) {
      E x = ld<0, 2>(a + 2 * i), d = dif(ld<0, 2>(a + 2 * i + 1), x);
      if (w) {
        EL q = cv(ld<4, 1>(wt + i));
        x = nrm(vm(cv(x), q));
        d = nrm(vm(cv(d), q));
      }
      E y = ld<0, 2>(b + 2 * i);
      wd(s.t, cv(x), cv(y));
      wd(t.t, cv(d), cv(dif(ld<0, 2>(b + 2 * i + 1), y)));
    }
    s.fl<0>(m);
    t.fl<0>(m);
  }
  Acc p = hs(s), q = hs(t);
  for (; i < n; i++) {
    F x = a[2 * i], d = a[2 * i + 1] - x;
    if (w) {
      x = x * wt[i];
      d = d * wt[i];
    }
    p.mac(x, b[2 * i]);
    q.mac(d, b[2 * i + 1] - b[2 * i]);
  }
  *c0 = p.red();
  *c2 = q.red();
}
void vpair(const F* a, const F* b, int n, F* c0, F* c2, const F* w) {
  if (w) vp<1>(a, b, n, c0, c2, w);
  else vp<0>(a, b, n, c0, c2, w);
}
IL E ld4(const F* p, const int* x) {
  I z[4];
  for (int i = 0; i < 4; i++) z[i] = _mm512_loadu_si512(p + x[i]);
  I a = _mm512_unpacklo_epi64(z[0], z[1]), b = _mm512_unpackhi_epi64(z[0], z[1]), c = _mm512_unpacklo_epi64(z[2], z[3]),
    d = _mm512_unpackhi_epi64(z[2], z[3]);
  return to52<0>(_mm512_shuffle_i64x2(a, c, 0x88), _mm512_shuffle_i64x2(b, d, 0x88), _mm512_shuffle_i64x2(a, c, 0xdd),
                 _mm512_shuffle_i64x2(b, d, 0xdd));
}
IL void nx4(int* x, int& p, int& u, int m) {
  for (int j = 0; j < 4; j++) {
    x[j] = p;
    p += 2;
    if ((u += 2) == m) {
      u = 0;
      p += m;
    }
  }
}  // even m: blocks of 8 run across rows
void vrows(const F* a, const F* b, int m, int n, F* c0, F* c2) {
  WA s, t;
  s.z();
  t.z();
  Acc p, q;
  int c = 0, i0 = m % 8 && m % 2 == 0 ? n & ~3 : 0;
  for (int g = 0, o = 0, u = 0, x[4]; g < i0 * m; g += 8) {
    nx4(x, o, u, m);
    E f = ld4(a, x), h = ld4(b, x);
    wd(s.t, cv(f), cv(h));
    wd(t.t, cv(dif(ld4(a + m, x), f)), cv(dif(ld4(b + m, x), h)));
    if (++c == 256) {
      s.fl<0>(c);
      t.fl<0>(c);
      c = 0;
    }
  }
  for (int i = i0; i < n; i++) {
    const F *x = a + 2 * i * m, *y = b + 2 * i * m;
    int u = 0;
    for (; u + 8 <= m; u += 8) {
      E f = ld<0, 1>(x + u), g = ld<0, 1>(y + u);
      wd(s.t, cv(f), cv(g));
      wd(t.t, cv(dif(ld<0, 1>(x + m + u), f)), cv(dif(ld<0, 1>(y + m + u), g)));
      if (++c == 256) {
        s.fl<0>(c);
        t.fl<0>(c);
        c = 0;
      }
    }
    for (; u < m; u++) {
      p.mac(x[u], y[u]);
      q.mac(x[m + u] - x[u], y[m + u] - y[u]);
    }
  }
  s.fl<0>(c);
  t.fl<0>(c);
  *c0 = p.red() + hs(s).red();
  *c2 = q.red() + hs(t).red();
}
void vfoldrows(F* o, const F* a, int m, int n, const F& r) {
  int i0 = m % 8 && m % 2 == 0 ? n & ~3 : 0;
  EL R = cv(bc<4>(r));
  for (int g = 0, p = 0, u = 0, x[4]; g < i0 * m; g += 8) {
    nx4(x, p, u, m);
    E f = ld4(a, x), d = dif(ld4(a + m, x), f);
    st<0>(o + g, vma(f, cv(d), R));
  }
  for (int i = i0; i < n; i++) foldAB(o + i * m, a + 2 * i * m, a + (2 * i + 1) * m, r, m);
}
void vsbox(const F* a, const F* w, int n, F* c) {
  WA s[6];
  for (auto& x : s) x.z();
  int i = 0;
  while (i + 8 <= n) {
    int m = std::min(256, (n - i) / 8);
    for (int e = 0; e < m; e++, i += 8) {
      E x0 = ld<0, 2>(a + 2 * i);
      EL d = cv(dif(ld<0, 2>(a + 2 * i + 1), x0)), x = cv(x0), q = cv(ld<4, 1>(w + i));
      EL x2 = cv(nrm(vs(x))), d2 = cv(nrm(vs(d))), wx = cv(nrm(vm(x, q))), wdl = cv(nrm(vm(d, q))),
         x4 = cv(nrm(vs(x2))), d4 = cv(nrm(vs(d2))), mm = cv(nrm(vm(x2, d2)));
      wd(s[0].t, x4, wx);
      wd(s[1].t, x4, wdl);
      wd(s[2].t, mm, wx);
      wd(s[3].t, mm, wdl);
      wd(s[4].t, d4, wx);
      wd(s[5].t, d4, wdl);
    }
    for (auto& x : s) x.fl<0>(m);
  }
  Acc t[6];
  for (; i < n; i++) {
    F x = a[2 * i], d = a[2 * i + 1] - x, x2 = sqr(x), d2 = sqr(d), x4 = sqr(x2), d4 = sqr(d2), m = x2 * d2,
      wx = w[i] * x, wd = w[i] * d;
    t[0].mac(x4, wx);
    t[1].mac(x4, wd);
    t[2].mac(m, wx);
    t[3].mac(m, wd);
    t[4].mac(d4, wx);
    t[5].mac(d4, wd);
  }
  const int bn[6] = {1, 5, 10, 10, 5, 1};
  static const F k = fu(4096);
  for (int e = 0; e < 6; e++) c[e] = (hs(s[e]).red() * k + t[e].red()) * fu(bn[e]);
}
void lanesB(const F* w, int lo, int hi, F* f) {
  EL q[64];
  for (int u = lo; u < hi; u++) q[u] = cv(bc<4>(w[u - lo]));
  for (int i = 0; i < NR; i += 8) {
    I t[10];
    U10 for (int k = 0; k < 10; k++) t[k] = S1(0 - (hi - lo) * bias(k, BK) - bias(k, 3));
    for (int u = lo; u < hi; u++) wd2(t, KC[i * 8 + u], q[u]);
    st<1>(f + i, mr(t));
  }
}
void rowsB(const F* w, F* o) {
  WA s[8];
  for (auto& x : s) x.z();
  for (int b = 0; b < NR; b += 32) {
    EL q[32];
    for (int i = 0; i < 32; i++) q[i] = cv(bc<0>(w[b + i]));
    for (int g = 0; g < 8; g++) {
      WA t = s[g];
      for (int i = 0; i < 32; i++) wd2(t.t, KR[(b + i) * 8 + g], q[i]);
      t.fl<BK>(32);
      s[g] = t;
    }
  }
  const int r[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  for (int g = 0; g < 8; g++)
    for (int e = 0; e < 8; e++) {
      Acc a;
      toacc(a, (const u64*)s[g].t + e, 8);
      o[g * 8 + r[e]] = a.red();
    }
}
IL F sqfin(WA& s, WA& c) {
  U10 for (int k = 0; k < 10; k++) {
    if (BL) s.t[k] = SB(s.t[k], S1(8 * (bias(k, 1) + 2 * bias(k, 2))));
    if (k && k < 9) s.t[k] = AD(s.t[k], AD(c.t[k], c.t[k]));
  }
  return hs(s).red();
}
static inline void sqpair(F* A, F* B, F* c0, F* c2) {
  WA s, c;
  EL d[8];
  s.z();
  c.z();
  for (int u = 0; u < 8; u++) {
    E x = ld<0, 1>(A + 8 * u);
    d[u] = cv(dif(ld<0, 1>(B + 8 * u), x));
    wsq(s.t, c.t, cv(x));
  }
  *c0 = sqfin(s, c);
  s.z();
  c.z();
  for (int u = 0; u < 8; u++) wsq(s.t, c.t, d[u]);
  *c2 = sqfin(s, c);
}
// polynomial product through a cyclic transform of size n (128..8192), element j = chunk j/m (lane), row j%m, m=n/8;
// values kept in [0,p+2^254)
static E *TN[2], *TX[2][14];
static EL W8[2][4];
static F WR[2];
IL E wk(E a) {
  I h = _mm512_srli_epi64(AD(a.l[4], _mm512_srai_epi64(a.l[3], 52)), 46);
  const u64 q[3] = {Q0, Q1, Q2};
  for (int i = 0; i < 3; i++)
    a.l[i] = SB(a.l[i], _mm512_permutexvar_epi64(
                            h, _mm512_set_epi64(6 * q[i], 5 * q[i], 4 * q[i], 3 * q[i], 2 * q[i], q[i], 0, 0)));
  a.l[4] = SB(a.l[4], _mm512_permutexvar_epi64(h, _mm512_set_epi64(6ULL << 46, 5ULL << 46, 4ULL << 46, 3ULL << 46,
                                                                   2ULL << 46, 1ULL << 46, 0, 0)));
  return nrm(a);
}  // [0,8*2^254) -> [0,2^255+small)
IL E ad(const E& a, const E& b) {
  E o;
  for (int i = 0; i < 5; i++) o.l[i] = AD(a.l[i], b.l[i]);
  return o;
}
IL E sb3(const E& b, const E& a) {
  E o;
  const u64 q[5] = {3 * Q0, 3 * Q1, 3 * Q2, 0, 3ULL << 46};
  for (int i = 0; i < 5; i++) {
    o.l[i] = SB(b.l[i], a.l[i]);
    if (q[i]) o.l[i] = AD(o.l[i], S1(q[i]));
  }
  return o;
}
IL void bf(E& x, E& y, const EL* w) {
  E s = wk(ad(x, y)), d = sb3(x, y);
  x = s;
  y = w ? nrm(vm(cv(nrm(d)), *w)) : wk(d);
}  // (x+y, (x-y)w); outputs < 2.3p
IL void bi(E& x, E& y, const EL* w) {
  E t = w ? vm(cv(y), *w) : y;
  y = wk(sb3(x, t));
  x = wk(ad(x, t));
}
IL void tr88(E* a) {
  for (int l = 0; l < 5; l++) {
    I x[8], y[8];
    for (int i = 0; i < 4; i++) {
      x[2 * i] = _mm512_unpacklo_epi64(a[2 * i].l[l], a[2 * i + 1].l[l]);
      x[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i].l[l], a[2 * i + 1].l[l]);
    }
    for (int i = 0; i < 2; i++)
      for (int j = 0; j < 2; j++) {
        y[4 * i + j] = _mm512_shuffle_i64x2(x[4 * i + j], x[4 * i + j + 2], 0x88);
        y[4 * i + j + 2] = _mm512_shuffle_i64x2(x[4 * i + j], x[4 * i + j + 2], 0xdd);
      }
    for (int j = 0; j < 4; j++) {
      a[j].l[l] = _mm512_shuffle_i64x2(y[j], y[j + 4], 0x88);
      a[j + 4].l[l] = _mm512_shuffle_i64x2(y[j], y[j + 4], 0xdd);
    }
  }
}
void vpow(F* t, const F& x, int n);
static void ntw() {
  u64 e[4] = {P0 >> 13 | P1 << 51, P1 >> 13, 0, P3 >> 13};
  WR[0] = fpow(fu(5), e, 4);
  WR[1] = inv(WR[0]);
  F* t = al<F>(4096);
  for (int d = 0; d < 2; d++) {
    for (int s = 3; s < 13; s++) {
      vpow(t, fpow(WR[d], 4096 >> s), 1 << s);
      TX[d][s] = al<E>(1 << (s - 3));
      for (int i = 0; i < 1 << (s - 3); i++) ((EL*)TX[d][s])[i] = cv(ld<4, 1>(t + 8 * i));
    }
    for (int i = 0; i < 4; i++) W8[d][i] = cv(bc<4>(fpow(WR[d], 1024 * i)));
    TN[d] = al<E>(1024);
  }
}
static void nf(E* a, int m) {
  if (m > 64) {
    const EL* w = (EL*)TX[0][__builtin_ctz(m) + 2];
    for (int j = 0; j < m / 2; j++) bf(a[j], a[j + m / 2], w + j);
    nf(a, m / 2);
    nf(a + m / 2, m / 2);
    return;
  }
  for (int l = m / 2; l >= 1; l /= 2) {
    const EL* w = (EL*)TX[0][__builtin_ctz(l) + 3];
    for (int s = 0; s < m; s += 2 * l)
      for (int j = 0; j < l; j++) bf(a[s + j], a[s + j + l], w + j);
  }
  static const int o[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  for (int s = 0; s < m; s += 8) {
    E* x = a + s;
    tr88(x);
    for (int l = 4; l >= 1; l /= 2)
      for (int b = 0; b < 8; b += 2 * l)
        for (int j = 0; j < l; j++) bf(x[o[b + j]], x[o[b + j + l]], j ? &W8[0][j * 4 / l] : 0);
  }
}
static void ni(E* a, int m) {
  if (m > 64) {
    ni(a, m / 2);
    ni(a + m / 2, m / 2);
    const EL* w = (EL*)TX[1][__builtin_ctz(m) + 2];
    for (int j = 0; j < m / 2; j++) bi(a[j], a[j + m / 2], w + j);
    return;
  }
  static const int o[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  for (int s = 0; s < m; s += 8) {
    E* x = a + s;
    for (int l = 1; l < 8; l *= 2)
      for (int b = 0; b < 8; b += 2 * l)
        for (int j = 0; j < l; j++) bi(x[o[b + j]], x[o[b + j + l]], j ? &W8[1][j * 4 / l] : 0);
    tr88(x);
  }
  for (int l = 1; l < m; l *= 2) {
    const EL* w = (EL*)TX[1][__builtin_ctz(l) + 3];
    for (int s = 0; s < m; s += 2 * l)
      for (int j = 0; j < l; j++) bi(a[s + j], a[s + j + l], w + j);
  }
}
void vpmul(F* o, const F* a, const F* b, int n) {
  if (!TN[0]) ntw();
  int m = n / 8;
  for (int i = 0; i < m; i++) {
    TN[0][i] = ld<0, 1>(a + 8 * i);
    TN[1][i] = ld<0, 1>(b + 8 * i);
  }
  nf(TN[0], m);
  nf(TN[1], m);
  static F k[14];
  int g = __builtin_ctz(n);
  if (k[g] == F0) k[g] = inv(fu(n)) * C16;
  EL c = cv(bc<4>(k[g]));
  for (int i = 0; i < m; i++) TN[0][i] = nrm(vm(cv(TN[0][i]), cv(TN[1][i])));
  ni(TN[0], m);
  for (int i = 0; i < m; i++) st<0>(o + 8 * i, vm(cv(TN[0][i]), c));
}
// o[i] (+)= sum_{s<m} w[s]*a[s][i*ST]
template <int ST>
static void vl(F* o, const F* const* a, const F* w, int m, int n, bool acc) {
  EL q[64];
  for (int s = 0; s < m; s++) q[s] = cv(bc<4>(w[s]));
  for (int i = 0; i < n; i += 8) {
    I t[10];
    U10 for (int k = 0; k < 10; k++) t[k] = S1(0 - m * bias(k, 0) - bias(k, 3));
    if (acc) {
      E c = ld<0, 1>(o + i);
      for (int k = 0; k < 5; k++) t[5 + k] = AD(t[5 + k], c.l[k]);
    }
    for (int s = 0; s < m; s++) wd(t, cv(ld<0, ST>(a[s] + i * ST)), q[s]);
    st<1>(o + i, mr(t));
  }
}
void vlin(F* o, const F* const* a, const F* w, int m, int n, int stp, bool acc) {
  if (m > 64 || n % 8) abort();
  switch (stp) {
    case 1: vl<1>(o, a, w, m, n, acc); break;
    case 2: vl<2>(o, a, w, m, n, acc); break;
    case 24: vl<24>(o, a, w, m, n, acc); break;
    case 26: vl<26>(o, a, w, m, n, acc); break;
    case 28: vl<28>(o, a, w, m, n, acc); break;
    case 32: vl<32>(o, a, w, m, n, acc); break;
    case 64: vl<64>(o, a, w, m, n, acc); break;
    case 128: vl<128>(o, a, w, m, n, acc); break;
    default:
      for (int i = 0; i < n; i++) {
        Acc t;
        for (int s = 0; s < m; s++) t.mac(w[s], a[s][i * stp]);
        o[i] = acc ? o[i] + t.red() : t.red();
      }
  }
}
static EL* T6;
static void t6() {
  T6 = al<EL>(16);
  for (int k = 1; k < 8; k++) T6[k] = cv(bc<4>(TW[k]));
  const int o[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  for (int m = 1; m < 8; m *= 2)
    for (int b = 0; b < m; b++) {
      F t[8];
      for (int e = 0; e < 8; e++) t[o[e]] = TW[8 * m + e * m + b];
      T6[7 + m + b] = cv(ld<4, 1>(t));
    }
}
void ntt64(F* a) {
  if (!T6) t6();
  E x[8];
  for (int i = 0; i < 8; i++) x[i] = ld<0, 1>(a + 8 * i);
  int k = 1;
  for (int l = 4; l >= 1; l /= 2)
    for (int s = 0; s < 8; s += 2 * l, k++)
      for (int j = s; j < s + l; j++) bi(x[j], x[j + l], T6 + k);
  tr88(x);
  static const int o[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  for (int l = 4; l >= 1; l /= 2)
    for (int s = 0; s < 8; s += 2 * l, k++)
      for (int j = s; j < s + l; j++) bi(x[o[j]], x[o[j + l]], T6 + k);
  tr88(x);
  for (int i = 0; i < 8; i++) st<0>(a + 8 * i, x[i]);
}
void ntt64T(F* a) {
  if (!T6) t6();
  E x[8];
  for (int i = 0; i < 8; i++) x[i] = ld<0, 1>(a + 8 * i);
  tr88(x);
  static const int o[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  for (int l = 1; l < 8; l *= 2)
    for (int s = 0, k = 7 + 4 / l; s < 8; s += 2 * l, k++)
      for (int j = s; j < s + l; j++) bf(x[o[j]], x[o[j + l]], T6 + k);
  tr88(x);
  for (int l = 1; l < 8; l *= 2)
    for (int s = 0, k = 4 / l; s < 8; s += 2 * l, k++)
      for (int j = s; j < s + l; j++) bf(x[j], x[j + l], T6 + k);
  for (int i = 0; i < 8; i++) st<0>(a + 8 * i, x[i]);
}
static EL* P5;
static E* P5R;
static F P5m;
static void inv4(F a[4][8]) {
  for (int c = 0; c < 4; c++) {
    int q = c;
    while (a[q][c] == F0) q++;
    for (int j = 0; j < 8; j++) std::swap(a[q][j], a[c][j]);
    F x = inv(a[c][c]);
    for (int j = 0; j < 8; j++) a[c][j] *= x;
    for (int r = 0; r < 4; r++)
      if (r != c) {
        F y = a[r][c];
        for (int j = 0; j < 8; j++) a[r][j] -= y * a[c][j];
      }
  }
}
void p5init(const F* M, const F* RC) {
  if (!P5) {
    P5 = al<EL>(16);
    P5R = al<E>(8);
  }
  static const int L[8] = {0, 2, 1, 3, 4, 6, 5, 7};
  F k[5][4], a[4][8], c[4], O[4][4], t[8];
  auto mul = [&](const F* x, F* y) {
    for (int j = 0; j < 4; j++) {
      y[j] = F0;
      for (int i = 0; i < 4; i++) y[j] += x[i] * M[5 * i + j + 6];
    }
  };
  memcpy(k[0], M + 1, 128);
  for (int i = 0; i < 4; i++) mul(k[i], k[i + 1]);
  for (int j = 0; j < 4; j++)
    for (int i = 0; i < 8; i++) a[j][i] = i < 5 ? k[i][j] : F0;
  inv4(a);
  for (int j = 0; j < 4; j++) c[j] = a[3 - j][4];
  memcpy(O[0], k[0], 128);
  for (int j = 0; j < 3; j++) {
    mul(O[j], O[j + 1]);
    for (int i = 0; i < 4; i++) O[j + 1][i] -= c[j] * k[0][i];
  }
  auto put = [&](int n) {
    P5[n] = cv(ld<4, 1>(t));
    memset(t, 0, 256);
  };
  memset(t, 0, 256);
  for (int j = 0; j < 5; j++) {
    for (int i = 0; i < 5; i++) t[i] = M[5 * i + j];
    put(j);
    t[4] = M[j];
    for (int i = 0; i < 4; i++)
      for (int l = 0; l < 4; l++) t[L[i]] += O[i][l] * M[5 * l + 5 + j];
    put(5 + j);
  }
  for (int i = 0; i < 4; i++) {
    t[L[i]] = c[i];
    for (int l = 0; l < 4; l++) t[L[4 + i]] += O[i][l] * M[5 * l + 5];
  }
  put(10);
  for (int j = 0; j < 4; j++)
    for (int i = 0; i < 8; i++) a[j][i] = i < 4 ? O[j][i] : i - 4 == j ? F1 : F0;
  inv4(a);
  for (int j = 0; j < 4; j++) {
    for (int i = 0; i < 4; i++) t[i + 1] = a[i][4 + j];
    put(11 + j);
  }
  P5[15] = cv(bc<4>(fu(65536)));
  for (int r = 0; r < 8; r++) {
    if (r == 3) t[4] = RC[20];
    else if (r == 4) memcpy(t + 1, RC + 77, 128);
    else memcpy(t, RC + (r < 3 ? 5 * r + 5 : 5 * r + 56), 160);
    P5R[r] = ld<0, 1>(t);
    memset(t, 0, 256);
  }
  P5m = M[0];
}
template <int n, int id>
IL E mx5(const E& x, const EL* m, const E& c) {
  I t[10];
  U10 for (int k = 0; k < 10; k++) {
    t[k] = S1(0 - n * bias(k, 0) - bias(k, 3));
    if (k >= 5) t[k] = BL ? AD(t[k], c.l[k - 5]) : c.l[k - 5];
  }
  for (int j = 0; j < n; j++) {
    E b;
    I q = S1(id || j == 0 || j > 2 ? j : 3 - j);
    for (int l = 0; l < 5; l++) b.l[l] = _mm512_permutexvar_epi64(q, x.l[l]);
    wd(t, cv(b), m[j]);
  }
  return mr(t);
}
IL E sb5(const E& x) {
  EL a = cv(x);
  return cn<0>(vm(cv(nrm(vs(cv(nrm(vs(a)))))), cv(nrm(vm(a, P5[15])))));
}
void ptrace5(F* in, F* out, const F* RC) {
  E x = ld<0, 1>(in);
  for (int r = 0; r < 4; r++) {
    if (r) pk(in + 5 * r, x);
    x = sb5(x);
    pk(out + 5 * r, x);
    x = cn<0>(mx5<5, 0>(x, P5 + (r < 3 ? 0 : 5), P5R[r]));
  }  // in[0..4] given, in[5..7] < p; arrays of 104
  pk(in + 24, x);
  F a = in[28], u = in[24];
  const I z = _mm512_set_epi64(0, 0, 0, 0, 0, 3, 2, 1);
  for (int r = 20; r < 76; r++) {
    in[r] = a;
    F a2 = sqr(a), da = P5m * a, a4 = sqr(a2), c = u + RC[r + 1], y = a4 * a;
    a = a4 * da + c;
    out[r] = y;
    E m = vm(
        cv(to52<0>(_mm512_mask_set1_epi64(S1(u.l[0]), 0xf0, y.l[0]), _mm512_mask_set1_epi64(S1(u.l[1]), 0xf0, y.l[1]),
                   _mm512_mask_set1_epi64(S1(u.l[2]), 0xf0, y.l[2]), _mm512_mask_set1_epi64(S1(u.l[3]), 0xf0, y.l[3]))),
        P5[10]);
    i64 q[5];
    for (int l = 0; l < 5; l++) {
      x.l[l] = AD(AD(m.l[l], _mm512_shuffle_i64x2(m.l[l], m.l[l], 0x4e)), _mm512_maskz_permutexvar_epi64(7, z, x.l[l]));
      q[l] = _mm_cvtsi128_si64(_mm512_castsi512_si128(x.l[l]));
    }
    u = comb<52, 5>(q, 1);
  }
  x = cn<1>(mx5<4, 1>(nrm(x), P5 + 11, P5R[4]));
  {
    E y = bc<0>(a);
    for (int l = 0; l < 5; l++) x.l[l] = _mm512_mask_mov_epi64(x.l[l], 1, y.l[l]);
  }
  for (int r = 0; r < 4; r++) {
    pk(in + 76 + 5 * r, x);
    x = sb5(x);
    pk(out + 76 + 5 * r, x);
    if (r < 3) x = cn<0>(mx5<5, 0>(x, P5, P5R[5 + r]));
  }
}
void lanesBN(int n, const F* const* w, const int* lo, const int* hi, F* const* f) {
  static EL* q = al<EL>(256);
  if (n > 4) abort();
  for (int c = 0; c < n; c++)
    for (int u = lo[c]; u < hi[c]; u++) q[c * 64 + u] = cv(bc<4>(w[c][u - lo[c]]));
  for (int i = 0; i < NR; i += 8)
    for (int c = 0; c < n; c++) {
      I t[10];
      U10 for (int k = 0; k < 10; k++) t[k] = S1(0 - (hi[c] - lo[c]) * bias(k, BK) - bias(k, 3));
      for (int u = lo[c]; u < hi[c]; u++) {
        if (c < 2)
          for (int e = 0; e < BP; e++) _mm_prefetch((const char*)(KC + i * 8 + u + 128) + 64 * e, _MM_HINT_T1);
        wd2(t, KC[i * 8 + u], q[c * 64 + u]);
      }
      st<1>(f[c] + i, mr(t));
    }
}
void veq(F* t, const F* r, int n) {
  t[0] = F1;
  for (int b = 0; b < n; b++) {
    int m = 1 << b;
    vscale(t + m, t, r[b], m);
    for (int i = 0; i < m; i++) t[i] -= t[m + i];
  }
}
void vpow(F* t, const F& x, int n) {
  t[0] = F1;
  F y = x;
  for (int m = 1; m < n; m *= 2) {
    vscale(t + m, t, y, std::min(m, n - m));
    y = sqr(y);
  }
}
static void gfold(F* G, int st, int m, const F& r) {
  for (int x = 0; x < m; x += 2)
    for (int y = 0; y < m; y++) G[x / 2 * st + y] = G[x * st + y] + r * (G[(x + 1) * st + y] - G[x * st + y]);
  for (int x = 0; x < m / 2; x++)
    for (int y = 0; y < m; y += 2) G[x * st + y / 2] = G[x * st + y] + r * (G[x * st + y + 1] - G[x * st + y]);
}
struct SqS {
  const int16_t* z;
  F k[2], G[1024], r[5], q[3], Q, E[NR / 32 * 128];
  int b, n;
};
void SqSC::init(const int16_t* z, const F* k2) {
  static SqS* S = al<SqS>(1);
  static D* acc = al<D>(1024);
  s = S;
  S->z = z;
  S->k[0] = k2[0];
  S->k[1] = k2[1];
  S->b = 0;
  {
    I o = _mm512_setzero_si512();
    for (int i = 0; i < NC; i += 32) o = _mm512_or_si512(o, _mm512_loadu_si512(z + NC + i));
    S->n = k2[1] == F0 || !_mm512_test_epi64_mask(o, o) ? 1 : 2;
  }
  for (int c = 0; c < S->n; c++) {
    memset(acc, 0, 65536);
    for (int b = 0; b < NR; b += 32) {
      D d[32][8];
      for (int t = 0; t < 32; t++)
        for (int v = 0; v < 8; v++)
          d[t][v] = _mm512_cvtepi32_pd(
              _mm256_cvtepi16_epi32(_mm_loadu_si128((const __m128i*)(z + c * NC + (b + t) * 64 + v * 8))));
      for (int t0 = 0; t0 < 32; t0 += 4)
        for (int t1 = t0; t1 < 32; t1 += 4) {
          D x[16], *a = acc + (t0 * 8 + t1) * 4;
          for (int e = 0; e < 16; e++) x[e] = a[e];
          for (int v = 0; v < 8; v++) {
#pragma GCC unroll 16
            for (int e = 0; e < 16; e++) x[e] = _mm512_fmadd_pd(d[t0 + e / 4][v], d[t1 + e % 4][v], x[e]);
          }
          for (int e = 0; e < 16; e++) a[e] = x[e];
        }
    }
    F kk = k2[c] * R2;
    for (int x = 0; x < 32; x++)
      for (int y = x; y < 32; y++) {
        i64 g = _mm512_reduce_add_pd(acc[((x & 28) * 8 + (y & 28)) * 4 + (x & 3) * 4 + (y & 3)]);
        F v = raw(g < 0 ? -g : g) * kk;
        if (g < 0) v = -v;
        if (c) v += S->G[x * 32 + y];
        S->G[x * 32 + y] = S->G[y * 32 + x] = v;
      }
  }
}
void SqSC::round(F* c) {
  SqS* S = (SqS*)s;
  if (S->b < 5) {
    F a = F0, m = F0, d = F0;
    for (int x = 0; x < (32 >> S->b); x += 2) {
      a += S->G[x * 33];
      m += S->G[x * 33 + 1];
      d += S->G[x * 33 + 33];
    }
    c[0] = a;
    c[1] = m + m - a - a;
    c[2] = a + d - m - m;
  } else {
    F a[2] = {F0, F0}, d[2] = {F0, F0};
    for (int x = 0; x < (NR >> S->b); x += 2)
      for (int e = 0; e < S->n; e++) {
        F u, v;
        sqpair(S->E + x * 128 + e * 64, S->E + x * 128 + 128 + e * 64, &u, &v);
        a[e] += u;
        d[e] += v;
      }
    c[0] = a[0] * S->k[0] + a[1] * S->k[1];
    c[2] = d[0] * S->k[0] + d[1] * S->k[1];
    c[1] = S->Q - c[0] - c[0] - c[2];
  }
  memcpy(S->q, c, 96);
}
void SqSC::bind(const F& r) {
  SqS* S = (SqS*)s;
  S->Q = S->q[0] + r * (S->q[1] + r * S->q[2]);
  if (S->b < 5) {
    S->r[S->b] = r;
    if (S->b < 4) gfold(S->G, 32, 32 >> S->b, r);
    else {
      F eq[32];
      veq(eq, S->r, 5);
      alignas(64) int16_t W[1024];
      mkW16(W, eq, 32);
      for (int c = 0; c < S->n; c++)
        for (int b = 0; b < NR / 32; b++) {
          alignas(64) int32_t t[16][64];
          for (int g = 0; g < 16; g++)
            for (int h = 0; h < 2; h++) {
              const int16_t* p = S->z + c * NC + (b * 32 + 2 * g) * 64 + h * 32;
              I x = _mm512_loadu_si512(p), y = _mm512_loadu_si512(p + 64);
              _mm512_store_si512(t[g] + h * 32, _mm512_unpacklo_epi16(x, y));
              _mm512_store_si512(t[g] + h * 32 + 16, _mm512_unpackhi_epi16(x, y));
            }
          for (int p = 0; p < 64; p += 8) {
            I x[16];
            for (int e = 0; e < 16; e++) x[e] = _mm512_setzero_si512();
            for (int g = 0; g < 16; g++) {
              I w0 = _mm512_load_si512(W + g * 64), w1 = _mm512_load_si512(W + g * 64 + 32);
#pragma GCC unroll 8
              for (int e = 0; e < 8; e++) {
                I v = _mm512_set1_epi32(t[g][p + e]);
                x[2 * e] = _mm512_dpwssd_epi32(x[2 * e], w0, v);
                x[2 * e + 1] = _mm512_dpwssd_epi32(x[2 * e + 1], w1, v);
              }
            }
            for (int e = 0; e < 8; e++) S->E[b * 128 + c * 64 + p + e] = comb32(x[2 * e], x[2 * e + 1]);
          }
        }
    }
  } else
    for (int x = 0; x < (NR >> S->b); x += 2) foldAB(S->E + x * 64, S->E + x * 128, S->E + x * 128 + 128, r, 64 * S->n);
  S->b++;
}
const int NBM = 8, NK = NR / 16;
struct BoS {
  int nb, b, na;
  F ka[NBM], e[64], nh[64], c, tau[LN + 1], it[LN], s, Q, q[3], G[256], L[16], r[4], E[NK * NBM * 64];
  uint8_t zf[NK * NBM], pat[6][NK * NBM][64];
  int id[NK * NBM];
  I W[NK * NBM];
};
void BoolSC::init(const u64* const* b, int nb, const F* ka, const F* e, const F& tau) {
  static BoS* S = al<BoS>(1);
  s = S;
  if (nb > NBM) abort();
  S->nb = nb;
  S->b = 0;
  S->s = F1;
  memcpy(S->ka, ka, nb * 32);
  memcpy(S->e, e, 2048);
  S->tau[0] = tau;
  S->it[0] = inv(tau);
  for (int i = 0; i < LN; i++) {
    S->tau[i + 1] = sqr(S->tau[i]);
    if (i) S->it[i] = sqr(S->it[i - 1]);
  }
  static F h = inv(fu(2));
  F e2[64];
  S->c = F0;
  for (int u = 0; u < 64; u++) {
    e2[u] = sqr(e[u]);
    S->nh[u] = -(e[u] * h);
    S->c += sqr(S->nh[u]);
  }
  static const int pa[6] = {0, 0, 0, 1, 1, 2}, pb[6] = {1, 2, 3, 2, 3, 3};
  int na = 0;
  F w = F1;
  for (int k = 0; k < NK; k++) {
    for (int j = 0; j < nb; j++) {
      const u64* p = b[j] + k * 16;
      u64 o = 0;
      for (int t = 0; t < 16; t++) o |= p[t];
      S->zf[k * nb + j] = !o;
      if (!o) continue;
      I n[4];
      for (int a = 0; a < 4; a++) {
        n[a] = _mm512_maskz_set1_epi8(p[4 * a], 1);
        for (int t = 1; t < 4; t++) n[a] = _mm512_or_si512(n[a], _mm512_maskz_set1_epi8(p[4 * a + t], 1 << t));
      }
      for (int q = 0; q < 6; q++)
        _mm512_storeu_si512(S->pat[q][na], _mm512_or_si512(n[pa[q]], _mm512_slli_epi16(n[pb[q]], 4)));
      S->W[na] = to43(w * ka[j]);
      S->id[na++] = k * nb + j;
    }
    w *= S->tau[4];
  }
  S->na = na;
  static F* val = al<F>(136 * 64);
  static I hs[2][256];
  for (int q = 0; q < 6; q++)
    for (int u0 = 0; u0 < 64; u0 += 2) {
      memset(hs, 0, sizeof hs);
      for (int a = 0; a < na; a++) {
        I v = S->W[a];
        int x = S->pat[q][a][u0], y = S->pat[q][a][u0 + 1];
        hs[0][x] = _mm512_add_epi64(hs[0][x], v);
        hs[1][y] = _mm512_add_epi64(hs[1][y], v);
      }
      for (int f = 0; f < 2; f++) {
        I* g = hs[f];
        int u = u0 + f, full = (q == 0 || q == 5);
        for (int hi = 0; hi < 16; hi++) {
          I x[16];
          for (int i = 0; i < 16; i++) x[i] = g[hi * 16 + i];
#pragma GCC unroll 4
          for (int t = 1; t < 16; t *= 2)
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++)
              if (!(i & t)) x[i] = _mm512_add_epi64(x[i], x[i | t]);
          for (int i = 0; i < 16; i++) g[hi * 16 + i] = x[i];
        }
        for (int lo = 0; lo < 16; lo++) {
          int pc = __builtin_popcount(lo);
          if (pc > 2 || (!full && pc != 1)) continue;
          I x[16];
          for (int i = 0; i < 16; i++) x[i] = g[i * 16 + lo];
#pragma GCC unroll 4
          for (int t = 1; t < 16; t *= 2)
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++)
              if (!(i & t)) x[i] = _mm512_add_epi64(x[i], x[i | t]);
          for (int i = 0; i < 16; i++) g[i * 16 + lo] = x[i];
        }
        for (int x = 0; x < 8; x++)
          for (int y = x; y < 8; y++)
            if (full || (x < 4 && y >= 4)) {
              int X = x < 4 ? 4 * pa[q] + x : 4 * pb[q] + x - 4, Y = y < 4 ? 4 * pa[q] + y : 4 * pb[q] + y - 4;
              val[(Y * (Y + 1) / 2 + X) * 64 + u] = fr43(g[1 << x | 1 << y]);
            }
      }
    }
  for (int y = 0; y < 16; y++)
    for (int x = 0; x <= y; x++) S->G[x * 16 + y] = S->G[y * 16 + x] = vdot(val + (y * (y + 1) / 2 + x) * 64, e2, 64);
  for (int x = 0; x < 16; x++) S->L[x] = S->G[x * 17];
}
void BoolSC::round(F* c) {
  BoS* S = (BoS*)s;
  int b = S->b, nb = S->nb;
  F *q = S->q, w = F1;
  q[0] = q[1] = q[2] = F0;
  if (b < 4)
    for (int x = 0; x < (16 >> b); x += 2) {
      F a = S->G[x * 17], m = S->G[x * 17 + 1], d = S->G[x * 17 + 17];
      q[0] += w * (a - S->L[x]);
      q[1] += w * (m + m - a - a - S->L[x + 1] + S->L[x]);
      q[2] += w * (a + d - m - m);
      w *= S->tau[b + 1];
    }
  else {
    for (int x = 0; x < (NR >> b); x += 2) {
      Acc s0, s2;
      for (int j = 0; j < nb; j++) {
        int A = x * nb + j, B = A + nb;
        if (S->zf[A] && S->zf[B]) continue;
        if (S->zf[A]) memcpy(S->E + A * 64, S->nh, 2048);
        if (S->zf[B]) memcpy(S->E + B * 64, S->nh, 2048);
        S->zf[A] = 0;
        F u, v;
        sqpair(S->E + A * 64, S->E + B * 64, &u, &v);
        s0.mac(u - S->c, S->ka[j]);
        s2.mac(v, S->ka[j]);
      }
      q[0] += w * s0.red();
      q[2] += w * s2.red();
      w *= S->tau[b + 1];
    }
    F at1 = (S->Q - q[0]) * S->it[b];
    if (S->tau[0] == F0)  // the last claim does not give q(1), and only the first pair of rows has weight
      for (int j = nb; j < 2 * nb; j++) {
        F u, v;
        if (S->zf[j] && S->zf[j - nb]) continue;
        sqpair(S->E + j * 64, S->E + j * 64, &u, &v);
        at1 += (u - S->c) * S->ka[j - nb];
      }
    q[1] = at1 - q[0] - q[2];
  }
  F t = S->tau[b] - F1;
  c[0] = S->s * q[0];
  c[1] = S->s * (q[1] + t * q[0]);
  c[2] = S->s * (q[2] + t * q[1]);
  c[3] = S->s * t * q[2];
}
void BoolSC::bind(const F& r) {
  BoS* S = (BoS*)s;
  int b = S->b, nb = S->nb;
  S->Q = S->q[0] + r * (S->q[1] + r * S->q[2]);
  S->s *= F1 + (S->tau[b] - F1) * r;
  if (b < 4) {
    S->r[b] = r;
    if (b < 3) {
      gfold(S->G, 16, 16 >> b, r);
      vfold(S->L, S->L, 8 >> b, r);
    } else {
      F eq[16];
      static F t[8][2][256];
      veq(eq, S->r, 4);
      for (int u = 0; u < 64; u += 8) {
        for (int f = 0; f < 8; f++)
          for (int h = 0; h < 2; h++) {
            F* p = t[f][h];
            p[0] = h ? F0 : S->nh[u + f];
            for (int e = 0; e < 8; e++) {
              F v = eq[h * 8 + e] * S->e[u + f];
              for (int i = 0; i < (1 << e); i++) p[i + (1 << e)] = p[i] + v;
            }
          }
        for (int a = 0; a < S->na; a++)
          for (int f = 0; f < 8; f++)
            S->E[S->id[a] * 64 + u + f] = t[f][0][S->pat[0][a][u + f]] + t[f][1][S->pat[5][a][u + f]];
      }
    }
  } else
    for (int x = 0; x < (NR >> b); x += 2)
      for (int j = 0; j < nb; j++) {
        int A = x * nb + j, O = x / 2 * nb + j, z = S->zf[A];
        if (!z) foldAB(S->E + O * 64, S->E + A * 64, S->E + (A + nb) * 64, r, 64);
        S->zf[O] = z;
      }
  S->b++;
}

// ---- int16 columns
void commitraw(const Col* c, int k, F* U, double* e, u64 w) { commit0(c, k, U, e, w); }
// Gram matrices of the 32 embeddings, f32: re,im [32][32*32] (upper triangle by 2x4 tiles)
typedef __m512 S;
static inline S hh1(S a, S b) { return _mm512_unpacklo_ps(a, b) + _mm512_unpackhi_ps(a, b); }
static inline S hh2(S a, S b) { return _mm512_shuffle_ps(a, b, 0x44) + _mm512_shuffle_ps(a, b, 0xee); }
static inline S hh4(S a, S b) { return _mm512_shuffle_f32x4(a, b, 0x88) + _mm512_shuffle_f32x4(a, b, 0xdd); }
void gram32(const Col* c, int k, double* re, double* im) {
  const int G = 8;
  int kk = (k + 3) & ~3, st = 2 * kk, es = G * st + 1;
  static S *X = hal<S>(H * (G * 64 + 1)), *A = hal<S>(H * 80);
  D t[2][2 * H];
  memset(A, 0, 64 * H * 80);
  memset(X, 0, 64 * H * es);
  u64 zr[G];
  for (auto& v : zr) v = ~0ULL;  // zr: slots known to hold zeros
  for (int b = 0; b < NR; b += 16 * G) {
    u64 act = 0;
    for (int g = 0; g < G; g++)
      for (int j = 0; j < k; j++) {
        const int8_t* q = c[j] + (b + 16 * g) * 64;
        I o = _mm512_setzero_si512();
        for (int i = 0; i < 16; i++) o = _mm512_or_si512(o, _mm512_loadu_si512(q + 64 * i));
        S* x = X + g * st + 2 * j;
        if (!_mm512_test_epi64_mask(o, o)) {
          if (!(zr[g] >> j & 1)) {
            for (int e = 0; e < H; e++) x[e * es] = x[e * es + 1] = _mm512_setzero_ps();
            zr[g] |= 1ULL << j;
          }
          continue;
        }
        act |= 1ULL << j;
        zr[g] &= ~(1ULL << j);
        fw8(q, t[0], 2);
        fw8(q + 512, t[1], 2);
        for (int e = 0; e < 2 * H; e++)
          x[(e >> 1) * es + (e & 1)] =
              _mm512_insertf32x8(_mm512_castps256_ps512(_mm512_cvtpd_ps(t[0][e])), _mm512_cvtpd_ps(t[1][e]), 1);
      }
    for (int e = 0; e < H; e++) {
      S* a = A + 80 * e;
      for (int i = 0; i < k; i += 2)
        for (int j = i & ~3; j < k; j += 4, a++) {
          if (!(act >> i & 3) || !(act >> j & 15)) continue;
          S x[16];
          for (auto& v : x) v = _mm512_setzero_ps();
          const S* p = X + e * es;
#pragma GCC unroll 2
          for (int g = 0; g < G; g++, p += st) {
            S r0 = p[2 * i], m0 = p[2 * i + 1], r1 = p[2 * i + 2], m1 = p[2 * i + 3];
#pragma GCC unroll 4
            for (int v = 0; v < 4; v++) {
              S r = p[2 * (j + v)], m = p[2 * (j + v) + 1];
              x[v] = _mm512_fmadd_ps(r0, r, _mm512_fmadd_ps(m0, m, x[v]));
              x[4 + v] = _mm512_fmadd_ps(r0, m, _mm512_fnmadd_ps(m0, r, x[4 + v]));
              x[8 + v] = _mm512_fmadd_ps(r1, r, _mm512_fmadd_ps(m1, m, x[8 + v]));
              x[12 + v] = _mm512_fmadd_ps(r1, m, _mm512_fnmadd_ps(m1, r, x[12 + v]));
            }
          }
          S y[4];
          for (int v = 0; v < 4; v++) y[v] = hh2(hh1(x[4 * v], x[4 * v + 1]), hh1(x[4 * v + 2], x[4 * v + 3]));
          *a += hh4(hh4(y[0], y[1]), hh4(y[2], y[3]));
        }
    }
  }
  for (int e = 0; e < H; e++) {
    const float* a = (float*)(A + 80 * e);
    double *R = re + 1024 * e, *M = im + 1024 * e;
    for (int i = 0; i < k; i += 2)
      for (int j = i & ~3; j < k; j += 4, a += 16)
        for (int u = 0; u < 2 && i + u < k; u++)
          for (int v = 0; v < 4 && j + v < k; v++) {
            int x = (i + u) * k + j + v, y = (j + v) * k + i + u;
            R[x] = R[y] = a[8 * u + v];
            M[x] = a[8 * u + 4 + v];
            M[y] = x == y ? 0 : -a[8 * u + 4 + v];
          }
  }
}
// ryz[a]=sum_i <y_i,X^a z_i>, rzz[a]=sum_i <z_i,X^a z_i>, integers; returns the largest rounding distance
double corr64(const int16_t* y, const int32_t* z, i64* ryz, i64* rzz) {
  D a[2 * H], b[2 * H], r[H], m[H], q[H], o[H];
  for (int e = 0; e < H; e++) r[e] = m[e] = q[e] = o[e] = _mm512_setzero_pd();
  for (int i = 0; i < NC; i += 512) {
    fw8(y + i, a, 2);
    fw8(z + i, b, 2);
    for (int e = 0; e < H; e++) {
      D u = a[2 * e], v = a[2 * e + 1], s = b[2 * e], t = b[2 * e + 1];
      r[e] = _mm512_fmadd_pd(u, s, _mm512_fmadd_pd(v, t, r[e]));
      m[e] = _mm512_fmadd_pd(v, s, _mm512_fnmadd_pd(u, t, m[e]));
      q[e] = _mm512_fmadd_pd(s, s, _mm512_fmadd_pd(t, t, q[e]));
    }
  }
  bw(r, m);
  bw(q, o);
  D er = _mm512_setzero_pd();
  D* p[4] = {r, m, q, o};
  for (int j = 0; j < 4; j++)
    for (int e = 0; e < H; e++) {
      I x = _mm512_cvtpd_epi64(p[j][e]);
      er = _mm512_max_pd(er, _mm512_abs_pd(p[j][e] - _mm512_cvtepi64_pd(x)));
      (j < 2 ? ryz : rzz)[e + H * (j & 1)] = _mm512_reduce_add_epi64(x);
    }
  return _mm512_reduce_max_pd(er);
}
