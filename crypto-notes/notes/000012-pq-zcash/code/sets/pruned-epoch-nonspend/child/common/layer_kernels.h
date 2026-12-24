// layer_kernels.h: kernels for layers.h (vector E arithmetic, weighted bit sums, Keccak on 8 states)
#pragma once
#include "field.h"
#include <sys/mman.h>
#ifdef _OPENMP
#include <omp.h>
#else
#define omp_get_thread_num() 0
#define omp_get_max_threads() 1
#endif
#define PF _Pragma("omp parallel for schedule(dynamic)")
#ifndef NRD
#define NRD 12 // rounds of TurboSHAKE's permutation, Keccak-p[1600,12]
#endif
#define U_ _Pragma("GCC unroll 32")
typedef u64 V8 __attribute__((vector_size(64), aligned(64)));
static const u64 RC[24] = {0x1,
                           0x8082,
                           0x800000000000808a,
                           0x8000000080008000,
                           0x808b,
                           0x80000001,
                           0x8000000080008081,
                           0x8000000000008009,
                           0x8a,
                           0x88,
                           0x80008009,
                           0x8000000a,
                           0x8000808b,
                           0x800000000000008b,
                           0x8000000000008089,
                           0x8000000000008003,
                           0x8000000000008002,
                           0x8000000000000080,
                           0x800a,
                           0x800000008000000a,
                           0x8000000080008081,
                           0x8000000000008080,
                           0x80000001,
                           0x8000000080008008};
static constexpr int RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
template <class T> AI void klin(const T *A, T *B) {
  T C[5];
  U_ for (int x = 0; x < 5; x++) C[x] = A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20];
  U_ for (int x = 0; x < 5; x++) {
    T c = C[(x + 1) % 5], D = C[(x + 4) % 5] ^ (c << 1 | c >> 63);
    U_ for (int y = 0; y < 5; y++) {
      T t = A[x + 5 * y] ^ D;
      int r = RHO[x + 5 * y];
      B[y + 5 * ((2 * x + 3 * y) % 5)] = r ? t << r | t >> 64 - r : t;
    }
  }
}
template <class T> AI void kchi(const T *B, T *A) {
  U_ for (int i = 0; i < 25; i++) A[i] = B[i] ^ (~B[i / 5 * 5 + (i + 1) % 5] & B[i / 5 * 5 + (i + 2) % 5]);
}
template <class T> static void kp(T *A, int n = NRD) {
  T B[25];
  for (int r = 0; r < n; r++) klin(A, B), kchi(B, A), A[0] ^= RC[24 - NRD + r];
} // first n rounds of Keccak-p[1600,NRD]
static void *big(size_t n) {
  n = n + 4095 & ~4095ul;
  void *p;
  if (posix_memalign(&p, n >> 21 ? 1 << 21 : 4096, n)) abort();
  if (n >> 21) madvise(p, n, 14);
  memset(p, 0, n);
  return p;
}
#ifdef PORT
enum { VW = 2 };
typedef u64 VV __attribute__((vector_size(16)));
#define CLM(a, b, i) (VV) _mm_clmulepi64_si128((__m128i)(a), (__m128i)(b), i)
#define UL(a, b) (VV) _mm_unpacklo_epi64((__m128i)(a), (__m128i)(b))
#define UH(a, b) (VV) _mm_unpackhi_epi64((__m128i)(a), (__m128i)(b))
#else
enum { VW = 8 };
typedef V8 VV;
#define CLM(a, b, i) (VV) _mm512_clmulepi64_epi128((__m512i)(a), (__m512i)(b), i)
#define UL(a, b) (VV) _mm512_unpacklo_epi64((__m512i)(a), (__m512i)(b))
#define UH(a, b) (VV) _mm512_unpackhi_epi64((__m512i)(a), (__m512i)(b))
#endif
struct EV {
  VV a[3];
};
enum { NV = 1600 / VW, LV = 64 / VW, GV = 8 / VW };
AI EV operator^(const EV &x, const EV &y) { return {{x.a[0] ^ y.a[0], x.a[1] ^ y.a[1], x.a[2] ^ y.a[2]}}; }
AI EV bc(E x) {
  EV r;
  U_ for (int i = 0; i < 3; i++) r.a[i] = VV{} + x.a[i];
  return r;
}
AI E get(const EV *t, long i) {
  const EV &q = t[i / VW];
  int j = i % VW;
  return E(q.a[0][j], q.a[1][j], q.a[2][j]);
}
AI void put(EV *t, long i, E x) { U_ for (int c = 0; c < 3; c++) t[i / VW].a[c][i % VW] = x.a[c]; }
struct AC {
  VV e[3], o[3];
}; // unreduced, even and odd lanes
#define K6(r, i)                                                                                                                           \
  {                                                                                                                                        \
    VV p0 = CLM(x.a[0], y.a[0], i), p1 = CLM(x.a[1], y.a[1], i), p2 = CLM(x.a[2], y.a[2], i), q1 = CLM(x1, y1, i), q2 = CLM(x2, y2, i),    \
       q3 = CLM(x3, y3, i) ^ p0;                                                                                                           \
    r[0] ^= q3 ^ p1 ^ p2;                                                                                                                  \
    r[1] ^= q3 ^ q1;                                                                                                                       \
    r[2] ^= q2 ^ p0 ^ p1;                                                                                                                  \
  }
AI void mac(AC &s, const EV &x, const EV &y) {
  VV x1 = x.a[0] ^ x.a[1], y1 = y.a[0] ^ y.a[1], x2 = x.a[0] ^ x.a[2], y2 = y.a[0] ^ y.a[2], x3 = x.a[1] ^ x.a[2], y3 = y.a[1] ^ y.a[2];
  K6(s.e, 0) K6(s.o, 0x11)
}
AI void macs(AC &s, const EV &x, const EV &y) {
  VV x1 = x.a[0] ^ x.a[1], y1 = y.a[0] ^ y.a[1], x2 = x.a[0] ^ x.a[2], y2 = y.a[0] ^ y.a[2], x3 = x.a[1] ^ x.a[2], y3 = y.a[1] ^ y.a[2];
  K6(s.e, 0) K6(s.e, 0x11)
} // for full sums
AI EV red(const AC &s) {
  EV r;
  U_ for (int c = 0; c < 3; c++) {
    VV l = UL(s.e[c], s.o[c]), h = UH(s.e[c], s.o[c]);
    h ^= h >> 63 ^ h >> 61 ^ h >> 60;
    r.a[c] = l ^ h ^ h << 1 ^ h << 3 ^ h << 4;
  }
  return r;
}
AI E hs(const AC &s) {
  EV r = red(s);
  E o;
  for (int j = 0; j < VW; j++) o += get(&r, j);
  return o;
}
AI EV vmul(const EV &x, const EV &y) {
  AC s = {};
  mac(s, x, y);
  return red(s);
}
// sum_x U_x d_(x+1) d_(x+2) of d = a + b (b may be 0), rows in ym
template <int tw> static E quad_(const EV *U, const EV *a, const EV *b, int ym) {
  AC s = {};
  for (int y = 0; y < 5; y++)
    if (ym >> y & 1)
      for (int j = 5 * y * LV; j < 5 * y * LV + LV; j++) {
        auto d = [&](int x) { return tw ? a[j + x * LV] ^ b[j + x * LV] : a[j + x * LV]; };
        EV d0 = d(0), d2 = d(2), d4 = d(4);
        {
          AC q = {};
          mac(q, U[j], d2);
          mac(q, U[j + 4 * LV], d0);
          macs(s, red(q), d(1));
        }
        {
          AC q = {};
          mac(q, U[j + LV], d2);
          mac(q, U[j + 2 * LV], d4);
          macs(s, red(q), d(3));
        }
        macs(s, vmul(U[j + 3 * LV], d0), d4);
      }
  return hs(s);
}
static E quad(const EV *U, const EV *a, const EV *b, int ym) { return b ? quad_<1>(U, a, b, ym) : quad_<0>(U, a, b, ym); }
AI EV ia0(const EV &x) { return {{x.a[1] ^ x.a[2], x.a[0] ^ x.a[1], x.a[0] ^ x.a[1] ^ x.a[2]}}; }
AI EV ia1(const EV &x) { return {{x.a[0] ^ x.a[1], x.a[2], x.a[0]}}; } // times 1/(1+Y), 1/Y
static void vfold(EV *a, const EV *b, E x) {
  EV X = bc(x);
  for (int j = 0; j < NV; j++) a[j] = a[j] ^ vmul(a[j] ^ b[j], X);
}
static void vscale(EV *a, E x) {
  EV X = bc(x);
  for (int j = 0; j < NV; j++) a[j] = vmul(a[j], X);
}
template <int n> AI void ext(V8 *o, const V8 *x) {
  if constexpr (n == 0) *o = *x;
  else {
    constexpr int s = n == 1 ? 1 : n == 2 ? 3 : n == 3 ? 9 : 27;
    ext<n - 1>(o, x);
    ext<n - 1>(o + s, x + (1 << n - 1));
    for (int i = 0; i < s; i++) o[2 * s + i] = o[i] ^ o[s + i];
  }
}
#ifndef PORT
#define AF(x, m) (V8) _mm512_gf2p8affine_epi64_epi8((__m512i)(x), (__m512i)(m), 0)
AI V8 PB(V8 x) {
  const V8 p = V8{0, 1, 2, 3, 4, 5, 6, 7} * 0x0101010101010101 + 0x3830282018100800;
  return (V8)_mm512_permutexvar_epi8((__m512i)p, (__m512i)x);
}
#define X3(a, b, c) (V8) _mm512_ternarylogic_epi64((__m512i)(a), (__m512i)(b), (__m512i)(c), 0x96)
#define SH(a, b, i) (V8) _mm512_shuffle_i64x2((__m512i)(a), (__m512i)(b), i)
AI void t8(V8 *r) {
  V8 t[8], u[8];
  U_ for (int i = 0; i < 8; i += 2) t[i] = UL(r[i], r[i + 1]), t[i + 1] = UH(r[i], r[i + 1]);
  U_ for (int i = 0; i < 4; i++) {
    int a = i % 2 + i / 2 * 4;
    u[a] = SH(t[a], t[a + 2], 0x88);
    u[a + 2] = SH(t[a], t[a + 2], 0xdd);
  }
  U_ for (int i = 0; i < 4; i++) r[i] = SH(u[i], u[i + 4], 0x88), r[i + 4] = SH(u[i], u[i + 4], 0xdd);
}
static const V8 IDT = V8{} + 0x8040201008040201, IDR = V8{} + 0x0102040810204080;
AI void mk8(V8 *o, const E *w, int rv) {
  for (int c = 0; c < 3; c++) {
    V8 q;
    U_ for (int m = 0; m < 8; m++) q[m] = w[rv ? 7 - m : m].a[c];
    o[c] = AF(IDR, PB(q));
  }
} // qword i of o[c]: matrix of output byte 8c+i
struct WS {
  V8 *M = 0;
  int cap = 0;
  void mk(int k, const E *w) {
    V8 q[3][8], t[3];
    for (int j = 0; j < 8; j++) {
      mk8(t, w + 8 * j, 1);
      for (int c = 0; c < 3; c++) q[c][j] = t[c];
    }
    for (int c = 0; c < 3; c++) t8(q[c]);
    memcpy(M + 24 * k, q, 1536);
  }
  void need(int n) {
    if (n > cap) M = (V8 *)big(1536l * (cap = n));
  }
  // o[i*GV..] (8 items) = sum_k weighted bits of x[i*nk+k], i<n
  void run(EV *o, const V8 *x, int n, int nk, int ne) {
    for (int g = 0; g < n; g += 3) {
      const V8 *p = x + (long)g * nk, *q = p + (g + 1 < n ? nk : 0), *r = p + (g + 2 < n ? 2 * nk : 0);
      for (int h = 0; h < 3; h++) {
        V8 a[8] = {}, b[8] = {}, c[8] = {};
        const V8 *m = M + 8 * h;
        int k = 0;
        for (; k + 1 < nk; k += 2, m += 48) {
          V8 u = p[k], v = q[k], w = r[k], u1 = p[k + 1], v1 = q[k + 1], w1 = r[k + 1];
          U_ for (int i = 0; i < 8; i++) {
            a[i] = X3(a[i], AF(u, m[i]), AF(u1, m[24 + i]));
            b[i] = X3(b[i], AF(v, m[i]), AF(v1, m[24 + i]));
            c[i] = X3(c[i], AF(w, m[i]), AF(w1, m[24 + i]));
          }
        }
        if (k < nk) {
          V8 u = p[k], v = q[k], w = r[k];
          U_ for (int i = 0; i < 8; i++) {
            V8 y = m[i];
            a[i] ^= AF(u, y);
            b[i] ^= AF(v, y);
            c[i] ^= AF(w, y);
          }
        }
#define FIN(A, j)                                                                                                                          \
  if (g + j < n) {                                                                                                                         \
    t8(A);                                                                                                                                 \
    o[g + j].a[h] = PB(A[0] ^ A[1] ^ A[2] ^ A[3] ^ A[4] ^ A[5] ^ A[6] ^ A[7]);                                                             \
  }
        FIN(a, 0) FIN(b, 1) FIN(c, 2)
      }
    }
  }
};
struct FD {
  V8 M[48];
  int n;
  void mk(const E *w, int n_) {
    n = n_;
    for (int a = 0; a < n / 8; a++) mk8(M + 3 * a, w + 8 * a, 0);
  } // o[e][lane k] = fold of x[i]^x2[i*s2], i<n
  void run(EV **o, int k, const V8 *x, const V8 *x2, int s2, int ne) const {
    V8 y[8][16];
    int na = n / 8;
    for (int a = 0; a < na; a++) {
      V8 t[8];
      U_ for (int i = 0; i < 8; i++) t[i] = x[8 * a + i] ^ x2[(8 * a + i) * s2];
      t8(t);
      U_ for (int b = 0; b < 8; b++) y[b][a] = AF(IDT, PB(t[b]));
    }
    for (int b = 0; b < 8; b++) {
      V8 c[24] = {};
      for (int a = 0; a < na; a += 2) {
        V8 u = y[b][a], v = y[b][a + 1];
        const u64 *m = (u64 *)(M + 3 * a);
        U_ for (int i = 0; i < 24; i++) c[i] = X3(c[i], AF(u, V8{} + m[i]), AF(v, V8{} + m[24 + i]));
      }
      U_ for (int h = 0; h < 3; h++) {
        t8(c + 8 * h);
        U_ for (int e = 0; e < 8; e++) o[e][8 * k + b].a[h] = PB(c[8 * h + e]);
      }
    }
  }
};
// out[z] += sum_i w[i] bit z of x[i*st], i<n (n multiple of 8)
struct WA {
  V8 *M = 0;
  long cap = 0, n;
  void mk(const E *w, long n_) {
    if ((n = n_) > cap) M = (V8 *)big(24 * (cap = n));
    for (long a = 0; a < n / 8; a++) mk8(M + 3 * a, w + 8 * a, 0);
  }
  void run(const u64 *x, long st, E *out) {
    V8 c[24] = {}, ix = V8{0, 1, 2, 3, 4, 5, 6, 7} * st;
    for (long a = 0; a < n / 8; a++) {
      V8 u = st == 1 ? (V8)_mm512_loadu_si512(x + 8 * a) : (V8)_mm512_i64gather_epi64((__m512i)ix, x + 8 * a * st, 8);
      u = AF(IDT, PB(u));
      const u64 *m = (u64 *)(M + 3 * a);
      U_ for (int i = 0; i < 24; i++) c[i] ^= AF(u, V8{} + m[i]);
    }
    for (int h = 0; h < 3; h++) {
      t8(c + 8 * h);
      for (int j = 0; j < 8; j++) {
        V8 q = PB(c[8 * h + j]);
        for (int t = 0; t < 8; t++) out[8 * j + t].a[h] ^= q[t];
      }
    }
  }
};
#else
AI V8 PB(V8 x) { return x; }
typedef u64 V4 __attribute__((vector_size(32), aligned(8)));
AI void mkt(u64 *t, const E *w, int n = 8) {
  t[0] = t[1] = t[2] = 0;
  for (int k = 0; k < n; k++) {
    V4 q = {w[k].a[0], w[k].a[1], w[k].a[2], 0};
    for (int i = 0; i < 1 << k; i++) *(V4 *)(t + 4 * (i + (1 << k))) = *(V4 *)(t + 4 * i) ^ q;
  }
} // 32 B entries
AI EV sa(const V4 *a) {
  const VV *p = (VV *)a;
  return {{UL(p[0], p[2]), UH(p[0], p[2]), UL(p[1], p[3])}};
}
#define LK(t, b) *(const V4 *)((t) + 4 * (b))
struct WS {
  u64 *M = 0;
  int cap = 0;
  void mk(int k, const E *w) {
    for (int j = 0; j < 8; j++) mkt(M + 1032 * (8 * k + j), w + 8 * j);
  }
  void need(int n) {
    if (n > cap) M = (u64 *)big(8 * 1032 * 8l * (cap = n));
  }
  void run(EV *o, const V8 *x, int n, int nk, int ne) {
    alignas(64) V4 ac[8 * 243];
    memset(ac, 0, 256 * n);
    for (int k = 0; k < 2 * nk; k++) {
      const u64 *t = M + 1032 * 4 * k;
      const u8 *p = (u8 *)(x + k / 2) + 4 * (k & 1);
      V4 *a = ac;
      for (int g = 0; g < n; g++, p += 64l * nk, a += 8)
        for (int e = 0; e < ne; e++) {
          u32 q = *(u32 *)(p + 8 * e);
          a[e] ^= LK(t, q & 255) ^ LK(t + 1032, q >> 8 & 255) ^ LK(t + 2064, q >> 16 & 255) ^ LK(t + 3096, q >> 24);
        }
    }
    for (int g = 0; g < 4 * n; g++) o[g] = sa(ac + 2 * g);
  }
};
template <class T> AI void tr64(T *rows) {
  static const u64 clear[6] = {~0ULL / 3, ~0ULL / 5, ~0ULL / 17, ~0ULL / 257, ~0ULL / 65537, ~0ULL >> 32};
  U_ for (int pass = 5; pass >= 0; pass--) for (int p = 0, h = 1 << pass; p < 32; p++) {
    T *lo = rows + p + (p & -h), d = (lo[0] >> h ^ lo[h]) & clear[pass];
    lo[0] ^= d << h;
    lo[h] ^= d;
  }
}
struct FD {
  alignas(64) u64 M[1032 * 16];
  int n;
  void mk(const E *w, int n_) {
    n = n_;
    for (int a = 0; a < n / 8; a++) mkt(M + 1032 * a, w + 8 * a);
  }
  void run(EV **o, int k, const V8 *x, const V8 *x2, int s2, int ne) const {
    alignas(64) V4 ac[512];
    for (int p = 0; p < n; p += 64) {
      V4 y[2][64];
      for (int h = 0; h < ne; h += 4) {
        for (int i = 0; i < 64; i++)
          y[h / 4][i] = p + i < n ? *(V4 *)((u64 *)(x + p + i) + h) ^ *(V4 *)((u64 *)(x2 + (p + i) * s2) + h) : V4{};
        tr64(y[h / 4]);
      }
      for (int j = 0; j < 2 && p + 32 * j < n; j++) {
        const u64 *t = M + 1032 * (p / 8 + 4 * j);
        for (int e = 0; e < ne; e++)
          for (int i = 0; i < 64; i++) {
            u32 q = ((u32 *)&y[e / 4][i])[2 * (e & 3) + j];
            V4 a = LK(t, q & 255) ^ LK(t + 1032, q >> 8 & 255) ^ LK(t + 2064, q >> 16 & 255) ^ LK(t + 3096, q >> 24);
            ac[64 * e + i] = p + j ? ac[64 * e + i] ^ a : a;
          }
      }
    }
    for (int e = 0; e < ne; e++)
      for (int i = 0; i < 32; i++) o[e][32 * k + i] = sa(ac + 64 * e + 2 * i);
  }
};
struct WA {
  u64 *M = 0;
  long cap = 0, n;
  void mk(const E *w, long n_) {
    if ((n = n_) > cap) M = (u64 *)big(8 * 16 * (cap = n) + 4096);
    for (long a = 0; a < n / 4; a++) mkt(M + 64 * a, w + 4 * a, 4);
  }
  void run(const u64 *x, long st, E *out) {
    for (long a = 0; a < n; a += 64) {
      u64 y[64] = {};
      int m = std::min(64l, n - a);
      for (int i = 0; i < m; i++) y[i] = x[(a + i) * st];
      tr64(y);
      const u64 *t = M + 16 * a;
      for (int z = 0; z < 64; z++) {
        V4 s = {};
        u64 b = y[z];
        for (int j = 0; j < m / 4; j++, b >>= 4) s ^= LK(t + 64 * j, b & 15);
        out[z] += E(s[0], s[1], s[2]);
      }
    }
  }
};
#endif
// out[i] = sum_k sum_z w[64k+z] bit z of x[i*si+k*sk], i<n (n multiple of 8), k<nk
static void wsum(const u64 *x, long si, long sk, long n, int nk, const E *w, E *out) {
  static WS s;
  static V8 *b;
  static int cb;
  static EV *o = (EV *)big(192 * 64);
  s.need(nk);
  if (nk > cb) b = (V8 *)big(64l * 48 * (cb = nk));
  for (int k = 0; k < nk; k++) s.mk(k, w + 64 * k);
  for (long a = 0; a < n; a += 384) {
    int m = std::min(384l, n - a) / 8;
    for (int g = 0; g < m; g++)
      for (int k = 0; k < nk; k++) {
        V8 q;
        for (int e = 0; e < 8; e++) q[e] = x[(a + 8 * g + e) * si + k * sk];
        b[g * nk + k] = PB(q);
      }
    s.run(o, b, m, nk, 8);
    for (int i = 0; i < 8 * m; i++) out[a + i] = get(o, i);
  }
}
