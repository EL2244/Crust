// portable.h: portable back end (no GFNI; vectors of VW words and carry-less multiply)
// L = F2[x]/(x^64+x^4+x^3+x+1), K = L[y]/(y^2+xy+1); a lane is 64 elements (+VW copies for rotated reads); round 1
// evaluates in L, one point per orbit of size 8
#pragma once
#include "field.h"
#include "pool.h"
#include <algorithm>
namespace {
typedef u64 X __attribute__((vector_size(16)));
typedef X XU __attribute__((aligned(8), may_alias));
#define CM(a, b, i) ((X)_mm_clmulepi64_si128((__m128i)(a), (__m128i)(b), i))
#define ZL(a, b) __builtin_shufflevector(a, b, 0, 2)
#define ZH(a, b) __builtin_shufflevector(a, b, 1, 3)
#define LD(p) (*(const XU *)(p))
AI X red(X l, X h) {
  X t = h ^ (h >> 1);
  h ^= (t ^ (t >> 3)) >> 60;
  t = h ^ (h << 1);
  return l ^ t ^ (t << 3);
}
AI X mul2(X a, X b) {
  X p = CM(a, b, 0), q = CM(a, b, 0x11);
  return red(ZL(p, q), ZH(p, q));
}
AI u64 lmul(u64 a, u64 b) { return mul2(X{a}, X{b})[0]; }
static u128 L2P[128], P2L[128], L2b[16][256], P2b[16][256];
static u64 CL[64], EB[256], SM[64];
static int pdeg(const u128 *a, int n) {
  while (n >= 0 && !a[n]) n--;
  return n;
}
static void pmod(u128 *a, int n, const u128 *g, int d) {
  u128 i = kinv(g[d]);
  for (; n >= d; n--)
    if (a[n]) {
      u128 c = kmul(a[n], i);
      for (int k = 0; k <= d; k++) a[n - d + k] ^= kmul(c, g[k]);
    }
}
static void port_init() {
  static int done;
  if (done) return;
  done = 1;
  u128 g[65] = {1, 1, 0, 1, 1};
  g[64] = 1;
  int d = 64; // a root of the modulus of L by trace splitting
  for (int b = 0; d > 1; b++) {
    u128 h[130] = {0, CAN[63 - b]}, s[130] = {}, a[65];
    for (int i = 0; i < 64; i++) {
      for (int k = 0; k < d; k++) s[k] ^= h[k];
      for (int k = d - 1; k >= 0; k--) h[2 * k + 1] = 0, h[2 * k] = kmul(h[k], h[k]);
      pmod(h, 2 * d - 2, g, d);
    }
    memcpy(a, g, sizeof a);
    u128 *p = a, *q = s;
    int dp = d, dq = pdeg(s, d - 1);
    while (dq >= 0) {
      pmod(p, dp, q, dq);
      dp = dq;
      dq = pdeg(p, dq - 1);
      std::swap(p, q);
    }
    if (dp > 0 && dp < d) memcpy(g, p, 16 * (dp + 1)), d = dp;
  }
  u128 th = kmul(g[0], kinv(g[1])), y = kmul(th, as_root(kinv(kmul(th, th))));
  L2P[0] = 1;
  for (int i = 1; i < 64; i++) L2P[i] = kmul(L2P[i - 1], th);
  for (int i = 0; i < 64; i++) L2P[64 + i] = kmul(L2P[i], y);
  minv128(L2P, P2L);
  for (int i = 0; i < 16; i++)
    for (int a = 0; a < 256; a++) L2b[i][a] = lin(L2P + 8 * i, a), P2b[i][a] = lin(P2L + 8 * i, a);
  for (int i = 0; i < 64; i++) CL[i] = tb(P2b, CAN[i]);
  for (int a = 0; a < 256; a++) EB[a] = tb(P2b, t2p(a));
}
static u64 OL[8][256];
AI u64 oml(u64 a) {
  u64 r = OL[0][a & 255] ^ OL[1][a >> 8 & 255];
  for (int i = 2; a >>= i > 2 ? 8 : 16; i++) r ^= OL[i][a & 255];
  return r;
}
#ifndef VW
#define VW 2
#endif
#define LN (64 + VW)
typedef u64 Y __attribute__((vector_size(8 * VW)));
typedef Y YU __attribute__((aligned(8), may_alias));
#define LY(p) (*(YU *)(p))
#if VW == 2
#define YL ZL
#define YH ZH
#define TB(t, i) ((Y)_mm_shuffle_epi8((__m128i)(t), (__m128i)(i)))
#elif VW == 4
#define YL(a, b) __builtin_shufflevector(a, b, 0, 4, 2, 6)
#define YH(a, b) __builtin_shufflevector(a, b, 1, 5, 3, 7)
#define TB(t, i) ((Y)_mm256_shuffle_epi8((__m256i)(t), (__m256i)(i)))
#else
#define YL(a, b) __builtin_shufflevector(a, b, 0, 8, 2, 10, 4, 12, 6, 14)
#define YH(a, b) __builtin_shufflevector(a, b, 1, 9, 3, 11, 5, 13, 7, 15)
#define TB(t, i) ((Y)_mm512_shuffle_epi8((__m512i)(t), (__m512i)(i)))
#endif
alignas(64) static const u64 RT[8] = {0x415a776c2d361b00, 0x9982afb4f5eec3d8, 0x415a776c2d361b00, 0x9982afb4f5eec3d8,
                                      0x415a776c2d361b00, 0x9982afb4f5eec3d8, 0x415a776c2d361b00, 0x9982afb4f5eec3d8};
alignas(64) static u64 RU[8]; // RU[h>>60] = overflow of h*(x^4+x^3+x+1), reduced
AI Y ry(Y l, Y h, Y u) {
  Y t = h ^ (h << 1);
  return l ^ t ^ (t << 3) ^ TB(u, h >> 60);
}
#if VW == 2
#define CY CM
#elif defined(__VPCLMULQDQ__) && VW == 4
#define CY(a, b, i) ((Y)_mm256_clmulepi64_epi128((__m256i)(a), (__m256i)(b), i))
#elif defined(__VPCLMULQDQ__)
#define CY(a, b, i) ((Y)_mm512_clmulepi64_epi128((__m512i)(a), (__m512i)(b), i))
#endif
// without a wide multiply the products are staged in memory (even and odd positions apart) and reduced two chunks
// later; the state is updated in place
template <int P> struct alignas(64) ST {
  u64 b[2][5][2 * P - 1][64], p[4][5][2 * P - 1][16];
};
static u8 PP_[13][25];
template <int P> AI void fin2(Y p, Y q, Y r, Y t, Y a, Y b, Y x, Y y, u64 *o, Y u) {
  if (P == 2) {
    p ^= r;
    q ^= t;
    a ^= p ^ (r << 1);
    b ^= q ^ (t << 1);
    LY(o + LN) = ry(YL(a, b) ^ y, YH(a, b) ^ (YL(r, t) >> 63), u);
  }
  LY(o) = ry(YL(p, q) ^ x, YH(p, q), u);
}
template <int P> AI void prod(const u64 *s, u64 *p) {
  UN for (int f = 0; f < 2 * P - 1; f++) UN
    for (int z = 0; z < 8; z += 2) {
      X b[5];
      UN for (int i = 0; i < 5; i++)
        b[i] = *(X *)(s + 64 * (i * (2 * P - 1) + f) + z);
      UN for (int i = 0; i < 5; i++) {
        u64 *o = p + 16 * (i * (2 * P - 1) + f) + z;
        *(X *)o = CM(b[(i + 1) % 5], b[(i + 2) % 5], 0), *(X *)(o + 8) = CM(b[(i + 1) % 5], b[(i + 2) % 5], 0x11);
      }
    }
}
template <int P> AI void post(const u64 *s, const u64 *p, u64 *const *o, int z, Y u) {
  constexpr int F = 2 * P - 1;
  UN for (int w = 0; w < 8; w += VW) UN
    for (int i = 0; i < 5; i++) {
      const u64 *m = p + 16 * F * i + w, *a = s + 64 * F * i + w, *c = s + 64 * F * ((i + 2) % 5) + w;
      fin2<P>(LY(m), LY(m + 8), LY(m + 16), LY(m + 24), LY(m + 32), LY(m + 40), LY(a) ^ LY(c), LY(a + 64) ^ LY(c + 64),
              o[i] + z + w, u);
    }
}
template <int P> NI void parity(u64 *RS A, const u8 *ps, u64 rc, u64 *RS D) {
  alignas(64) u64 C[5][64 + 8];
  for (; rc; rc &= rc - 1) A[__builtin_ctzll(rc)] ^= 1;
  for (int i = 0; i < 25 * P; i++) LY(A + i * LN + 64) = LY(A + i * LN);
  for (int e = 0; e < P; e++, A += LN) {
    for (int x = 0; x < 5; x++) {
      const u64 *a[5];
      UN for (int y = 0; y < 5; y++)
        a[y] = A + P * LN * ps[x + 5 * y];
      for (int z = 0; z < 64; z += VW)
        LY(C[x] + 8 + z) = LY(a[0] + z) ^ LY(a[1] + z) ^ LY(a[2] + z) ^ LY(a[3] + z) ^ LY(a[4] + z);
      C[x][7] = C[x][71];
    }
    for (int x = 0; x < 5; x++) {
      u64 *d = D + (P * x + e) * LN;
      for (int z = 0; z < 64; z += VW) LY(d + z) = LY(C[(x + 4) % 5] + 8 + z) ^ LY(C[(x + 1) % 5] + 7 + z);
      LY(d + 64) = LY(d);
    }
  }
}
template <int P> AI void linl(const u64 *a, const u64 *D, int i, u64 *o, int sum) {
  int q = SRCT[i], r = 64 - RHO[q];
  const u64 *d = D + P * (q % 5) * LN;
  UN for (int z = 0; z < 64; z += VW) {
    int w = (z + r) & 63;
    Y x = LY(a + w) ^ LY(d + w);
    LY(o + z) = x;
    if (P == 2) {
      Y y = LY(a + LN + w) ^ LY(d + LN + w);
      LY(o + 64 + z) = y;
      if (sum) LY(o + 128 + z) = x ^ y;
    }
  }
}
// in: lanes already in place (stride 64); else read from A; po = slots of the result
template <int P> AI void fetch(const u64 *in, u64 *A, const u64 *D, const u8 *po, int i, u64 *b) {
  if (!in) return linl<P>(A + P * LN * po[i], D, i, b, 1);
  const u64 *x = in + P * 64 * i;
  UN for (int z = 0; z < 64; z += VW) {
    Y t = LY(x + z);
    LY(b + z) = t;
    if (P == 2) {
      Y w = LY(x + 64 + z);
      LY(b + 64 + z) = w;
      LY(b + 128 + z) = t ^ w;
    }
  }
}
template <int P> NI void layer(const u64 *in, u64 *A, const u64 *D, const u8 *po, ST<P> &s) {
  const Y u = LY(RU);
  u64 *o[25];
  for (int i = 0; i < 25; i++) o[i] = A + P * LN * po[i];
  for (int i = 0; i < 5; i++) fetch<P>(in, A, D, po, i, s.b[0][i][0]);
  for (int c = 0; c < 42; c++) {
    int e = c - 2;
    if (c < 40) prod<P>(s.b[c >> 3 & 1][0][0] + 8 * (c & 7), s.p[c & 3][0][0]);
    if (e < 0) continue;
    post<P>(s.b[e >> 3 & 1][0][0] + 8 * (e & 7), s.p[e & 3][0][0], o + 5 * (e >> 3), 8 * (e & 7), u);
    if ((e & 7) < 5 && e < 32) fetch<P>(in, A, D, po, 5 * (e >> 3) + 5 + (e & 7), s.b[~e >> 3 & 1][e & 7][0]);
  }
}
#ifdef CY
template <int P, int R> NI void layerd(const u64 *RS A, const u64 *RS D, u64 *RS O) {
  const Y u = LY(RU);
  for (int y = 0; y < 25; y += 5, O += 5 * P * LN) {
    const u64 *a[5], *d[5];
    int r[5];
    UN for (int i = 0; i < 5; i++) {
      int q = SRCT[y + i];
      a[i] = R ? A + P * LN * q : A + P * 64 * (y + i);
      d[i] = D + P * LN * (q % 5);
      r[i] = 64 - RHO[q];
    }
    for (int z = 0; z < 64; z += VW) {
      Y x[5], h[5], s[5];
      UN for (int i = 0; i < 5; i++) {
        int w = (z + r[i]) & 63;
        x[i] = R ? LY(a[i] + w) ^ LY(d[i] + w) : LY(a[i] + z);
        if (P == 2) h[i] = R ? LY(a[i] + LN + w) ^ LY(d[i] + LN + w) : LY(a[i] + 64 + z), s[i] = x[i] ^ h[i];
      }
      UN for (int i = 0; i < 5; i++) {
        const int j = (i + 1) % 5, v = (i + 2) % 5;
        if (P == 1)
          fin2<1>(CY(x[j], x[v], 0), CY(x[j], x[v], 0x11), u, u, u, u, x[i] ^ x[v], u, O + i * LN + z, u);
        else
          fin2<2>(CY(x[j], x[v], 0), CY(x[j], x[v], 0x11), CY(h[j], h[v], 0), CY(h[j], h[v], 0x11), CY(s[j], s[v], 0),
                  CY(s[j], s[v], 0x11), x[i] ^ x[v], h[i] ^ h[v], O + 2 * i * LN + z, u);
      }
    }
  }
}
#endif
struct alignas(64) TP {
  u64 A[50 * LN], A2[50 * LN], D[10 * LN], f[40 * 64], g[64], T[16][256];
  ST<2> s;
  u64 *blk;
};
template <int P> static const u8 *layers(const u64 *in, TP &K, int j0, int j1) {
#ifdef CY
  u64 *a = (j1 - j0) & 1 ? K.A : K.A2, *b = (j1 - j0) & 1 ? K.A2 : K.A;
  layerd<P, 0>(in, 0, a);
  for (int j = j0;; std::swap(a, b)) {
    parity<P>(a, PP_[0], RC24[12 + j], K.D);
    if (++j == j1) return PP_[1];
    layerd<P, 1>(a, K.D, b);
  }
#endif
  for (int j = j0; j < j1; j++, in = 0)
    layer<P>(in, K.A, K.D, PP_[j - j0], (ST<P> &)K.s), parity<P>(K.A, PP_[j - j0], RC24[12 + j], K.D);
  return PP_[j1 - j0];
}
template <int P> static void place(const u8 *ps, TP &K, u64 *o, int n) {
  for (int i = 0; i < n; i++) linl<P>(K.A + P * LN * ps[i], K.D, i, o + 64 * P * i, 0);
}
// c rows of n elements at stride s (c n <= 512): M=0 a+=tb; 1 then b+=a; 2 first b+=a
template <int M> NI void bfl(u64 *a, u64 *b, long s, int c, int n, u64 t) {
  const Y u = LY(RU);
  if (s == n) n *= c, c = 1;
#ifdef CY
  Y T = t - Y{};
  for (; c; c--, a += s, b += s)
    for (int i = 0; i < n; i += VW) {
      Y x = LY(a + i), y = LY(b + i);
      if (M == 2) y ^= x;
      Y f = CY(y, T, 0), g = CY(y, T, 1);
      x = ry(YL(f, g) ^ x, YH(f, g), u);
      if (M == 1) y ^= x;
      LY(a + i) = x;
      if (M) LY(b + i) = y;
    }
#else
  alignas(64) u64 p[2][512];
  X T = {t, t};
  if (M == 2 || t < 2)
    for (int r = 0; r < c; r++)
      for (long i = r * s; i < r * s + n; i += VW) {
        Y x = LY(a + i), y = LY(b + i);
        if (M == 2) y ^= x;
        if (t == 1) x ^= y;
        if (M == 1) y ^= x;
        LY(a + i) = x;
        if (M) LY(b + i) = y;
      }
  if (t < 2) return;
  for (int r = 0, e = 0; r < c; r++)
    for (long i = r * s; i < r * s + n; i += 8) UN
      for (int w = 0; w < 8; w += 2, e += 2) {
        X y = LD(b + i + w);
        *(X *)(p[0] + e) = CM(y, T, 0);
        *(X *)(p[1] + e) = CM(y, T, 1);
      }
  for (int r = 0, e = 0; r < c; r++)
    for (long i = r * s; i < r * s + n; i += VW, e += VW) {
      Y f = LY(p[0] + e), g = LY(p[1] + e), x = ry(YL(f, g) ^ LY(a + i), YH(f, g), u);
      LY(a + i) = x;
      if (M == 1) LY(b + i) ^= x;
    }
#endif
}
#ifdef CY
AI Y cmul(Y y, Y t, Y x, Y u) {
  Y f = CY(y, t, 0), g = CY(y, t, 1);
  return ry(YL(f, g) ^ x, YH(f, g), u);
}
template <int INV> NI void r4(u64 *a, long h, long s, int c, int n, u64 t2, u64 t0) {
  const Y u = LY(RU), T = t2 - Y{}, U = t0 - Y{}, W = (t0 ^ CL[1]) - Y{};
  if (s == n) n *= c, c = 1;
  for (; c; c--, a += s)
    for (u64 *p = a; p < a + n; p += VW) {
      Y x = LY(p), y = LY(p + h), z = LY(p + 2 * h), w = LY(p + 3 * h);
      if (INV) {
        y ^= x;
        w ^= z;
        Y f = CY(y, U, 0), g = CY(y, U, 1), f2 = f ^ CY(w, W, 0), g2 = g ^ CY(w, W, 1);
        z = ry(YL(f2, g2) ^ z ^ x, YH(f2, g2), u);
        w ^= y;
        f ^= CY(z, T, 0);
        g ^= CY(z, T, 1);
        x = ry(YL(f, g) ^ x, YH(f, g), u);
        y = cmul(w, T, y, u);
      } else {
        Y f = CY(z, T, 0), g = CY(z, T, 1);
        y = cmul(w, T, y, u);
        w ^= y;
        z ^= x;
        Y f2 = f ^ CY(w, W, 0), g2 = g ^ CY(w, W, 1);
        f ^= CY(y, U, 0);
        g ^= CY(y, U, 1);
        x = ry(YL(f, g) ^ x, YH(f, g), u);
        z = ry(YL(f2, g2) ^ z, YH(f2, g2), u);
        y ^= x;
        w ^= z;
      }
      LY(p) = x;
      LY(p + h) = y;
      LY(p + 2 * h) = z;
      LY(p + 3 * h) = w;
    }
}
#endif
// the lowest k layers of 2^k contiguous rows of n elements (n 2^k <= 1024), one sweep a layer
template <int INV> NI void low(u64 *a, int n, int k, u64 q) {
  const Y u = LY(RU);
  alignas(64) u64 p[2][512];
  for (int j = 0; j < k; j++) {
    int l = INV ? j : k - 1 - j, h = n << l, nb = 1 << (k - 1 - l);
    u64 t0 = oml(q >> l);
    for (int b = 0; b < nb; b++) {
      u64 *y = a + 2 * h * b + h, *o = p[0] + h * b;
      X T = {t0 ^ SM[b]};
      for (int i = 0; i < h; i += 8) {
        if (INV) UN
          for (int w = 0; w < 8; w += VW) LY(y + i + w) ^= LY(y - h + i + w);
        UN for (int w = 0; w < 8; w += 2) {
          X v = LD(y + i + w);
          *(X *)(o + i + w) = CM(v, T, 0);
          *(X *)(o + 512 + i + w) = CM(v, T, 1);
        }
      }
    }
    for (int e = 0; e < h * nb; e += VW) {
      u64 *x = a + e + (e & -h);
      Y f = LY(p[0] + e), g = LY(p[1] + e), v = ry(YL(f, g) ^ LY(x), YH(f, g), u);
      LY(x) = v;
      if (!INV) LY(x + h) ^= v;
    }
  }
}
AI void axpy(u64 *a, const u64 *b, int n, u64 t) {
  if (t) bfl<0>(a, (u64 *)b, 0, 1, n, t);
}
template <int INV> static void lfft(u64 *a, long s, int n, int k, u64 q, u64 hi = ~0ULL) {
  if (!k || q >= hi) return;
#ifdef CY
  if (~k & 1) {
    int m = k - 2;
    long h = s << m;
    if (INV && m)
      for (int r = 0; r < 4; r++) lfft<1>(a + r * h, s, n, m, q + ((u64)r << m));
    r4<INV>(a, h, s, 1 << m, n, oml(q >> m >> 1), oml(q >> m));
    if (!INV && m)
      for (int r = 0; r < 4; r++) lfft<0>(a + r * h, s, n, m, q + ((u64)r << m), hi);
    return;
  }
#else
  if (s == n && n << k <= 1024) return low<INV>(a, n, k, q);
#endif
  int m = k - 1, c = std::min(512 / n, 1 << m);
  long h = s << m;
  if (INV) lfft<1>(a, s, n, m, q), lfft<1>(a + h, s, n, m, q + (1 << m));
  u64 t = oml(q >> m);
  for (long i = 0; i < h; i += c * s) bfl<1 + INV>(a + i, a + h + i, s, c, n, t);
  if (!INV) lfft<0>(a, s, n, m, q, hi), lfft<0>(a + h, s, n, m, q + (1 << m), hi);
}
static void litft(u64 *a, long s, int c, int k, u64 q, int n) {
  if (!n) return;
  if (n == 1 << k) return lfft<1>(a, s, c, k, q);
  int h = 1 << (k - 1);
  u64 t = oml(q >> (k - 1)), *b = a + h * s;
  if (n >= h) {
    lfft<1>(a, s, c, k - 1, q);
    for (int i = n - h; i < h; i++) axpy(b + i * s, a + i * s, c, 1);
    litft(b, s, c, k - 1, q + h, n - h);
    for (int i = 0; i < h; i++) axpy(b + i * s, a + i * s, c, 1), axpy(a + i * s, b + i * s, c, t);
  } else {
    for (int i = n; i < h; i++) axpy(a + i * s, b + i * s, c, t);
    litft(a, s, c, k - 1, q, n);
    for (int i = 0; i < h; i++) axpy(a + i * s, b + i * s, c, t);
  }
}
AI u128 dot(const u64 *g, const X *w, int n) {
  X l = {}, h = {};
  for (int i = 0; i < n; i += 2) {
    X x = LD(g + i);
    l ^= CM(x, w[i], 0) ^ CM(x, w[i + 1], 1);
    h ^= CM(x, w[i], 0x10) ^ CM(x, w[i + 1], 0x11);
  }
  return (u128)red(ZL(l, h), ZH(l, h));
}
struct PT {
  int nl, mb, dom, nq, R, k, M, T, j2;
  Pool *pl;
  TP *tp;
  u128 *IM, *AC = 0;
  u64 *S = 0, *B = 0;
  size_t sS = 0, sB = 0;
  X cb[4], ty[2][16];
  u64 phi(u64 a, int i) {
    while (i--) a ^= a >> 8;
    return a;
  }
  PT(int nl_, int mb_, int dom_, int nq_, int R_, Pool *p)
      : nl(nl_), mb(mb_), dom(dom_), nq(nq_), R(R_), T(p->T), pl(p) {
    port_init();
    for (int i = 0; i < 64; i++)
      for (int a = 0; a < 1 << (i & 7); a++) OL[i >> 3][(1 << (i & 7)) + a] = OL[i >> 3][a] ^ CL[i];
    for (int i = 0; i < 64; i++) SM[i] = oml(2 * i);
    for (int r = 0; r < 13; r++)
      for (int i = 0; i < 25; i++) PP_[r][i] = r ? PP_[r - 1][SRCT[i]] : i;
    for (int i = 0; i < 64; i++) {
      int h = i & 15;
      ((u8 *)RU)[i] = ((u8 *)RT)[h ^ h >> 1 ^ h >> 3];
    }
    tp = (TP *)big(sizeof(TP) * T);
    for (int i = 0; i < T; i++) tp[i].blk = (u64 *)big(2 << 20);
    k = 0;
    while ((1 << k) < R) k++;
    M = (R + 7) / 8;
    int n = 8 * M;
    j2 = nl - 4;
    for (int l = 0; l < 4; l++) cb[l] = X{(u64)tb(P2b, EPS[64 * l]), (u64)tb(P2b, EPS[64 * l + 1])};
    for (int u = 0; u < 16; u++) ty[0][u] = (X)tb(P2b, EPS[2 * u]), ty[1][u] = (X)tb(P2b, kmul(EPS[2 * u], L2P[64]));
    u128 *a = (u128 *)big(32L * n * n);
    IM = (u128 *)big(16L * n * n);
    AC = (u128 *)big(128L * M << nl);
    for (int e = 0; e < n; e++) {
      u128 t = omega(phi(1ULL << 36 | e >> 3, e & 7)), *r = a + 2L * n * e;
      r[0] = 1;
      for (int b = 1; b < n; b *= 2, t ^= kmul(t, t))
        for (int i = 0; i < b && b + i < n; i++) r[b + i] = kmul(r[i], t);
      r[n + e] = 1;
    }
    for (int c = 0; c < n; c++) {
      int p = c;
      while (!a[2L * n * p + c]) p++;
      u128 *r = a + 2L * n * c;
      if (p != c)
        for (int i = 0; i < 2 * n; i++) r[i] ^= a[2L * n * p + i];
      u128 v = kinv(r[c]);
      for (int i = 0; i < 2 * n; i++) r[i] = kmul(r[i], v);
      for (int e = 0; e < n; e++) {
        u128 *s = a + 2L * n * e, w = s[c];
        if (e != c && w)
          for (int i = c; i < 2 * n; i++) s[i] ^= kmul(w, r[i]);
      }
    }
    for (int r = 0; r < n; r++) memcpy(IM + r * n, a + 2L * n * r + n, 16 * n);
  }
  template <class Z> void need(Z *&p, size_t &have, size_t n) {
    if (n > have) {
      if (p) munmap(p, have);
      p = (Z *)big(n);
      have = n;
    }
  }
  // g[u], u<32: sum over the four lanes of quad q and the parity of z
  void quad(const u64 *f, int ls, u64 *g) {
    for (int z = 0; z < 64; z += 4) {
      X p = {}, q = {};
      UN for (int l = 0; l < 4; l++) {
        X a = LD(f + l * ls + z), b = LD(f + l * ls + z + 2);
        p ^= CM(a, cb[l], 0) ^ CM(a, cb[l], 0x11);
        q ^= CM(b, cb[l], 0) ^ CM(b, cb[l], 0x11);
      }
      *(X *)(g + z / 2) = red(ZL(p, q), ZH(p, q));
    }
  }
  typedef X LM[8][32];
  long bsz(int n) { return 256L * n * M << nl; }
  u64 DEC[8][256];
  u8 inv[1 << 16];
  int sh = -1;
  u32 wexp(const u128 *w, LM *lam) {
    u32 qm = 0;
    for (int q = 0; q < nq; q++)
      if (w[2 * q] | w[2 * q + 1]) {
        qm |= 1 << q;
        for (int u = 0; u < 32; u++) {
          u128 t = kmul(w[2 * q + (u >> 4)], EPS[2 * (u & 15)]);
          lam[q][0][u] = (X)tb(P2b, t);
          for (int i = 15; i; i--) {
            for (int e = 0; e < 8; e++) t = kmul(t, t);
            if (i < 8) lam[q][i][u] = (X)tb(P2b, t);
          }
        }
      }
    return qm;
  }
  void tabs(u64 (*T)[256], int H, u64 q) {
    for (int h = 0; h < H; h++) {
      u64 m = 1;
      for (int i = 0; h >> i; i++)
        if (h >> i & 1) m = lmul(m, oml(q >> i));
      T[h][0] = 0;
      for (int i = 0; i < 8; i++) {
        u64 v = lmul(m, EB[1 << i]);
        for (int a = 0; a < 1 << i; a++) T[h][(1 << i) + a] = T[h][a] ^ v;
      }
    }
  }
  void p1(long G, const u8 *x, const u128 *w, u128 *p, u64 *po, int nqg, long Gp, const u64 *const *pb,
          const u128 *wp) {
    int J = 2 * nq, b = nl < 5 ? nl : 5, H = k > b ? 1 << (k - b) : 1, n = 8 * M,
        j = nl == 11 ? std::min(13 - k, 8) : 0;
    long D = 1L << nl, NP = M * D;
    u64 base = 1ULL << (36 + nl);
    static u8 c[128][1600];
    static LM lam[5];
    static u64 E2[128 * 1600], TT[4][256];
    if (sh < 0) {
      for (sh = 0;; sh++) {
        int ok = 1;
        for (int a = 1; a < 256; a++) ok &= !!(u16)(EB[a] >> sh);
        if (ok) break;
      }
      for (int a = 0; a < 256; a++)
        inv[(u16)(EB[a] >> sh)] = a; // bytes from embedded values
      // DEC: element of L -> its eight coordinates in X_h(v_32)
      u128 m[128], v[128];
      tabs(DEC, 8, 1ULL << 32);
      for (int i = 0; i < 128; i++) m[i] = i < 64 ? DEC[i >> 3][1 << (i & 7)] : (u128)1 << i;
      minv128(m, v);
      for (int i = 0; i < 8; i++)
        for (int a = 0; a < 256; a++) DEC[i][a] = lin(v + 8 * i, a);
    }
    if (!po) {
      memset(AC, 0, 128 * NP);
      for (long g = 0; g < Gp; g++) {
        u32 qm = wexp(wp + g * J, lam);
        pl->run(NP / 8, [&](long t, int) {
          for (long a = 8 * t; a < 8 * t + 8; a++)
            for (u32 m = qm; m; m &= m - 1) {
              int e = __builtin_ctz(m);
              for (int u = 0; u < 8; u++) AC[8 * a + u] ^= dot(pb[g] + 32 * (e * NP + a), lam[e][u], 32);
            }
        });
      }
    }
    if (j) need(S, sS, 100L * 1024 * 128), need(B, sB, 100L * 2048 * 128);
    for (long g = 0; g < G; g++) {
      u32 qm = po ? (1 << nqg) - 1 : wexp(w + g * J, lam);
      if (!qm) continue;
      int no = 4 * (32 - __builtin_clz(qm));
      auto end = [&](TP &K, const u64 *s, long a) {
        place<1>(layers<1>(s, K, j, nl), K, K.f, no);
        for (u32 m = qm; m; m &= m - 1) {
          int e = __builtin_ctz(m);
          if (po)
            quad(K.f + 256 * e, 64, po + g * bsz(nqg) / 8 + 32 * (e * NP + a));
          else {
            quad(K.f + 256 * e, 64, K.g);
            for (int u = 0; u < 8; u++) AC[8 * a + u] ^= dot(K.g, lam[e][u], 32);
          }
        }
      };
      pl->run(128, [&](long r, int) {
        u64 y[25] = {};
        if (r < R) bload(x + (g * R + r) * mb, mb, dom, y);
        for (int i = 0; i < 1600; i++) E2[r * 1600 + i] = y[i >> 6] >> (i & 63) & 1;
      });
      pl->run(50, [&](long e, int) {
        litft(E2 + 32 * e, 1600, 32, k, 0, R);
        for (int r = 0; r < 128; r++)
          for (int i = 32 * e; i < 32 * e + 32; i++) c[r][i] = inv[(u16)(E2[r * 1600 + i] >> sh)];
      });
      pl->run(j ? 32 : NP >> b, [&](long t, int th) {
        TP &K = tp[th];
        u64 q = (j ? 1ULL << 42 : base) | t << b;
        tabs(K.T, H, q >> b);
        for (int l = 0; l < 25; l++) {
          u64 *o = K.blk + 64 * l;
          for (int i = 0; i < 1 << b; i++) {
            const u8 *s = c[i] + 64 * l;
            u64 *y = o + 1600 * i;
            if (H == 4)
              for (int z = 0; z < 64; z++)
                y[z] =
                    K.T[0][s[z]] ^ K.T[1][s[z + (1600 << b)]] ^ K.T[2][s[z + (3200 << b)]] ^ K.T[3][s[z + (4800 << b)]];
            else
              for (int z = 0; z < 64; z++) {
                u64 v = 0;
                for (int h = 0; h < H; h++) v ^= K.T[h][s[z + (h * 1600 << b)]];
                y[z] = v;
              }
          }
          lfft<0>(o, 1600, 64, b, q);
        }
        for (int i = 0; i < 1 << b; i++) {
          u64 *s = K.blk + 1600 * i;
          if (!j) {
            end(K, s, (t << b) + i);
            continue;
          }
          place<1>(layers<1>(s, K, 0, j), K, s, 25);
          for (int e = 0; e < 100; e++) memcpy(S + 16 * (1024 * e + 32 * t + i), s + 16 * e, 128);
        }
      });
      if (!j) continue;
      pl->run(100, [&](long e, int) {
        u64 *s = S + 16384 * e;
        lfft<1>(s, 16, 16, 10, 1ULL << 42);
        for (int i = 0; i < 16384; i++) {
          u64 v = 0;
          UN for (int h = 0; h < 8; h++)
            v ^= DEC[h][s[i] >> 8 * h & 255];
          s[i] = v;
        }
      });
      for (int m = 0; m < M; m++) {
        tabs(TT, 4, 1ULL << 36 | m);
        pl->run(100, [&](long e, int) {
          const u8 *s = (u8 *)(S + 16384 * e);
          u64 *o = B + 32768 * e;
          for (int i = 0; i < 16384; i++, s += 8)
            o[i] = TT[0][s[0]] ^ TT[1][s[2]] ^ TT[2][s[4]] ^ TT[3][s[6]],
            o[i + 16384] = TT[0][s[1]] ^ TT[1][s[3]] ^ TT[2][s[5]] ^ TT[3][s[7]];
          lfft<0>(o, 16, 16, 11, base | m * D);
        });
        pl->run(256, [&](long t, int th) {
          TP &K = tp[th];
          for (int e = 0; e < 100; e++) UN
            for (int r = 0; r < 8; r++) memcpy(K.blk + 1600 * r + 16 * e, B + 32768 * e + 128 * t + 16 * r, 128);
          for (int r = 0; r < 8; r++) {
            for (int e = 0; e < 200; e++)
              __builtin_prefetch(B + 32768 * (e >> 1) + 128 * (t + T) + 16 * r + 8 * (e & 1), 0, 2);
            end(K, K.blk + 1600 * r, m * D + 8 * t + r);
          }
        });
      }
    }
    if (po) return;
    need(S, sS, 16 * n * D);
    u128 *V_ = (u128 *)S;
    pl->run(n, [&](long e, int) {
      int i = e & 7;
      static thread_local u128 t[16][256];
      u128 col[128];
      for (int a = 0; a < 128; a++) {
        col[a] = L2P[a];
        for (int s = 0; s < 8 * i; s++) col[a] = kmul(col[a], col[a]);
      }
      for (int a = 0; a < 16; a++) {
        t[a][0] = 0;
        for (int s = 0; s < 8; s++)
          for (int v = 0; v < 1 << s; v++) t[a][(1 << s) + v] = t[a][v] ^ col[8 * a + s];
      }
      u64 q = base | (e >> 3) * D;
      for (long a = 0; a < D; a++) V_[e * D + (phi(q | a, i) & (D - 1))] = tb(t, AC[8 * ((e >> 3) * D + a) + i]);
      kfft(V_ + e * D, 1, nl, phi(q, i) & -D, 1);
    });
    pl->run(D, [&](long a, int) {
      X v[128];
      for (int e = 0; e < n; e++) v[e] = (X)V_[e * D + a];
      for (int r = 0; r < R; r++) {
        X l = {}, m = {}, h = {}, z = {0x87};
        const X *s = (X *)IM + r * n;
        for (int e = 0; e < n; e++)
          l ^= CM(v[e], s[e], 0), h ^= CM(v[e], s[e], 0x11), m ^= CM(v[e], s[e], 1) ^ CM(v[e], s[e], 0x10);
        m ^= CM(h, z, 1);
        p[r * D + a] = (u128)(l ^ CM(h, z, 0) ^ ZL(X{}, m) ^ CM(m, z, 1));
      }
    });
  }
  void fin(TP &K, const u8 *A, u128 *F) {
    place<2>(A, K, K.f, 4 * nq);
    for (int q = 0; q < nq; q++) {
      quad(K.f + 512 * q, 128, K.g);
      quad(K.f + 512 * q + 64, 128, K.g + 32);
      for (int j = 0; j < 2; j++)
        F[2 * q + j] = tb(L2b, dot(K.g + 16 * j, ty[0], 16) ^ dot(K.g + 32 + 16 * j, ty[1], 16));
    }
  }
  // F[J*a+j] for a<R and D<=a<R D; one extension at layer j; S[lane limb quarter][index][16]
  void F2(int R, const u128 *Z, u128 *F) {
    int k = 0, J = 2 * nq, j = j2 < 3 ? 0 : j2;
    while ((1 << k) < R) k++;
    long D = 1L << nl, K_ = 1L << k, N = K_ << j;
    const long W = 3200;
    need(S, sS, 8 * W * N);
    need(B, sB, 8 * W * N);
    u64 *nd = (u64 *)big(8 * W * (K_ + 1)), *z0 = nd + W * K_, lam[256];
    for (int r = 1; r < R; r++) {
      u128 n = 1, d = 1;
      for (int s = 1; s < R; s++)
        if (s != r) n = kmul(n, OM[s]), d = kmul(d, OM[s] ^ OM[r]);
      lam[r] = tb(P2b, kmul(n, kinv(d)));
    }
    pl->run(R, [&](long r, int t) {
      TP &K = tp[t];
      u64 *A = K.A, *o = nd + W * r;
      memset(A, 0, 400 * LN);
      for (int i = 0; i < 8 * mb + 8; i++) {
        u128 v = i < 8 * mb ? tb(P2b, Z[r * 8 * mb + i]) : dom >> (i & 7) & 1;
        A[2 * (i >> 6) * LN + (i & 63)] = v;
        A[(2 * (i >> 6) + 1) * LN + (i & 63)] = v >> 64;
      }
      A[40 * LN + 63] ^= 1;
      parity<2>(A, PP_[0], 0, K.D);
      place<2>(PP_[1], K, o, 25);
      if (j && !r) place<2>(layers<2>(o, K, 0, j), K, z0, 25);
      fin(K, layers<2>(o, K, 0, nl), F + J * r);
    });
    pl->run(100, [&](long c, int) { litft(nd + 32 * c, W, 32, k, 0, R); });
    int b = std::min(std::min(k, 4), j ? j : nl);
    long lo = j ? 1L << j : D, hi = R * lo; // first stage: blocks of 2^b points
    pl->run((hi - lo) >> b, [&](long t, int th) {
      TP &K = tp[th];
      long q = lo + (t << b);
      for (int c = 0; c < W; c += 64) {
        for (int i = 0; i < 1 << b; i++) {
          u64 *o = K.blk + W * i + c;
          memcpy(o, nd + W * i + c, 512);
          for (int h = 1; (h << b) + i < R; h++) {
            u64 m = 1;
            for (int e = 0; h >> e; e++)
              if (h >> e & 1) m = lmul(m, oml(q >> (b + e)));
            axpy(o, nd + W * ((h << b) + i) + c, 64, m);
          }
        }
        lfft<0>(K.blk + c, W, 64, b, q);
      }
      for (int i = 0; i < 1 << b; i++) {
        u64 *s = K.blk + W * i;
        const u8 *A = layers<2>(s, K, 0, j ? j : nl);
        if (!j) {
          fin(K, A, F + J * (q + i));
          continue;
        }
        place<2>(A, K, s, 25);
        for (int c = 0; c < 200; c++) memcpy(S + (c * N + q + i) * 16, s + 16 * c, 128);
        if (q >= D) fin(K, layers<2>(s, K, j, nl), F + J * (q + i));
      }
    });
    if (j) {
      pl->run(200, [&](long c, int) {
        u64 *s = S + c * N * 16;
        long h = 16 * lo;
        for (int r = 1; r < R; r++) lfft<1>(s + r * h, 16, 16, j, r * lo);
        memset(s, 0, 8 * h);
        memset(s + R * h, 0, 8 * h * (K_ - R));
        for (long o = 0; o < h; o += 64) {
          for (int r = 1; r < R; r++) axpy(s + o, s + r * h + o, 64, lam[r]);
          if (!o) memcpy(s, z0 + 16 * c, 128);
          litft(s + o, h, 64, k, 0, R);
        }
      });
      long l2 = std::max(hi, D);
      for (long q = l2 / N * N; q < R * D; q += N) {
        long a = std::max(q, l2), e = std::min(q + N, R * D);
        pl->run(200, [&](long c, int t) {
          u64 *s = B + c * N * 16;
          memcpy(s, S + c * N * 16, 128 * N);
          lfft<0>(s, 16, 16, k + j, q, e);
        });
        pl->run((e - a) / 8, [&](long t, int th) {
          TP &K = tp[th];
          long i = a + 8 * t;
          for (int c = 0; c < 200; c++)
            for (int r = 0; r < 8; r++) memcpy(K.blk + W * r + 16 * c, B + (c * N + i - q + r) * 16, 128);
          for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 400; c++)
              __builtin_prefetch(B + ((c >> 1) * N + i - q + 8 * T + r) * 16 + 8 * (c & 1), 0, 2);
            fin(K, layers<2>(K.blk + W * r, K, j, nl), F + J * (i + r));
          }
        });
      }
    }
    munmap(nd, 8 * W * (K_ + 1));
  }
};
} // namespace
