// transform.h: additive transforms on byte planes; pairs of planes are elements of E=GF(2^16)
#pragma once
#include "kernels.h"
struct TW3 {
  u64 a, b, c;
};
static TW3 *TWE;
static u16 *WE; // TWE[i]: twiddle w_(2i); WE[a]=w_a in the tower
static void fft_init() {
  if (TWE) return;
  WE = (u16 *)big(2 << 16);
  TWE = (TW3 *)big(32768 * 24);
  WE[0] = 0;
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < (1 << i); j++) WE[(1 << i) + j] = WE[j] ^ (u16)CANT[i];
  for (int i = 0; i < 32768; i++) {
    u8 l = WE[2 * i], h = WE[2 * i] >> 8;
    TWE[i] = {MM[l], MM[GM[KA][h]], MM[l ^ h]};
  }
}
#define ME(xl, xh, yl, yh, T)                                                                                          \
  {                                                                                                                    \
    V p_ = af(yl, (T).a);                                                                                              \
    xl = x3(xl, p_, af(yh, (T).b));                                                                                    \
    xh = x3(xh, p_, af(vx(yl, yh), (T).c));                                                                            \
  }
// L layers on 2^L pairs; q = (base+start)>>(lowest layer), multiple of 2^L; the top NB layers have twiddles in GF(256)
#define S1(x) _mm512_set1_epi64(x)
template <int L, int NB> struct TWR {
  V a[8], c[8], b[3];
  const TW3 *lo;
  inline __attribute__((always_inline)) TWR(u32 q) {
    lo = TWE + (q >> 1);
    UN for (int k = 0; k < L; k++) {
      b[k] = S1(TWE[q >> (k + 1)].b);
      if (k || L < 3 || NB == 3) UN
        for (int i = 0; i < (1 << (L - 1 - k)); i++)
          a[(1 << (L - 1 - k)) + i] = S1(TWE[(q >> (k + 1)) + i].a),
                                 c[(1 << (L - 1 - k)) + i] = S1(TWE[(q >> (k + 1)) + i].c);
    }
  }
};
struct NOH {
  inline void operator()(int) const {}
};
template <int L, int NB, int INV, class HK = NOH> AI void bfly(V *l, V *h, const TWR<L, NB> &T, HK hk = NOH()) {
  UN for (int s = 0; s < L; s++) {
    const int k = INV ? s : L - 1 - s;
    hk(s);
    UN for (int b = 0; b < (1 << L); b += 2 << k) {
      const int w = b >> (k + 1), n = (1 << (L - 1 - k)) + w, R = k || L < 3 || NB == 3;
      UN for (int i = b; i < b + (1 << k); i++) {
        const int j = i + (1 << k);
        if (INV) l[j] = vx(l[j], l[i]), h[j] = vx(h[j], h[i]);
        V a = R ? T.a[n] : S1(T.lo[w].a);
        if (L - 1 - k < NB)
          l[i] = vx(l[i], AF(l[j], a)), h[i] = vx(h[i], AF(h[j], a));
        else {
          V p = AF(l[j], a);
          l[i] = x3(l[i], p, AF(h[j], T.b[k]));
          h[i] = x3(h[i], p, AF(vx(l[j], h[j]), R ? T.c[n] : S1(T.lo[w].c)));
        }
        if (!INV) l[j] = vx(l[j], l[i]), h[j] = vx(h[j], h[i]);
      }
    }
  }
}
template <int NT> AI void st(V *p, V a) {
  if (NT)
    _mm512_stream_si512(p, a);
  else
    *p = a;
}
// n items; item i reads pairs at in+i*ii+r*is and writes out+i*oi+r*os
template <int L, int NB, int INV, int NT>
NI void pass_(const V *in, long is, long ii, V *out, long os, long oi, int n, u32 q) {
  const TWR<L, NB> T(q);
  for (; n; n--, in += ii, out += oi) {
    V l[1 << L], h[1 << L];
    UN for (int r = 0; r < (1 << L); r++)
      l[r] = in[r * is], h[r] = in[r * is + 1];
    bfly<L, NB, INV>(l, h, T);
    UN for (int r = 0; r < (1 << L); r++)
      st<NT>(out + r * os, l[r]), st<NT>(out + r * os + 1, h[r]);
  }
}
template <int L, int INV, int NT> AI void passL(const V *in, long is, long ii, V *out, long os, long oi, int n, u32 q) {
  if (q < 256)
    pass_<L, L, INV, NT>(in, is, ii, out, os, oi, n, q);
  else if (L > 1 && q < 512)
    pass_<L, (L > 1 ? L - 1 : 0), INV, NT>(in, is, ii, out, os, oi, n, q);
  else if (L > 2 && q < 1024)
    pass_<L, (L > 2 ? L - 2 : 0), INV, NT>(in, is, ii, out, os, oi, n, q);
  else
    pass_<L, 0, INV, NT>(in, is, ii, out, os, oi, n, q);
}
template <int INV, int NT>
static void pass(int L, const V *in, long is, long ii, V *out, long os, long oi, int n, u32 q) {
  if (L == 3)
    passL<3, INV, NT>(in, is, ii, out, os, oi, n, q);
  else if (L == 2)
    passL<2, INV, NT>(in, is, ii, out, os, oi, n, q);
  else if (L == 1)
    passL<1, INV, NT>(in, is, ii, out, os, oi, n, q);
  else
    pass_<0, 0, INV, NT>(in, is, ii, out, os, oi, n, q);
}
// forward on 2^n units of W pairs (contiguous in 'in' and tmp); unit u (global number q+u) goes to out+u*os if
// lo<=q+u<hi (whole leaves are kept)
template <int NT> static void fwd_up(int n, const V *in, V *tmp, V *out, long os, int W, u32 q, u32 lo, u32 hi) {
  if (q >= hi || q + (1u << n) <= lo) return;
  if (n <= 3) {
    pass<0, NT>(n, in, 2 * W, 2, out, os, 2, W, q);
    return;
  }
  int L = n == 4 ? 2 : n % 3 ? n % 3 : 3, m = n - L;
  if (L == 1) L = 2, m = n - 2;
  long s = (long)2 * W << m;
  pass<0, 0>(L, in, s, 2, tmp, s, 2, W << m, q >> m);
  for (int r = 0; r < (1 << L); r++)
    fwd_up<NT>(m, tmp + r * s, tmp + r * s, out + ((long)r << m) * os, os, W, q + (r << m), lo, hi);
}
static void inv_up(int n, const V *in, long is, V *out, int W, u32 q) {
  if (n <= 3) {
    pass<1, 0>(n, in, is, 2, out, 2 * W, 2, W, q);
    return;
  }
  int L = n == 4 ? 2 : n % 3 ? n % 3 : 3, m = n - L;
  if (L == 1) L = 2, m = n - 2;
  long s = (long)2 * W << m;
  for (int r = 0; r < (1 << L); r++) inv_up(m, in + ((long)r << m) * is, is, out + r * s, W, q + (r << m));
  pass<1, 0>(L, out, s, 2, out, s, 2, W << m, q >> m);
}
// itft: truncated inverse on items of c planes at stride s: first n of 2^k are values, the rest coefficients; twiddles
// in GF(256)
AI void vxa(V *RS a, const V *RS b, int c) {
  for (int i = 0; i < c; i++) a[i] = vx(a[i], b[i]);
}
AI void vma(V *RS a, const V *RS b, int c, u64 m) {
  if (m)
    for (int i = 0; i < c; i++) a[i] = vx(a[i], af(b[i], m));
}
template <int INV, int CS = 0, int NZ = 16>
NI void b16(const V *in, long is, V *out, long s, int n, u32 q, const char *pf = 0) {
  if (CS) is = s = CS;
  V t[8];
  UN for (int k = 0; k < 3; k++) UN
    for (int i = 0; i < 1 << k; i++) t[(1 << k) + i] = S1(TWE[(q >> (4 - k)) + i].a);
  const TW3 *t0 = TWE + (q >> 1);
  for (; n; n--, in++, out++) {
    V r[16];
    UN for (int i = 0; i < 16; i++)
      r[i] = i < NZ ? in[i * is] : ZV;
    UN for (int u = 0; u < 4; u++) {
      const int k = INV ? u : 3 - u;
      UN for (int c = 0; c < 16; c += 2 << k) UN
        for (int i = c; i < c + (1 << k); i++) {
          const int j = i + (1 << k);
          if (INV) r[j] = vx(r[j], r[i]);
          if (k == 3 && j >= NZ) {
            r[j] = r[i];
            continue;
          }
          r[i] = vx(r[i], AF(r[j], k ? t[(8 >> k) + (c >> (k + 1))] : S1(t0[c >> 1].a)));
          if (!INV) r[j] = vx(r[j], r[i]);
        }
    }
    UN for (int i = 0; i < 16; i++)
      out[i * s] = r[i];
  }
}
static void inv_full(V *a, long s, int c, int k, u32 q) {
  if (k <= 3) {
    if (k) pass<1, 0>(k, a, s, 2, a, s, 2, c / 2, q);
    return;
  }
  if (k == 4) {
    b16<1>(a, s, a, s, c, q);
    return;
  }
  int m = k > 7 ? k - 3 : 4, L = k - m;
  for (int r = 0; r < (1 << L); r++) inv_full(a + ((long)r << m) * s, s, c, m, q + (r << m));
  if (s == c)
    pass<1, 0>(L, a, s << m, 2, a, s << m, 2, c << (m - 1), q >> m);
  else
    for (int r = 0; r < (1 << m); r++) pass<1, 0>(L, a + r * s, s << m, 2, a + r * s, s << m, 2, c / 2, q >> m);
}
// the same in registers for 2^K <= 16 items; t[i] = matrix of w_(2i + ..) as in b16
template <int K, int N, int I> AI void rit(V *r, const u64 *t) {
  if constexpr (N > 0 && K > 0) {
    constexpr int h = 1 << (K - 1);
    V *b = r + h;
    if constexpr (N >= h) {
      rit<K - 1, h, 2 * I>(r, t);
      UN for (int i = N - h; i < h; i++)
        b[i] = vx(b[i], r[i]);
      rit<K - 1, N - h, 2 * I + 1>(b, t);
      V m = S1(t[I]);
      UN for (int i = 0; i < h; i++)
        b[i] = vx(b[i], r[i]), r[i] = vx(r[i], AF(b[i], m));
    } else {
      V m = S1(t[I]), p[h];
      UN for (int i = N; i < h; i++)
        p[i] = r[i], r[i] = vx(r[i], AF(b[i], m));
      rit<K - 1, N, 2 * I>(r, t);
      UN for (int i = 0; i < h; i++)
        r[i] = i < N ? vx(r[i], AF(b[i], m)) : p[i];
    }
  }
}
template <int N> NI void it16(V *a, long s, int c, u32 q) {
  u64 t[16];
  for (int k = 0; k < 4; k++)
    for (int i = 0; i < 8 >> k; i++) t[(8 >> k) + i] = TWE[(q >> (k + 1)) + i].a;
  for (; c; c--, a++) {
    V r[16];
    UN for (int i = 0; i < 16; i++)
      r[i] = a[i * s];
    rit<4, N, 1>(r, t);
    UN for (int i = 0; i < N; i++)
      a[i * s] = r[i];
  }
}
template <int N> static void it16d(int n, V *a, long s, int c, u32 q) {
  if constexpr (N < 15)
    if (n > N) return it16d<N + 1>(n, a, s, c, q);
  it16<N>(a, s, c, q);
}
static void itft(V *a, long s, int c, int k, u32 q, int n) {
  if (!n) return;
  if (k == 4 && n < 16) return it16d<1>(n, a, s, c, q);
  if (n == 1 << k) {
    inv_full(a, s, c, k, q);
    return;
  }
  int h = 1 << (k - 1);
  u64 t = TWE[q >> k].a;
  V *b = a + h * s;
  if (n == h) {
    inv_full(a, s, c, k - 1, q);
    for (int i = 0; i < h; i++) vma(a + i * s, b + i * s, c, t);
  } else if (n > h) {
    inv_full(a, s, c, k - 1, q);
    for (int i = n - h; i < h; i++) vxa(b + i * s, a + i * s, c);
    itft(b, s, c, k - 1, q + h, n - h);
    if (!t)
      for (int i = 0; i < h; i++) vxa(b + i * s, a + i * s, c);
    else {
      V m = S1(t);
      for (int i = 0; i < h; i++)
        for (long e = i * s; e < i * s + c; e++) {
          V y = vx(a[e], b[e]);
          b[e] = y;
          a[e] = vx(a[e], AF(y, m));
        }
    }
  } else if (t) {
    for (int i = n; i < h; i++) vma(a + i * s, b + i * s, c, t);
    itft(a, s, c, k - 1, q, n);
    for (int i = 0; i < h; i++) vma(a + i * s, b + i * s, c, t);
  } else
    itft(a, s, c, k - 1, q, n);
}
// item 0 = sum lam_r item r, items from R on = 0, then coefficients; z (nz planes) replaces the start of item 0
template <int C> AI void lsum(V *p, long s, int R, const u64 *lam) {
  V a[C];
  UN for (int e = 0; e < C; e++)
    a[e] = ZV;
  const V *x = p + s;
  int r = 1;
  for (; r + 1 < R; r += 2, x += 2 * s) {
    V m = S1(lam[r]), n = S1(lam[r + 1]);
    UN for (int e = 0; e < C; e++)
      a[e] = x3(a[e], AF(x[e], m), AF(x[s + e], n));
  }
  if (r < R) UN
    for (int e = 0; e < C; e++) a[e] = vx(a[e], af(x[e], lam[r]));
  UN for (int e = 0; e < C; e++)
    p[e] = a[e];
}
NI void cross(V *p, long s, int c, int k, int R, const u64 *lam, const V *z, int nz) {
  if (c == 2)
    lsum<2>(p, s, R, lam);
  else if (c == 4)
    lsum<4>(p, s, R, lam);
  else
    lsum<8>(p, s, R, lam);
  for (int e = 0; e < nz; e++) p[e] = z[e];
  for (int r = R; r < 1 << k; r++)
    for (int e = 0; e < c; e++) p[r * s + e] = ZV;
  itft(p, s, c, k, 0, R);
}
AI int topbit(u64 a) { return 63 - __builtin_clzll(a); }
#define BKS 3208
#define PFL(NS)                                                                                                        \
  {                                                                                                                    \
    UN for (int e_ = 0; e_ < NS; e_++)                                                                                 \
      _mm_prefetch(pf + sl * e_, _MM_HINT_T1);                                                                         \
    pf += 64;                                                                                                          \
  }
// up to three ranges to prefetch, each cut into ns streams of length sl, then a dummy; get(n) advances every stream by
// n bytes
struct PQ {
  const char *p[4], *e[4];
  long s[4], sl;
  int i, m;
  PQ(const void *d) : p{0, 0, 0, (char *)d}, e{}, s{}, i(0), m(0) {}
  void add(const void *a, long len, int ns) {
    s[m] = (len / ns + 63) & ~63L;
    p[m] = (char *)a;
    e[m] = p[m] + s[m];
    m++;
  }
  const char *get(long n) {
    while (i < 3 && p[i] >= e[i]) i++;
    const char *r = p[i];
    sl = s[i];
    if (i < 3) p[i] += n;
    return r;
  }
};
typedef void LL(const V *, V *, const u64 *, const char *, long);
extern "C" LL asmLe, asmL3, asmLk, asmL0, asmL1, asmLi;
AI void twe(u64 *t, u32 q) {
  UN for (int k = 0; k < 3; k++) {
    const TW3 *x = TWE + ((q >> (k + 1)) & 32767);
    t[24 + k] = x->b;
    UN for (int i = 0; i < 4 >> k; i++)
      t[8 * k + i] = x[i].a, t[8 * k + 4 + i] = x[i].c;
  }
}
// F2-linear map on eight 16-byte elements (two vectors): change of basis
struct L128 {
  V m[32], ia[2], ib[2];
  void init(const u128 *col) {
    u8 t[64];
    for (int d = 0; d < 2; d++) {
      for (int s = 0; s < 2; s++)
        for (int r = 0; r < 8; r++) {
          u64 q[8];
          for (int o = 0; o < 8; o++) {
            u8 c[8];
            for (int i = 0; i < 8; i++) c[i] = col[8 * (8 * s + ((o + r) & 7)) + i] >> (8 * (8 * d + o));
            q[o] = mcols(c);
          }
          m[16 * d + 8 * s + r] = _mm512_loadu_si512(q);
        }
      for (int i = 0; i < 64; i++) t[i] = 16 * (i & 7) + 8 * d + (i >> 3);
      ia[d] = _mm512_loadu_si512(t);
      for (int i = 0; i < 64; i++) t[i] = 8 * (i & 15) + 4 * d + (i >> 4);
      ib[d] = _mm512_loadu_si512(t);
    }
  }
};
static L128 LT2P, LP2T;
NI void lin8v(const L128 &L, const u128 *in, u128 *out, long n) {
  for (; n > 0; n -= 8, in += 8, out += 8) {
    u32 k = n < 8 ? (1u << 2 * n) - 1 : 65535;
    V a = _mm512_maskz_loadu_epi64(k, in), b = _mm512_maskz_loadu_epi64(k >> 8, in + 4),
      x = _mm512_permutex2var_epi8(a, L.ia[0], b), y = _mm512_permutex2var_epi8(a, L.ia[1], b), p = ZV, q = ZV;
    UN for (int r = 0; r < 8; r++) {
      p = x3(p, AF(x, L.m[r]), AF(y, L.m[8 + r]));
      q = x3(q, AF(x, L.m[16 + r]), AF(y, L.m[24 + r]));
      if (r < 7) x = _mm512_alignr_epi64(x, x, 1), y = _mm512_alignr_epi64(y, y, 1);
    }
    _mm512_mask_storeu_epi64(out, k, _mm512_permutex2var_epi8(p, L.ib[0], q));
    _mm512_mask_storeu_epi64(out + 4, k >> 8, _mm512_permutex2var_epi8(p, L.ib[1], q));
  }
}
// four products in K (polynomial basis); lazy form: l, m, h accumulate
#define CL(a, b, i) _mm512_clmulepi64_epi128(a, b, i)
AI V kred(V l, V m, V h) {
  const V r = S1(0x87);
  m = vx(m, CL(h, r, 1));
  return vx(x3(l, CL(h, r, 0), _mm512_bslli_epi128(m, 8)), CL(m, r, 1));
}
AI void kmac(V a, V b, V &l, V &m, V &h) {
  l = vx(l, CL(a, b, 0));
  h = vx(h, CL(a, b, 0x11));
  m = x3(m, CL(a, b, 1), CL(a, b, 0x10));
}
AI V kmul4(V a, V b) { return kred(CL(a, b, 0), vx(CL(a, b, 1), CL(a, b, 0x10)), CL(a, b, 0x11)); }
AI V B4(u128 a) { return _mm512_broadcast_i32x4((__m128i)a); }
// 1,600 columns handed out in runs (neighbouring columns share pages); take() gives the share of one of n tasks, or
// what is left
#include <atomic>
#include <algorithm>
struct COLS {
  std::atomic<int> *nx;
  int T, mx, a = 0, b = 0;
  long cr = 0;
  bool fill() {
    if (a < b) return 1;
    int p = nx->load();
    if (p >= 1600) return 0;
    int s = std::max(2, std::min(mx, (1600 - p) / (2 * T)));
    a = nx->fetch_add(s);
    b = std::min(a + s, 1600);
    return a < b;
  }
  void take(long n, int &c0, int &c1) {
    c0 = c1 = 0;
    cr += 1600;
    if (!fill()) return;
    c0 = a;
    c1 = a = n ? std::min((long)b, a + cr / n) : b;
    cr -= (c1 - c0) * n;
  }
};
