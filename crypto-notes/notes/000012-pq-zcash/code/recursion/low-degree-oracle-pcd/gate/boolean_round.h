// boolean_round.h: round over boolean rows, nodes w_0..w_(R-1) in GF(256), one point per orbit of x -> x^256
#pragma once
#include "field_round.h"
#include <algorithm>
#include <x86intrin.h>
// NB byte layers, the merge layer, NE layers over E; bytes at b+r*bs+i, pairs at e+(hi<<NE|lo)*es+2i; q = index at the
// lowest layer
template <int NB, int NE, int INV, int NT, int SC, int CB = 0>
NI void mix_(V *b, long bs, V *e, long es, int n, u32 q) {
  if (CB) bs = 200 * CB, es = 400, n = 200;
  constexpr int N = 1 << (NB + 1 + NE), H = 1 << NE;
  u8 sc = INV ? SG : KA;
  u64 mg[1 << NB];
  UN for (int h = 0; h < 1 << NB; h++) {
    u8 t = WE[(q >> NE) + 2 * h];
    mg[h] = MM[SC ? GM[sc][t] : t];
  }
  V tb[8], vs = S1(MM[sc]), vh = S1(MM[INV ? sc : GM[sc][WE[q >> NE] >> 8]]);
  UN for (int s = 0; s < NB; s++) UN
    for (int i = 0; i < 1 << s; i++) tb[(1 << s) + i] = S1(TWE[(q >> (NB + NE + 1 - s)) + i].a);
  V eb[3], ea[8], ec[8];
  UN for (int k = 0; k < NE; k++)
    eb[k] = S1(TWE[q >> (k + 1)].b);
  if (NE) UN
    for (int h = 0; h < 1 << NB; h++) ea[h] = S1(TWE[(q >> NE) + 2 * h].a), ec[h] = S1(TWE[(q >> NE) + 2 * h].c);
  const TW3 *t0 = TWE + (q >> 1), *t1 = TWE + (q >> 2);
  for (; n; n--, b += CB ? CB : 1, e += 2) {
    V r[N];
    if (!INV) {
      UN for (int i = 0; i < N; i++)
        r[i] = b[i * bs];
    } else {
      UN for (int h = 0; h < 1 << NB; h++) UN
        for (int i = 0; i < H; i++)
          r[2 * H * h + i] = e[(H * h + i) * es], r[2 * H * h + H + i] = e[(H * h + i) * es + 1];
    }
    UN for (int s = 0; s <= NB + NE; s++) {
      const int k = INV ? s : NB + NE - s;
      if (k > NE) {
        UN for (int c = 0; c < N; c += 2 << k) UN
          for (int i = c; i < c + (1 << k); i++) {
            const int j = i + (1 << k);
            if (INV) r[j] = vx(r[j], r[i]);
            r[i] = vx(r[i], AF(r[j], tb[(1 << (NB + NE - k)) + (c >> (k + 1))]));
            if (!INV) r[j] = vx(r[j], r[i]);
          }
      } else if (k == NE) {
        UN for (int h = 0; h < 1 << NB; h++) UN
          for (int i = 2 * H * h; i < 2 * H * h + H; i++) {
            r[i] = vx(SC ? AF(r[i], vs) : r[i], af(r[i + H], mg[h]));
            if (SC) r[i + H] = AF(r[i + H], NB ? vs : vh);
          }
      } else UN
        for (int h = 0; h < 1 << NB; h++) UN
          for (int c = 2 * H * h; c < 2 * H * h + H; c += 2 << k) {
            const TW3 &T = (k ? t1 : t0)[c >> (k + 1)];
            V a = k == NE - 1 ? ea[h] : S1(T.a), cc = k == NE - 1 ? ec[h] : S1(T.c);
            UN for (int i = c; i < c + (1 << k); i++) {
              const int j = i + (1 << k);
              if (INV) r[j] = vx(r[j], r[i]), r[j + H] = vx(r[j + H], r[i + H]);
              V p = AF(r[j], a);
              r[i] = x3(r[i], p, AF(r[j + H], eb[k]));
              r[i + H] = x3(r[i + H], p, AF(vx(r[j], r[j + H]), cc));
              if (!INV) r[j] = vx(r[j], r[i]), r[j + H] = vx(r[j + H], r[i + H]);
            }
          }
    }
    if (INV && CB) {
      UN for (int i = 0; i < 16; i++)
        st<NT>(b + (i >> 1) * bs + (i & 1), r[(i >> 1) + 8 * (i & 1)]);
    } else if (INV) {
      UN for (int i = 0; i < N; i++)
        b[i * bs] = r[i];
    } else {
      UN for (int h = 0; h < 1 << NB; h++) UN
        for (int i = 0; i < H; i++)
          st<NT>(e + (H * h + i) * es, r[2 * H * h + i]), st<NT>(e + (H * h + i) * es + 1, r[2 * H * h + H + i]);
    }
  }
}
template <int INV, int NT, int SC> static void mix(int nb, int ne, V *b, long bs, V *e, long es, int n, u32 q) {
  switch (4 * nb + ne) {
#define C_(x, y)                                                                                                       \
  case 4 * x + y:                                                                                                      \
    mix_<x, y, INV, NT, SC>(b, bs, e, es, n, q);                                                                       \
    break;
    C_(0, 0) C_(0, 1) C_(0, 2) C_(0, 3) C_(1, 0) C_(1, 1) C_(1, 2) C_(2, 0) C_(2, 1) C_(3, 0)
  }
}
// slots: unit u<256 -> slot u (8 planes); above, block number blk (16 planes) -> slot 128+blk
#define PFE 16
struct UP {
  V *B;
  long BS;
  int W, off, sc;
  u32 lo, hi;
  V *t2; // B points at slot 0 of this column; off = first low index of the slice
  AI void plan(int n, u32 q, int &mu, int &nb, int &ne, int &L) {
    mu = topbit(q) - 8;
    int a = n - 1 - mu, best = 99;
    if (a < 0) {
      puts("schedule step too long");
      exit(1);
    }
    for (int e = mu < 3 ? mu : 3; e >= 0; e--) {
      int b = a < 3 - e ? a : 3 - e, c = (a - b + 3) / 4 + (mu - e + 2) / 3;
      if (c < best) best = c, nb = b, ne = e;
    }
    L = a - nb;
    if (L > 4) L = (L + 1) / 2;
  }
  template <int NT> void fwd(int n, const V *in, V *tmp, u32 q) {
    if (q >= hi || q + (1u << n) <= lo) return;
    int U = 2 * W;
    if (q + (1u << n) <= 256) {
      fwd_up<0>(n, in, tmp, B + q * BS + off, BS, W, q, lo, hi);
      return;
    }
    if (!q) {
      long h = (long)U << (n - 1);
      if (hi > 1u << (n - 1)) {
        for (long i = 0; i < h; i++) tmp[h + i] = vx(in[i], in[h + i]);
        fwd<NT>(n - 1, tmp + h, tmp + h, 1u << (n - 1));
      }
      fwd<NT>(n - 1, in, tmp, 0);
      return;
    }
    int mu, nb, ne, L;
    plan(n, q, mu, nb, ne, L);
    if (L) {
      int m = n - L;
      long s = (long)U << m;
      if (L == 4)
        b16<0>(in, s, tmp, s, s, q >> m);
      else
        pass<0, 0>(L, in, s, 2, tmp, s, 2, s / 2, q >> m);
      for (int r = 0; r < 1 << L; r++) fwd<NT>(m, tmp + r * s, tmp + r * s, q + (r << m));
      return;
    }
    int m = mu - ne, S = sc && mu < 5;
    long s = (long)U << m;
    V *o = B + (128 + (q >> 1)) * BS + 2 * off;
    if (!m) {
      if (S)
        mix<0, NT, 1>(nb, ne, (V *)in, s, o, BS, s, q);
      else
        mix<0, NT, 0>(nb, ne, (V *)in, s, o, BS, s, q);
      return;
    }
    if (S)
      mix<0, 0, 1>(nb, ne, (V *)in, s, t2, 2 * s, s, q >> m);
    else
      mix<0, 0, 0>(nb, ne, (V *)in, s, t2, 2 * s, s, q >> m);
    for (int h = 0; h < 1 << nb; h++)
      for (int l = 0; l < 1 << ne; l++) {
        int r = h << ne | l;
        fwd_up<NT>(m, t2 + 2 * s * r, t2 + 2 * s * r, o + ((long)r << m) * BS, BS, U, q + (h << (mu + 1)) + (l << m),
                   lo, hi);
      }
  }
  void inv(int n, V *out, u32 q) {
    int U = 2 * W;
    if (q < 256) {
      inv_up(n, B + q * BS + off, BS, out, W, q);
      return;
    }
    int mu, nb, ne, L;
    plan(n, q, mu, nb, ne, L);
    if (L) {
      int m = n - L;
      long s = (long)U << m;
      for (int r = 0; r < 1 << L; r++) inv(m, out + r * s, q + (r << m));
      if (L == 4)
        b16<1>(out, s, out, s, s, q >> m);
      else
        pass<1, 0>(L, out, s, 2, out, s, 2, s / 2, q >> m);
      return;
    }
    int m = mu - ne, S = sc && mu < 5;
    long s = (long)U << m, es = 2 * s;
    V *o = B + (128 + (q >> 1)) * BS + 2 * off, *e = t2;
    if (!m)
      e = o, es = BS;
    else
      for (int h = 0; h < 1 << nb; h++)
        for (int l = 0; l < 1 << ne; l++) {
          int r = h << ne | l;
          inv_up(m, o + ((long)r << m) * BS, BS, t2 + 2 * s * r, U, q + (h << (mu + 1)) + (l << m));
        }
    if (S)
      mix<1, 0, 1>(nb, ne, out, s, e, es, s, q >> m);
    else
      mix<1, 0, 0>(nb, ne, out, s, e, es, s, q >> m);
  }
};
// generic lowest three layers of a unit of 8 planes, a0<2048
template <int m, int inv, int sc> NI void low8_(V *p, u32 a0, int n) {
  constexpr int M = m < 0 ? 0 : 1 << m;
  const TWR<3, 3> T(a0);
  const V s = inv ? VSG : VKA;
  for (; n; n--, p += 16) {
    V r[8];
    UN for (int i = 0; i < 8; i++)
      r[i] = inv && sc ? AF(p[i], s) : p[i];
    UN for (int u = 0; u < 3; u++) {
      const int k = inv ? u : 2 - u, d = 1 << k;
      UN for (int i = 0; i < 8; i++) {
        if (i & d || (k < m && i & M)) continue;
        const int j = i + d, w = (4 >> k) + (i >> (k + 1));
        if (k == m)
          r[i] = vx(r[i], AF(r[j], T.a[w]));
        else if (k > m) {
          if (inv) r[j] = vx(r[j], r[i]);
          r[i] = vx(r[i], AF(r[j], T.a[w]));
          if (!inv) r[j] = vx(r[j], r[i]);
        } else {
          if (inv) r[j] = vx(r[j], r[i]), r[j + M] = vx(r[j + M], r[i + M]);
          V q = AF(r[j], T.a[w]);
          r[i] = x3(r[i], q, AF(r[j + M], T.b[k]));
          r[i + M] = x3(r[i + M], q, AF(vx(r[j], r[j + M]), T.c[w]));
          if (!inv) r[j] = vx(r[j], r[i]), r[j + M] = vx(r[j + M], r[i + M]);
        }
      }
    }
    UN for (int i = 0; i < 8; i++)
      p[i] = !inv && sc ? AF(r[i], s) : r[i];
  }
}
template <int inv, int sc> static void low8(V *p, u32 a0, int n) {
  int m = topbit(a0) - 8;
  (m < 0 ? low8_<-1, inv, sc> : m == 0 ? low8_<0, inv, sc> : m == 1 ? low8_<1, inv, sc> : low8_<2, inv, sc>)(p, a0, n);
}
// lowest three layers for points of GF(2^32): index bit M2 selects the half; pairs in[c*ii+2r] <-> out[pos(r)+c*oi]
AI u32 om32(u32 a) {
  u32 t = WE[a & 65535];
  for (int i = 16; a >> i; i++)
    if (a >> i & 1) t ^= (u32)CANT[i];
  return t;
}
#define QPT(r, M2) ((((r) >> (M2 + 1)) << M2) | ((r) & ((1 << M2) - 1)))
template <int M2, int INV> NI void lowQ(V *in, long ii, V *out, long ps, long oi, int n, u32 a0) {
  TW3 T[3][4][3];
  for (int k = 0; k < 3; k++)
    for (int b = 0; b < 4 >> k; b++) {
      u32 t = om32((a0 >> k) + 2 * b);
      u16 a = t, h = t >> 16;
      T[k][b][0] = tw3(a);
      if (k < M2) T[k][b][1] = tw3(emul(h, (u16)SG << 8)), T[k][b][2] = tw3(a ^ h);
    }
  constexpr int M = 1 << M2;
  for (; n; n--, in += ii, out += oi) {
    V l[8], h[8];
    UN for (int r = 0; r < 8; r++)
      l[r] = in[2 * r], h[r] = in[2 * r + 1];
    UN for (int s = 0; s < 3; s++) {
      const int k = INV ? s : 2 - s, d = 1 << k;
      UN for (int i = 0; i < 8; i++) {
        if (i & d || (k < M2 && i & M)) continue;
        const int j = i + d;
        const TW3 *t = T[k][i >> (k + 1)];
        if (k == M2) ME(l[i], h[i], l[j], h[j], t[0]) else if (k > M2) {
            if (INV) l[j] = vx(l[j], l[i]), h[j] = vx(h[j], h[i]);
            ME(l[i], h[i], l[j], h[j], t[0]) if (!INV) l[j] = vx(l[j], l[i]), h[j] = vx(h[j], h[i]);
          }
        else {
          const int I = i + M, J = j + M;
          if (INV) l[j] = vx(l[j], l[i]), h[j] = vx(h[j], h[i]), l[J] = vx(l[J], l[I]), h[J] = vx(h[J], h[I]);
          V p = af(l[j], t[0].a), pl = vx(p, af(h[j], t[0].b)), ph = vx(p, af(vx(l[j], h[j]), t[0].c)),
            s0 = vx(l[j], l[J]), s1 = vx(h[j], h[J]);
          l[i] = vx(l[i], pl);
          h[i] = vx(h[i], ph);
          l[I] = vx(l[I], pl);
          h[I] = vx(h[I], ph);
          ME(l[i], h[i], l[J], h[J], t[1])
          ME(l[I], h[I], s0, s1, t[2]) if (!INV) l[j] = vx(l[j], l[i]),
                                                 h[j] = vx(h[j], h[i]), l[J] = vx(l[J], l[I]), h[J] = vx(h[J], h[I]);
        }
      }
    }
    UN for (int r = 0; r < 8; r++) {
      V *o = INV ? out + 2 * r : out + QPT(r, M2) * ps + 2 * ((r >> M2) & 1);
      o[0] = l[r];
      o[1] = h[r];
    }
  }
}
template <int INV> static void lowQd(int m2, V *in, long ii, V *out, long ps, long oi, int n, u32 a0) {
  if (m2 == 0)
    lowQ<0, INV>(in, ii, out, ps, oi, n, a0);
  else if (m2 == 1)
    lowQ<1, INV>(in, ii, out, ps, oi, n, a0);
  else
    lowQ<2, INV>(in, ii, out, ps, oi, n, a0);
}
// last stage: cosets of V_14, unit = 64 points; blocks of 64 points are written with streaming stores, read in order
#define PP 256
struct Job {
  u64 ta[16], pb[16][16], c[8];
  u32 q;
};
typedef void FF(const V *, V *, V *, const Job *, const Job *);
extern "C" FF asmFa, asmF000, asmF001, asmF010, asmF011, asmF100, asmF101, asmF110, asmF111, asmF200, asmF201, asmF210,
    asmF211, asmF300, asmF301, asmF310, asmF311;
static FF *const FT[16] = {asmF000, asmF001, asmF010, asmF011, asmF100, asmF101, asmF110, asmF111,
                           asmF200, asmF201, asmF210, asmF211, asmF300, asmF301, asmF310, asmF311};
static void mkjob(Job &y, u32 q) {
  y.q = q;
  int ne = topbit(q) - 8;
  for (int k = 0; k < 4; k++)
    for (int i = 0; i < 8 >> k; i++) {
      y.ta[(8 >> k) + i] = TWE[(q >> (k + 5)) + i].a;
      for (int g = 0; g < 16; g++) {
        u8 t = WE[((q + 16 * g) >> k) + 2 * i];
        y.pb[g][(8 >> k) + i] = MM[k == ne && ne < 2 ? GM[KA][t] : t];
      }
    }
  for (int k = 0; k < 3; k++) y.c[k] = TWE[q >> (k + 1)].b, y.c[3 + k] = TWE[q >> (k + 1)].a ^ TWE[q >> (k + 1)].c;
  y.c[6] = MM[KA];
}
AI void p3(const V *in, V *o, u32 q, const char *pf, long sl = 0) {
  u64 t[36];
  twe(t, q);
  asmL3(in, o, t, pf, sl);
}
// column x = 25*low+lane; a block is 8 parts of 8 points, each in the layout of the layer kernels
AI long cpos(long x, u32 q) {
  int l = x / 25, c = x % 25, r = l & 7, m = topbit(q) - 10;
  return 400 * (l >> 3) + (m < 0 ? 50 * r + 2 * c : 100 * QPT(r, m) + 2 * (r >> m & 1) + 4 * c);
}
AI void p4e(const V *in, V *o, u32 q, const char *pf, long sl = 0) {
  u64 t[36];
  twe(t, q);
  asmLe(in, o, t, pf, sl);
}
template <int M2> AI void p4q(const V *in, V *o, u32 a0, const char *pf, long sl = 0) {
  u64 t[36];
  twe(t, a0);
  for (int k = 0; k <= M2; k++) {
    u32 w = om32((a0 >> k) & ~65535u);
    TW3 x = tw3(w);
    t[24 + k] ^= x.b;
    for (int i = 0; i < 4 >> k; i++) t[8 * k + i] ^= x.a, t[8 * k + 4 + i] ^= x.c;
    if (k < M2) {
      u16 h = w >> 16;
      x = tw3(emul(h, (u16)SG << 8));
      t[27] = x.a;
      t[28] = x.b;
      t[29] = x.c;
      x = tw3(h);
      t[34] = t[24] ^ x.b;
      for (int i = 0; i < 2; i++) t[30 + i] = t[2 * i] ^ x.a, t[32 + i] = t[4 + 2 * i] ^ x.c;
    }
  }
  (M2 ? asmL1 : asmL0)(in, o, t, pf, sl);
}
// product with a constant vector, all tower constants folded into 81 byte vectors
template <int N> AI void cm(const V *x, const V *m, V *o) {
  if constexpr (N == 1)
    o[0] = gm(x[0], m[0]);
  else {
    constexpr int h = N / 2, c = N == 2 ? 1 : N == 4 ? 3 : N == 8 ? 9 : 27;
    V a[h], b[h], s[h];
    cm<h>(x, m, a);
    cm<h>(x + h, m + c, b);
    UN for (int i = 0; i < h; i++)
      o[i] = vx(a[i], b[i]), s[i] = vx(x[i], x[h + i]);
    cm<h>(s, m + 2 * c, b);
    UN for (int i = 0; i < h; i++)
      o[h + i] = vx(a[i], b[i]);
  }
}
static u128 TC[5];
static void cex(u128 b, int lv, u8 *o, int &n) {
  if (!lv) {
    o[n++] = b;
    return;
  }
  int h = 4 << lv;
  u128 lo = b & (((u128)1 << h) - 1), hi = b >> h;
  cex(lo, lv - 1, o, n);
  cex(tmul(hi, TC[lv]), lv - 1, o, n);
  cex(lo ^ hi, lv - 1, o, n);
}
static V FP1[64], CB1[2][4], CE[9];
static void r1_init() {
  LT2P.init(T2P);
  LP2T.init(P2T);
  u8 t[64];
  for (int r = 0; r < 64; r++) {
    for (int i = 0; i < 64; i++) t[i] = (((i >> 5) | ((i & 31) << 1)) - r) & 63;
    FP1[r] = _mm512_loadu_si512(t);
  }
  for (int l = 0; l < 4; l++) CB1[0][l] = CB[l], CE[5 + l] = CB1[1][l] = AF(CB[l], VSG), CE[1 + l] = FP1[RHO[SRCT[l]]];
  CE[0] = VSG;
  for (int l = 1; l <= 4; l++) {
    u128 y = (u128)1 << (4 << l);
    TC[l] = tmul(y, y) ^ y;
  }
}
// weights, or a blob with one array for each quad
struct Sink {
  const V *wm;
  V *out;
  long qs;
};
NI void cma(const V *RS a, const V *RS m, V *RS acc) {
  V b[16];
  cm<16>(a, m, b);
  UN for (int i = 0; i < 16; i++)
    acc[i] = vx(acc[i], b[i]);
}
NI void accum(const V *RS g, const V *RS m, V *RS acc) {
  V a[16], b[16];
  UN for (int i = 0; i < 16; i++) {
    V x = g[2 * i], y = g[2 * i + 1];
    a[i] = vx(_mm512_shuffle_i64x2(x, y, 0x44), _mm512_shuffle_i64x2(x, y, 0xee));
  }
  UN for (int s = 0; s < 4; s++) {
    UN for (int i = 0; i < 8; i++)
      b[2 * i] = _mm512_unpacklo_epi8(a[i], a[i + 8]), b[2 * i + 1] = _mm512_unpackhi_epi8(a[i], a[i + 8]);
    UN for (int i = 0; i < 16; i++)
      a[i] = b[i];
  }
  if (!m) {
    UN for (int i = 0; i < 16; i++)
      _mm512_stream_si512(acc + i, a[i]);
    return;
  }
  cm<16>(a, m, b);
  UN for (int i = 0; i < 16; i++)
    acc[i] = vx(acc[i], b[i]);
}
template <int P> AI void pack1(const V *RS A, const V *RS D, int q, const V *cb, V *o) {
  V ix[4];
  const V *a[4], *d[4];
  UN for (int l = 0; l < 4; l++) {
    int s = SRCT[4 * q + l];
    ix[l] = FP1[RHO[s]];
    a[l] = A + P * s;
    d[l] = D + P * (s % 5);
  }
  UN for (int e = 0; e < P; e++) {
    V t[4];
    UN for (int l = 0; l < 4; l++)
      t[l] = gm(_mm512_permutexvar_epi8(ix[l], vx(a[l][e], d[l][e])), cb[l]);
    o[e] = vx(x3(t[0], t[1], t[2]), t[3]);
  }
}
NI void linE(const V *RS A, const V *RS D, V *RS o) {
  V d[10];
  UN for (int i = 0; i < 10; i++)
    d[i] = D[i];
  UN for (int i = 0; i < 25; i++) {
    const int q = SRC(i % 5, i / 5);
    UN for (int e = 0; e < 2; e++)
      o[2 * i + e] = rot(vx(A[2 * q + e], d[2 * (q % 5) + e]), RHO[q]);
  }
}
struct alignas(64) T1 {
  V S[400], S2[400], O[104], DD[56], g[5 * 32];
  V *tmp, *t2, *PB;
};
struct R1 {
  int nl, mb, dom, nq, T, R, k;
  Pool *pl;
  T1 *tk;
  V *S = 0, *B = 0, *ACC = 0;
  size_t sS = 0, sB = 0, sA = 0;
  int sch[6], ns = 0, hb = 4;
  u64 lam[256];
  R1(int nl_, int mb_, int dom_, int nq_, int R_, Pool *p)
      : nl(nl_), mb(mb_), dom(dom_), nq(nq_), T(p->T), R(R_), pl(p) {
    tk = (T1 *)big(sizeof(T1) * T);
    for (int i = 0; i < T; i++)
      tk[i].tmp = (V *)big(4 << 20), tk[i].t2 = (V *)big(2 << 20), tk[i].PB = tk[i].t2 + (1 << 14);
    k = 0;
    while ((1 << k) < R) k++;
    if (R > 128) {
      puts("gate: n1 <= 128");
      exit(1);
    }
    if (nl == 11 && R > 16) {
      if (k < 6) k = 6;
      sch[ns++] = 14 - k;
    }
    sch[ns++] = nl;
    for (int r = 1; r < R; r++) {
      u8 n = 1, d = 1;
      for (int s = 1; s < R; s++)
        if (s != r) n = GM[n][WE[s]], d = GM[d][WE[s] ^ WE[r]];
      int i = 1;
      while (GM[d][i] != 1) i++;
      lam[r] = MM[GM[n][i]];
    }
  }
  void need(V *&p, size_t &have, size_t n) {
    if (n > have) {
      if (p) munmap(p, have * 64);
      p = (V *)big(n * 64);
      have = n;
    }
  }
  void cross(V *p, long c, int ch, const V *z) { ::cross(p, c, ch, k, R, lam, z, !!z); }
  void sink(T1 &K, const Sink *s, u32 qm, long t) {
    for (u32 m = qm; m; m &= m - 1) {
      int q = __builtin_ctz(m);
      if (s->out)
        accum(K.g + 32 * q, 0, s->out + q * s->qs + 16 * t);
      else
        accum(K.g + 32 * q, s->wm + 81 * q, ACC + 16 * t);
    }
  }
  // layers j0..nl of one point and packing; s is kept if alt differs
  inline void endE(T1 &K, V *s, V *alt, int j0, u32 qm, V *g, const void *pf, long sl) {
    V *A = asmE0(s, K.O, RCE + 12 + j0, nl - j0, ROT, CE, pf, sl, alt, qm == 1 ? 2 : 0, g);
    if (qm != 1)
      for (u32 m = qm; m; m &= m - 1) {
        int q = __builtin_ctz(m);
        pack1<2>(A, A == K.O ? alt : K.O, q, CB1[1], g + 32 * q);
      }
  }
  // first stage on a coset of V_7 above 2^11 (unit q of 8 points): S0 = [index][lane]; mid: stop at layer j for the
  // inverse; o = its output
  template <int CB, int NT> void first(T1 &K, const V *S0, u32 q, int j, int mid, const Sink *WM, u32 qm, V *o) {
    int mu = topbit(q) - 8;
    (mu > 2    ? mix_<0, 3, 0, 0, 1, 1>
     : mu == 2 ? mix_<1, 2, 0, 0, 1, 1>
     : mu == 1 ? mix_<2, 1, 0, 0, 1, 1>
               : mix_<3, 0, 0, 0, 1, 1>)((V *)S0, 0, K.PB, 0, 0, mu > 3 ? q - (q & 16) / 2 : q);
    for (u32 s = 0; s < 8; s++) {
      u32 bk = q / 2 + s, a0 = ((bk >> mu) << (mu + 4)) | ((bk & ((1u << mu) - 1)) << 3);
      V *b = K.PB + 400 * s, *g = K.g + 16 * (s & 1);
      u64 t[36];
      twe(t, a0);
      asmLe(b, b, t, (char *)ROT, 0);
      for (int r = 0; r < 8; r++) {
        V *x = b + 50 * r;
        if (mid) asmE0(x, K.O, RCE + 12, j, ROT, CE, ROT, 0, j & 1 ? x : K.O + 52, 1, x);
        endE(K, x, K.O + 52, mid ? j : 0, qm, g + 2 * r, ROT, 0);
      }
      if (mid) asmLi(b, b, t, (char *)ROT, 0);
      if (s & 1) sink(K, WM, qm, bk / 2);
    }
    if (mid)
      (mu == 2   ? mix_<1, 2, 1, NT, 1, CB>
       : mu == 1 ? mix_<2, 1, 1, NT, 1, CB>
                 : mix_<3, 0, 1, NT, 1, CB>)(o, 0, K.PB, 0, 0, q);
  }
  void task(T1 &K, V *Bv, u32 t, int j0, int j1, const Sink *WM, u32 qm, int on, int pf) {
    const long BS = 400;
    int n = j1 - j0, last = j1 == nl;
    const V *rc = RCE + 12 + j0;
    if (t < 64) {
      for (u32 u = 4 * t; u < 4 * t + 4; u++) {
        V *g = K.g + 8 * (u & 3), *b = Bv + u * BS;
        if (u < 1u << (j1 - 3) || u >= (u32)R << (j1 - 3)) {
          for (int q = 0; q < nq; q++)
            for (int i = 0; i < 8; i++) g[32 * q + i] = ZV;
          continue;
        }
        int m = topbit(8 * u) - 8, M = m < 0 ? 0 : 1 << m;
        low8<0, 1>(b, 8 * u, 25);
        for (int i = 0; i < 8; i++)
          if (!(i & M)) {
            for (int c = 0; c < 25; c++) K.S[2 * c] = b[16 * c + i], K.S[2 * c + 1] = M ? b[16 * c + i + M] : ZV;
            V *A = asmE0(K.S, K.O, rc, n, ROT, &VSG, NOPF, 0, K.S), *D = A == K.S ? K.O : K.S;
            if (last)
              for (int q = 0; q < nq; q++) {
                V o[2];
                pack1<2>(A, D, q, CB1[1], o);
                g[32 * q + i + M] = o[1];
                g[32 * q + i] = o[0];
              }
            else {
              linE(A, D, K.S2);
              for (int c = 0; c < 25; c++) b[16 * c + i + M] = K.S2[2 * c + 1], b[16 * c + i] = K.S2[2 * c];
            }
          }
        if (!last) low8<1, 1>(b, 8 * u, 25);
      }
    } else
      for (u32 bk = 2 * t; bk < 2 * t + 2; bk++) {
        int mu = topbit(bk) - 7;
        u32 a0 = ((bk >> mu) << (mu + 4)) | ((bk & ((1u << mu) - 1)) << 3);
        V *b = Bv + (128 + bk) * BS, *g = K.g + 16 * (bk & 1);
        if (mu < 5) {
          pass_<3, 0, 0, 0>(b, 2, 16, K.S, 50, 2, 25, a0);
          for (int r = 0; r < 8; r++) {
            V *s = K.S + 50 * r, *A = asmE0(s, K.O, rc, n, ROT, &VSG, NOPF, 0, s), *D = A == s ? K.O : s;
            if (last) {
              for (u32 m = qm; m; m &= m - 1) {
                int q = __builtin_ctz(m);
                pack1<2>(A, D, q, CB1[1], g + 32 * q + 2 * r);
              }
            } else
              linE(A, D, K.S2 + 50 * r);
          }
          if (!last) pass_<3, 0, 1, 0>(K.S2, 50, 2, b, 2, 16, 25, a0);
          if (on)
            for (int r = 0; r < 8; r++) {
              V *s = K.S2 + 50 * r, *A = asmE0(s, K.O, RCE + 12 + j1, nl - j1, ROT, &VSG, NOPF, 0, s),
                *D = A == s ? K.O : s;
              for (u32 m = qm; m; m &= m - 1) {
                int q = __builtin_ctz(m);
                pack1<2>(A, D, q, CB1[1], g + 32 * q + 2 * r);
              }
            }
        } else {
          int m2 = mu - 5;
          lowQd<0>(m2, b, 16, K.S, 100, 4, 25, a0);
          for (int r = 0; r < 4; r++) {
            V *A = asmQ0(K.S + 100 * r, K.O, RCK + 12 + j0, n, ROT, CQ, K.DD, NOPF);
            int r0 = ((r >> m2) << (m2 + 1)) | (r & ((1 << m2) - 1)), r1 = r0 + (1 << m2);
            for (u32 m = qm; m; m &= m - 1) {
              int q = __builtin_ctz(m);
              V o[4], *h = g + 32 * q;
              pack1<4>(A, K.DD, q, CB1[0], o);
              h[2 * r0] = o[0];
              h[2 * r0 + 1] = o[1];
              h[2 * r1] = o[2];
              h[2 * r1 + 1] = o[3];
            }
          }
        }
      }
    if (last || on) sink(K, WM, qm, t);
  }
  enum { SQ = 128 * BKS };
  Job jb[16];
  int nb = 2, ip = 0, quo = 0, dc = 0;
  struct Grp;
  template <class Z> void block(T1 &K, const V *in, u32 bb, int j0, const Z &z, PQ &Q) {
    int n = nl - j0, mu = topbit(bb) - 4;
    u32 a0 = ((bb >> (mu - 3)) << (mu + 4)) | ((bb & ((1u << (mu - 3)) - 1)) << 6);
    V *PB = ip ? (V *)in : K.PB;
    {
      const char *pf = Q.get(0);
      p3(in, PB, a0 >> 3, pf, Q.sl);
    }
    for (int s = 0; s < 8; s++, a0 += 8) {
      V *b = PB + 400 * s;
      V *g = K.g + 16 * (s & 1);
      const char *pf = Q.get(0);
      if (mu < 5) {
        p4e(b, b, a0, pf, Q.sl);
        for (int r = 0; r < 8; r++) {
          pf = Q.get(16 * PFE * n);
          endE(K, b + 50 * r, b + 50 * r, j0, z.qm, g + 2 * r, pf, Q.sl);
        }
      } else {
        int m2 = mu - 5;
        if (m2 == 0)
          p4q<0>(b, b, a0, pf, Q.sl);
        else
          p4q<1>(b, b, a0, pf, Q.sl);
        for (int r = 0; r < 4; r += 2) {
          V *res[4];
          pf = Q.get(64 * PFE * n);
          asmQ2(b + 100 * r, K.O, RCK + 12 + j0, n, ROT, CQ, K.DD, pf, b + 100 * r + 100, res, Q.sl);
          for (int e = 0; e < 2; e++) {
            int r0 = (((r + e) >> m2) << (m2 + 1)) | ((r + e) & ((1 << m2) - 1)), r1 = r0 + (1 << m2);
            for (u32 m = z.qm; m; m &= m - 1) {
              int q = __builtin_ctz(m);
              V o[4], *h = g + 32 * q;
              pack1<4>(res[2 * e], res[2 * e + 1], q, CB1[0], o);
              h[2 * r0] = o[0];
              h[2 * r0 + 1] = o[1];
              h[2 * r1] = o[2];
              h[2 * r1 + 1] = o[3];
            }
          }
        }
      }
      if (s & 1) sink(K, &z.sk, z.qm, 4L * bb + s / 2);
    }
  }
  struct Grp {
    V WM[5 * 81], S0[25 * 256], S1[25 * 128];
    u64 X[128][26], Z0[25];
    Sink sk;
    u32 qm;
    V *S;
  } *gr = 0; // ring of four
  void col(const Grp &g, long x, int j) {
    V z = _mm512_maskz_set1_epi8(g.Z0[x % 25], 1);
    cross(g.S + x * PP, 1 << (j - 6), 1 << (j - 6), x < 25 ? &z : 0);
  }
  void ginit(T1 &K, Grp &g, int c) {
    V *a = K.tmp;
    for (int r = 0; r < 128; r++)
      for (int e = 0; e < 2; e++) a[2 * r + e] = r < R ? _mm512_maskz_set1_epi8(g.X[r][2 * c + e], 1) : ZV;
    itft(a, 2, 2, k, 0, R);
    for (int e = 0; e < 2 && 2 * c + e < 25; e++)
      for (int r = 0; r < 256; r++) {
        V y = r < R ? a[2 * r + e] : ZV;
        g.S0[((2 * c + e) << 8) + r] = y;
        if (r < 128) g.S1[25 * r + 2 * c + e] = y;
      }
  }
  // first stage on the coset x of V_8 in a private buffer; units in [hi,h2) run all layers
  void stageA(T1 &K, Grp &g, u32 x, int j) {
    const long BS = 400;
    int j1 = j ? j : nl, m = j - 3, cc = j ? 1 << (j - 6) : 0;
    u32 lo = 1 << (j1 - 3), hi = R << (j1 - 3), h2 = j ? 2048 : hi, q0 = 32 * x, qm = g.qm;
    V *S = g.S;
    const Sink *WM = &g.sk;
    if (j && q0 >= 256) {
      for (u32 q = q0; q < q0 + 32; q += 16)
        if (j == 7)
          first<PP, 1>(K, g.S1, q, j, q < hi, WM, qm, S + q / 8);
        else
          first<4, 0>(K, g.S1, q, j, q < hi, WM, qm, K.tmp + (q >> 3 & 2));
      if (j == 8 && q0 < hi) {
        V m = S1(MM[(u8)WE[q0 >> 4]]), *a = K.tmp, *o = S + q0 / 8;
        for (int c = 0; c < 1600; c++, a += 4, o += PP) {
          V y0 = vx(a[0], a[2]), y1 = vx(a[1], a[3]);
          st<1>(o, vx(a[0], AF(y0, m)));
          st<1>(o + 1, vx(a[1], AF(y1, m)));
          st<1>(o + 2, y0);
          st<1>(o + 3, y1);
        }
      }
      return;
    }
    V *Bv = K.PB - (q0 < 256 ? q0 : 128 + (long)(q0 >> 1)) * BS;
    int n0 = k < 3 ? 0 : k - 3;
    if (q0 >= 256 && n0 < topbit(q0) - 7) n0 = topbit(q0) - 7;
    for (int c = 0; c < 25; c++) {
      UP u{Bv + 16 * c, BS, 4, 0, 1, lo, h2, K.t2};
      for (u32 q = q0; q < q0 + 32; q += 1u << n0) u.fwd<0>(n0, g.S0 + 256 * c, K.tmp, q);
    }
    for (u32 u = q0 / 4; u < q0 / 4 + 8; u++)
      if (4 * u + 4 > lo && 4 * u < h2) task(K, Bv, u, 0, j1, WM, qm, 0, 0);
    if (j)
      for (int c = 0; c < 25; c++) {
        UP u{Bv + 16 * c, BS, 4, 0, 1, 0, 0, K.t2};
        for (u32 a = q0 >> m; a < (q0 + 32) >> m && a < R; a++)
          if (a) {
            u.inv(m, K.tmp, a << m);
            V *o = S + c * PP + a * cc;
            for (int l = 0; l < 64; l++)
              for (int i = 0; i < cc; i++) _mm512_stream_si512(o + 25 * l * PP + i, K.tmp[64 * i + l]);
          }
      }
  }
  // a step: ni set-up tasks of group gi, first-stage tasks [a0,a1) of group ga, then the blocks of the step before and
  // the columns of group gf (jobs [j0,j0+nf))
  struct Step {
    int gi, ga, a0, a1, gf, j0, nf, nb, nt;
    std::atomic<int> nx, dn, cn;
  };
  void blocks(T1 &K, Step *st, int s, int H, int j) {
    Step &z = st[s], &p = st[s - 1];
    int n0 = z.nt - z.nb, c0, c1, x = z.nx++;
    V *Bz = B + (long)(~s & 1) * H * SQ, *By = B + (long)(s & 1) * H * SQ;
    const Job *y = jb + z.j0;
    Grp &f = gr[z.gf & 3], &r = gr[p.gf & 3];
    COLS C{&z.cn, T, 25};
    // first-stage tasks on one coset add into the same words, so they wait for the last step that had it
    int back = z.a0 < p.a1 && p.a0 < z.a1 ? 1 : 2;
    for (; x < n0; x = z.nx++) {
      if (s > 1)
        while (st[s - back].dn.load() < T) __builtin_ia32_pause();
      if (x < (z.gi >= 0))
        setup(K, z.gi, j, 1);
      else
        stageA(K, gr[z.ga & 3], z.a0 + x - (z.gi >= 0), j);
    }
    while (p.dn.load() < T) __builtin_ia32_pause();
    for (x -= n0;;) {
      int nx = x < z.nb ? z.nx++ - n0 : x;
      C.take(x < z.nb ? z.nb : 0, c0, c1);
      if (x >= z.nb && c0 == c1) break;
      if (x < z.nb) {
        PQ Q(K.PB);
        {
          if (nx < z.nb) Q.add(Bz + (long)nx * BKS, 204800, 4);
          if (c1 > c0) Q.add(f.S + c0 * PP, 64 * PP * (c1 - c0), 4);
        }
        u32 bb = jb[p.j0].q / 2 + x;
        if (!r.sk.out)
          for (int e = 0; e < 64; e++) _mm_prefetch((char *)(ACC + 64L * bb + e), _MM_HINT_T1);
        block(K, Bz + (long)x * BKS, bb, j, r, Q);
      }
      if (c1 > c0) {
        int par = 0;
        if (!z.j0) col(f, c0, j);
        asmFa(f.S + c0 * PP, K.t2, 0, 0, y);
        for (long c = c0; c < c1; c++)
          for (int h = 0; h < z.nf; h++, par ^= 1) {
            int m = h + 1 < z.nf;
            if (x >= z.nb)
              for (int e = h * PP / z.nf; e < (h + 1) * PP / z.nf; e++)
                _mm_prefetch((char *)(f.S + (c + 2) * PP + e), _MM_HINT_T1);
            if (!z.j0 && !m && c + 1 < c1) col(f, c + 1, j);
            FT[4 * (11 - topbit(y[h].q)) + 2 * par + (m || c + 1 < c1)](
                f.S + (c + !m) * PP, K.t2, By + (long)h * SQ + cpos(c, y[h].q), y + h, y + (m ? h + 1 : 0));
          }
      }
      x = nx;
    }
    _mm_sfence();
    z.dn++;
  }
  const u8 *x_;
  const u128 *w_;
  V *po_;
  int nqg_;
  std::vector<long> gl;
  std::vector<u128> pz;
  void setup(T1 &K, int i, int j, int all) {
    long g = gl[i];
    Grp &r = gr[i & 3];
    int J = 2 * nq;
    for (int e = 0; e < R; e++) bload(x_ + (g * R + e) * mb, mb, dom, r.X[e]);
    u64 b[25];
    memcpy(b, r.X[0], 200);
    for (int e = 0; e < nl; e++) {
      if (e == j) memcpy(r.Z0, b, 200);
      bstep(b, RC24[12 + e]);
    }
    u128 v[10];
    bpack(b, nq, v);
    V *o = po_ ? po_ + g * bsz(nqg_) : 0;
    if (o)
      memset(o, 0, 256), memcpy(o, v, 32 * nqg_);
    else
      for (int e = 0; e < J; e++) pz[i] ^= kmul(v[e], w_[g * J + e]);
    r.sk = {r.WM, o ? o + 4 - 16 * t0_() : 0, qs_()};
    r.qm = o ? (1 << nqg_) - 1 : wexp(w_ + g * J, r.WM);
    r.S = S + i % 3 * 1602L * PP;
    if (all)
      for (int c = 0; c < 13; c++) ginit(K, r, c);
  }
  long t0_() { return (1L << nl) / 32; }
  long qs_() { return 16 * ((((long)R << nl) + 31) / 32 - t0_()); }
  long bsz(int n) { return 4 + n * qs_(); } // blob: 4 vectors of header (packed values at node 0), then the arrays
  u32 wexp(const u128 *w, V *WM) {
    u32 qm = 0;
    for (int q = 0; q < nq; q++)
      if (w[2 * q] | w[2 * q + 1]) {
        qm |= 1 << q;
        u8 e[2][81];
        for (int i = 0; i < 2; i++) {
          int c = 0;
          cex(p2t(w[2 * q + i]), 4, e[i], c);
        }
        for (int i = 0; i < 81; i++)
          WM[81 * q + i] = _mm512_mask_set1_epi8(_mm512_set1_epi8(e[0][i]), 0xffff0000ffff0000ULL, e[1][i]);
      }
    return qm;
  }
  // p[R<<nl] coefficients; one extension at layer j (0: none); with an extension, j is 7 or 8 and k+j = 14
  void run(long G, const u8 *x, const u128 *w, u128 *p, V *po = 0, int nqg = 0, long Gp = 0, const V *const *pb = 0,
           const u128 *wp_ = 0) {
    int J = 2 * nq, j = ns > 1 && nl == 11 ? sch[0] : 0, mu = k + j;
    if (j && (mu != 14 || j < 7 || j > 8)) {
      puts("gate: bad schedule");
      exit(1);
    }
    long NP = (long)R << nl, NT_ = (NP + 31) / 32;
    int H = hb;
    if (!gr) gr = (Grp *)big(4 * sizeof(Grp));
    need(S, sS, std::max((size_t)(j ? 4806 * PP : 0), (size_t)NP / 4 + 64));
    need(B, sB, j ? (size_t)2 * H * SQ : 0);
    need(ACC, sA, 16 * NT_);
    u128 p0 = 0;
    if (!po) {
      V *W = (V *)aligned_alloc(64, 64 * 81 * (Gp * nq + 1));
      std::vector<u32> qp(Gp);
      pl->run(Gp, [&](long g, int) { qp[g] = wexp(wp_ + g * J, W + 81 * nq * g) & ((1 << nqg) - 1); });
      for (long g = 0; g < Gp; g++)
        for (int i = 0; i < 2 * nqg; i++) p0 ^= kmul(((const u128 *)pb[g])[i], wp_[g * J + i]);
      pl->run((NT_ + 15) / 16, [&](long i, int) {
        long a = 16 * i, b = std::min(a + 16, NT_);
        memset(ACC + 16 * a, 0, 1024 * (b - a));
        a = std::max(a, t0_());
        for (long g = 0; g < Gp; g++)
          for (u32 m = qp[g]; m; m &= m - 1) {
            int q = __builtin_ctz(m);
            const V *s = pb[g] + 4 + q * qs_() - 16 * t0_(),
                    *n = pb[g + 1 < Gp ? g + 1 : 0] + 4 - 16 * t0_() + (g + 1 < Gp ? 0 : 256);
            for (long t = a; t < b; t++) {
              UN for (int e = 0; e < 16; e++)
                _mm_prefetch((char *)(n + 16 * t + e), _MM_HINT_T1);
              cma(s + 16 * t, W + 81 * (nq * g + q), ACC + 16 * t);
            }
          }
      });
      free(W);
    }
    x_ = x;
    w_ = w;
    po_ = po;
    nqg_ = nqg;
    gl.clear();
    for (long g = 0; g < G; g++) {
      u128 o = !!po;
      if (!po)
        for (int i = 0; i < J; i++) o |= w[g * J + i];
      if (o) gl.push_back(g);
    }
    int n_ = gl.size(), a0 = j ? j - 7 : (1 << nl) >> 8, nd = std::max(0, std::min(dc, ((32 * R - 1) >> 8) - 2)),
        a1 = j ? 64 + 64 * nd : (NP + 255) >> 8;
    pz.assign(n_, 0);
    for (int i = 0; i < n_ && (!j || !i); i++) {
      setup(tk[0], i, j, 0);
      pl->run(13, [&](long c, int t) { ginit(tk[t], gr[i & 3], c); });
      if (!j) pl->run(a1 - a0, [&](long x, int t) { stageA(tk[t], gr[i & 3], a0 + x, 0); });
    }
    if (j && n_) {
      int nc = ((32 * R - 1) >> 8) - nd, sg = std::max(2, (nc + H - 1) / H), ns_ = n_ * sg + 3;
      if (sg > nc) {
        puts("gate: schedule");
        exit(1);
      }
      for (int c = 0; c < nc; c++) mkjob(jb[c], 256 * (c + nd + 1));
      Step *st = new Step[ns_]();
      st[0].dn = T;
      st[1].gi = n_ > 1 ? 1 : -1;
      st[1].a0 = a0;
      st[1].a1 = a1;
      for (int s = 2; s < ns_; s++) {
        int g = (s - 2) / sg, e = (s - 2) % sg;
        Step &z = st[s], &p = st[s - 1];
        z.gi = e == sg - 2 && g + 2 < n_ ? g + 2 : -1;
        z.ga = g + 1;
        if (g + 1 < n_ && (g || e))
          z.a0 = a0 + (a1 - a0) * (e - !g) / (sg - !g), z.a1 = a0 + (a1 - a0) * (e + 1 - !g) / (sg - !g);
        z.gf = g;
        if (g < n_) z.j0 = nc * e / sg, z.nf = nc * (e + 1) / sg - z.j0;
        z.nb = p.nf ? std::min(128 * p.nf, 16 * R - 128 * (p.j0 + nd + 1)) : 0;
      }
      for (int s = 1; s < ns_; s++)
        st[s].nt = (st[s].gi >= 0) + st[s].a1 - st[s].a0 + st[s].nb, st[s].cn = st[s].nf ? 0 : 1600;
      std::atomic<int> id{0};
      pl->run(T, [&](long, int t) {
        id++;
        while (id.load() < T) __builtin_ia32_pause();
        for (int s = 1; s < ns_; s++) blocks(tk[t], st, s, H, j);
      });
      delete[] st;
    }
    for (u128 v : pz) p0 ^= v;
    if (po) return;
    long c = 1L << nl, cz = c / 4;
    u128 *A = (u128 *)S; // interpolation of the sum, one coset of V_nl a task; then 16 bytes a coefficient
    pl->run(R - 1, [&](long r, int th) {
      T1 &K = tk[th];
      r++;
      long t0 = r * c / 32, t1 = ((r + 1) * c + 31) / 32;
      V *Bv = K.tmp + 8192 - 16 * (t0 < 64 ? 4 * t0 : 128 + 2 * t0);
      for (long t = t0; t < t1; t++) {
        V a[16], b[16];
        UN for (int i = 0; i < 16; i++)
          a[i] = ACC[16 * t + i];
        UN for (int s = 0; s < 4; s++) {
          UN for (int i = 0; i < 8; i++)
            b[2 * i] = _mm512_unpacklo_epi8(a[i], a[i + 8]), b[2 * i + 1] = _mm512_unpackhi_epi8(a[i], a[i + 8]);
          UN for (int i = 0; i < 16; i++)
            a[i] = b[i];
        }
        UN for (int i = 0; i < 16; i++) {
          V y = vx(a[i], _mm512_shuffle_i64x2(a[i], a[i], 0xb1)),
            *o = t < 64 ? Bv + 16 * (4 * t + (i >> 2)) + 2 * (i & 3) : Bv + 16 * (128 + 2 * t) + 2 * i;
          o[0] = y;
          o[1] = _mm512_shuffle_i64x2(y, y, 0x4e);
        }
        if (t < 64) {
          for (u32 u = 4 * t; u < 4 * t + 4; u++)
            if (u) low8<1, 0>(Bv + 16 * u, 8 * u, 1);
        } else
          for (u32 bk = 2 * t; bk < 2 * t + 2; bk++) {
            int mu = topbit(bk) - 7;
            u32 a0 = ((bk >> mu) << (mu + 4)) | ((bk & ((1u << mu) - 1)) << 3);
            V *b = Bv + 16 * (128 + bk);
            if (mu < 5)
              pass_<3, 0, 1, 0>(b, 2, 16, b, 2, 16, 1, a0);
            else
              lowQd<1>(mu - 5, b, 0, b, 0, 0, 1, a0);
          }
      }
      UP u{Bv, 16, 4, 0, 0, 0, 0, K.t2};
      u.inv(nl - 3, K.tmp, r << (nl - 3));
      for (long i = 0; i < c; i++) A[r * c + i] = *(u128 *)(K.tmp + i);
    });
    u128 d = p2t(p0), I[128] = {1};
    kitft(I, 1, k, 0, R);
    lin8v(LP2T, I, I, R);
    int ch = cz < 4 ? cz : 4;
    pl->run(cz / ch, [&](long o, int th) {
      V *a = tk[th].tmp, *s = S + o * ch;
      for (int r = 1; r < R; r++)
        for (int e = 0; e < ch; e++) a[ch * r + e] = s[r * cz + e];
      cross(a, ch, ch, 0);
      for (int r = 0; r < R; r++)
        for (int e = 0; e < ch; e++) s[r * cz + e] = a[ch * r + e];
    });
    d ^= A[0];
    for (int r = 0; r < R; r++) A[r * c] ^= (u128)_mm_gf2p8mul_epi8((__m128i)d, _mm_set1_epi8((u8)I[r]));
    long n = NP;
    if (quo) {
      memset(A + n, 0, 4096);
      for (int a = 7, base = 0; a >= 0; a--)
        if (R >> a & 1) {
          long s = 1L << a, M = (n + s - 1) >> a;
          u8 t = WE[base >> a]; // y X_j = X_(j+1) + sum_(i<trailing ones of j) X_(j-2^i+1)
          if (a < 2) {
            __m128i *u = (__m128i *)A, m = _mm_set1_epi8(t);
            for (long j = M - 2; j >= 0; j--)
              for (int e = 0; e < s; e++) {
                __m128i q = u[(j + 1) * s + e];
                u[j * s + e] ^= _mm_gf2p8mul_epi8(q, m);
                for (int i = 0; j >> i & 1; i++) u[(j - (1L << i) + 1) * s + e] ^= q;
              }
          } else {
            long z = s / 4, w = z < 4 ? z : 4;
            pl->run(z / w, [&](long b, int) {
              V *u = (V *)A + b * w, m = S1(MM[t]), m1 = S1(MM[t ^ 1]);
              for (long j = M - 2; j >= 0; j--)
                for (int e = 0; e < w; e++) {
                  V q = u[(j + 1) * z + e];
                  u[j * z + e] = vx(u[j * z + e], AF(q, j & 1 ? m1 : m));
                  if ((j & 3) == 3)
                    for (int i = 1; j >> i & 1; i++) u[(j - (1L << i) + 1) * z + e] ^= q;
                }
            });
          }
          A += s;
          n -= s;
          base += s;
        }
    }
    pl->run((n + 4095) / 4096,
            [&](long b, int) { lin8v(LT2P, A + 4096 * b, p + 4096 * b, std::min(4096L, n - 4096 * b)); });
    memset(p + n, 0, 16 * (NP - n));
  }
};
