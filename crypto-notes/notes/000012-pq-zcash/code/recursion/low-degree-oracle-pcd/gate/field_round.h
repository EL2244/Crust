// field_round.h: round over K rows
#pragma once
#include "transform.h"
#include "pool.h"
#include <algorithm>
#include <x86intrin.h>
#define PAD 8
static V CB[4], FP[64]; // CB[l]: eps factor by lane and parity; FP[r]: rotation then reorder (bit5=u0, bit4=u4,
                        // bit3=u3, bit2=u2, bit1=u1, bit0=j)
static u8 FZ[64];
static void pk_init() {
  u8 t[64];
  for (int i = 0; i < 64; i++) FZ[i] = (i >> 5) | (i & 30) | ((i & 1) << 5);
  for (int r = 0; r < 64; r++) {
    for (int i = 0; i < 64; i++) t[i] = (FZ[i] - r) & 63;
    FP[r] = _mm512_loadu_si512(t);
  }
  for (int l = 0; l < 4; l++) {
    u8 b = GM[l & 1 ? (u8)CANT[1] : 1][l & 2 ? (u8)CANT[2] : 1];
    for (int i = 0; i < 64; i++) t[i] = i >> 5 ? GM[b][(u8)CANT[4]] : b;
    CB[l] = _mm512_loadu_si512(t);
  }
}
// o += y_N * w on 16 planes
template <int N> AI void may(V *o, const V *w) {
  const V ka = VKA, sg = VSG, s2 = VS2;
  if (N == 1) UN
    for (int i = 0; i < 16; i += 2) o[i] = vx(o[i], AF(w[i + 1], ka)), o[i + 1] = x3(o[i + 1], w[i], w[i + 1]);
  if (N == 2) UN
    for (int i = 0; i < 16; i += 4)
      o[i] = vx(o[i], w[i + 3]), o[i + 1] = vx(o[i + 1], AF(vx(w[i + 2], w[i + 3]), sg)),
      o[i + 2] = x3(o[i + 2], w[i], w[i + 2]), o[i + 3] = x3(o[i + 3], w[i + 1], w[i + 3]);
  if (N == 3) UN
    for (int i = 0; i < 16; i += 8) {
      const V *z = w + i + 4;
      V t = AF(vx(z[0], z[2]), sg);
      o[i] = vx(o[i], AF(z[2], sg));
      o[i + 1] = vx(o[i + 1], AF(z[3], sg));
      o[i + 2] = vx(x3(o[i + 2], t, z[1]), z[3]);
      o[i + 3] = vx(o[i + 3], t);
      UN for (int k = 0; k < 4; k++)
        o[i + 4 + k] = x3(o[i + 4 + k], w[i + k], z[k]);
    }
  if (N == 4) {
    const V *z = w + 8;
    V t = AF(z[4], s2);
    o[0] = x3(o[0], t, AF(z[5], sg));
    o[1] = vx(o[1], t);
    t = AF(z[6], s2);
    o[2] = x3(o[2], t, AF(z[7], sg));
    o[3] = vx(o[3], t);
    t = AF(vx(z[0], z[4]), sg);
    V u = x3(t, z[1], z[5]);
    o[4] = x3(o[4], u, AF(vx(z[2], z[6]), sg));
    o[5] = x3(o[5], t, AF(vx(z[3], z[7]), sg));
    o[6] = vx(o[6], u);
    o[7] = vx(o[7], t);
    UN for (int k = 0; k < 8; k++)
      o[8 + k] = x3(o[8 + k], w[k], z[k]);
  }
}
// last linear step and lane packing: g[128*q+p]; plane p of the state is at p^o, lanes in natural order
typedef void PF_(const V *, V *, const V *, const V *, int, const V *);
extern "C" PF_ asmP1, asmP2, asmP3, asmP4, asmP5;
static V PC[5], MY0;
AI void packK(V *A, int o, const V *rc, int nq, V *g) {
  static PF_ *const f[5] = {asmP1, asmP2, asmP3, asmP4, asmP5};
  f[nq - 1](A + o, g, FP, rc, 8, PC);
  f[nq - 1](A + (o ^ 8), g + 8, FP, PC + 4, 8, PC);
}
AI void linK(V *A, int o, const V *rc) {
  asmT(A + o, A + o, ROT, rc, 8);
  asmT(A + (o ^ 8), A + (o ^ 8), ROT, ROT + 64, 8);
}
template <int INV, int NT> NI void p4k(const V *in, V *o, long os, long oi, u32 a0, const char *pf, long sl = 0) {
  const TWR<3, 0> T(a0);
  if (!INV) os = 400, oi = 2;
  for (int c = 0; c < 200; c++, in += 2, o += oi) {
    if (!INV) PFL(5) V l[8], h[8];
    UN for (int r = 0; r < 8; r++)
      l[r] = in[400 * r], h[r] = in[400 * r + 1];
    bfly<3, 0, INV>(l, h, T);
    UN for (int r = 0; r < 8; r++)
      st<NT>(o + os * r, l[r]), st<NT>(o + os * r + 1, h[r]);
  }
}
struct Part {
  u64 a2[8], b2[3], h2[3], b3[3], h3[3], pad[4], a3[8][8];
};
typedef void GG(const V *, V *, V *, const Part *, int);
extern "C" GG asmG0, asmG1, asmG2, asmG3;
typedef void HH(V *, V *, V *, const Part *, const u64 *, const V *);
extern "C" HH asmH100, asmH101, asmH120, asmH121, asmH140, asmH141, asmH160, asmH161;
static HH *const HT[8] = {asmH100, asmH101, asmH120, asmH121, asmH140, asmH141, asmH160, asmH161};
static void mkpart(Part &P, u32 u) {
  for (int k = 0; k < 3; k++) {
    const TW3 &x = TWE[u >> (k + 4)], &y = TWE[u >> (k + 1)];
    P.b2[k] = x.b;
    P.h2[k] = x.a ^ x.c;
    P.b3[k] = y.b;
    P.h3[k] = y.a ^ y.c;
    for (int i = 0; i < 4 >> k; i++) {
      P.a2[(4 >> k) + i] = (&x)[i].a;
      for (int g = 0; g < 8; g++) P.a3[g][(4 >> k) + i] = TWE[((u + 8 * g) >> (k + 1)) + i].a;
    }
  }
}
// fold 8 points g[16*r+p] to F[2*r+j] (tower)
NI void fold8(const V *RS g, u128 *F) {
  V h[64], a[16], b[16], w[16], my = MY0;
  for (int i = 0; i < 4; i++)
    for (int p = 0; p < 16; p++) {
      V x = g[32 * i + p], y = g[32 * i + 16 + p];
      h[16 * i + p] = vx(_mm512_shuffle_i64x2(x, y, 0x44), AF(_mm512_shuffle_i64x2(x, y, 0xee), my));
    }
  for (int i = 0; i < 2; i++) {
    V *o = i ? b : a;
    UN for (int p = 0; p < 16; p++) {
      V x = h[32 * i + p], y = h[32 * i + 16 + p];
      o[p] = _mm512_shuffle_i64x2(x, y, 0x88);
      w[p] = _mm512_shuffle_i64x2(x, y, 0xdd);
    }
    may<4>(o, w);
  }
  UN for (int p = 0; p < 16; p++) {
    w[p] = _mm512_unpackhi_epi64(a[p], b[p]);
    a[p] = _mm512_unpacklo_epi64(a[p], b[p]);
  }
  may<3>(a, w);
  UN for (int p = 0; p < 16; p++)
    w[p] = _mm512_srli_epi64(a[p], 32);
  may<2>(a, w);
  UN for (int p = 0; p < 16; p++)
    w[p] = _mm512_srli_epi64(a[p], 16);
  may<1>(a, w);
  // bytes 0,1 of qword 2i+h hold point i+4h
  UN for (int s = 0; s < 4; s++) {
    UN for (int i = 0; i < 8; i++)
      b[2 * i] = _mm512_unpacklo_epi8(a[i], a[i + 8]), b[2 * i + 1] = _mm512_unpackhi_epi8(a[i], a[i + 8]);
    UN for (int i = 0; i < 16; i++)
      a[i] = b[i];
  }
  for (int hh = 0; hh < 2; hh++)
    for (int j = 0; j < 2; j++) {
      alignas(64) u128 t[4];
      *(V *)t = a[8 * hh + j];
      for (int i = 0; i < 4; i++) F[2 * (i + 4 * hh) + j] = t[i];
    }
}
// layer 0 with a twiddle in GF(2^32): states x,y of n planes
static TW3 tw3(u16 t) {
  u8 l = t, h = t >> 8;
  return {MM[l], MM[GM[KA][h]], MM[l ^ h]};
}
NI void lay0(V *RS x, V *RS y, int n, u32 t) {
  u16 a = t, b = t >> 16;
  TW3 A = tw3(a), B = tw3(emul(b, (u16)SG << 8)), C = tw3(a ^ b);
  for (int i = 0; i < n; i += 4) {
    V pl = ZV, ph = ZV, y0 = y[i], y1 = y[i + 1], y2 = y[i + 2], y3 = y[i + 3];
    ME(pl, ph, y0, y1, A)
    V l0 = vx(x[i], pl),
      l1 = vx(x[i + 1], ph), h0 = vx(x[i + 2], pl), h1 = vx(x[i + 3], ph), s0 = vx(y0, y2), s1 = vx(y1, y3);
    ME(l0, l1, y2, y3, B) ME(h0, h1, s0, s1, C) x[i] = l0;
    x[i + 1] = l1;
    x[i + 2] = h0;
    x[i + 3] = h1;
    y[i] = vx(y0, l0);
    y[i + 1] = vx(y1, l1);
    y[i + 2] = vx(y2, h0);
    y[i + 3] = vx(y3, h1);
  }
}
#define PKL (45 * 64)
struct alignas(64) TK {
  KA_ w;
  V S[8 * 400 + 768], g[5 * 128], t2[256];
  V *tmp;
};
struct KR {
  int nl, mb, dom, nq, T;
  Pool *pl;
  TK *tk;
  V *S = 0, *S1 = 0, *B = 0;
  size_t sS = 0, sS1 = 0, sB = 0;
  int sch[6], ns = 0, nb = 2, ip = 0, hb = 1;
  Part P[2][17];
  u128 *F;
  u64 lam[256];
  KR(int nl_, int mb_, int dom_, int nq_, Pool *p) : nl(nl_), mb(mb_), dom(dom_), nq(nq_), T(p->T), pl(p) {
    PC[0] = ROT[1];
    for (int l = 1; l < 4; l++) PC[l] = S1(MM[*(u8 *)&CB[l]]);
    MY0 = S1(MM[(u8)CANT[4]]);
    tk = (TK *)big(sizeof(TK) * T);
    for (int i = 0; i < T; i++) tk[i].tmp = (V *)big(2 << 20), ka_init(&tk[i].w);
  }
  void need(V *&p, size_t &have, size_t n) {
    if (n > have) {
      if (p) munmap(p, have * 64);
      p = (V *)big(n * 64);
      have = n;
    }
  }
  void load(const u128 *Z, V *A) {
    u8 *o = (u8 *)A;
    memset(o, 0, 25600);
    static thread_local u128 z[1344];
    lin8v(LP2T, Z, z, 8 * mb);
    for (int i = 0; i < 8 * mb; i++) {
      u128 t = z[i];
      u8 *d = o + 1024 * (i >> 6) + (i & 63);
      UN for (int p = 0; p < 16; p++)
        d[64 * p] = t >> (8 * p);
    }
    for (int i = 0; i < 8; i++) {
      int b = 8 * mb + i;
      o[1024 * (b >> 6) + (b & 63)] = (dom >> i) & 1;
    }
    o[1024 * 20 + 63] ^= 1;
  }
  // slice x = 200*(low index)+pair holds 2^n pairs; for n>=7 in 2^pb parts with padding
  static int pb(int n) { return n == 8 || n == 9 ? n - 6 : 4; }
  int k;
  long upos(int n, long u) {
    int b = pb(n), g = k > b ? k : b;
    return n < 7 ? 2 * u : 2 * u + ((u >> (n - g)) * (PAD >> (g - b)));
  }
  static long ssz(int n) { return n < 7 ? 2 << n : (2 << n) + (PAD << pb(n)); }
  // v[a..] += sum_j W_j(w_a) F_j; Wc[i][12] = coefficients of the W_j
  int nw = 0;
  const u128 *Wc_[2], *Wn[2];
  u128 *v_[2];
  template <int NV> void wsum(const u128 *f, long a, const u128 *Wc, u128 *v) {
    V w[256][NV];
    int n = 1 << (k < 3 ? 3 : k);
    const V *s = (const V *)Wc;
    int st = 3;
    for (int l = k - 1; l >= 3; l--) {
      n >>= 1;
      V t = B4(om(a >> l));
      for (int i = 0; i < n; i++) UN
        for (int e = 0; e < NV; e++) w[i][e] = vx(s[st * i + e], kmul4(t, s[st * (i + n) + e]));
      s = w[0];
      st = NV;
    }
    if (k <= 3)
      for (int i = 0; i < 8; i++) UN
        for (int e = 0; e < NV; e++) w[i][e] = s[3 * i + e];
    UN for (int l = 2; l >= 0; l--) UN
      for (int i = 0; i < 8; i++)
        if (!(i >> l & 1)) {
          V t = B4(om((a + i) >> l));
          UN for (int e = 0; e < NV; e++)
            w[i][e] = vx(w[i][e], kmul4(t, w[i + (1 << l)][e])), w[i + (1 << l)][e] = vx(w[i + (1 << l)][e], w[i][e]);
        }
    for (int i = 0; i < 8; i += 4) {
      V x[4];
      UN for (int r = 0; r < 4; r++) {
        V l = ZV, m = ZV, h = ZV;
        UN for (int e = 0; e < NV; e++)
          kmac(w[i + r][e], ((const V *)f)[3 * (i + r) + e], l, m, h);
        x[r] = kred(l, m, h);
      }
      V p = vx(_mm512_shuffle_i64x2(x[0], x[1], 0x44), _mm512_shuffle_i64x2(x[0], x[1], 0xee)),
        q = vx(_mm512_shuffle_i64x2(x[2], x[3], 0x44), _mm512_shuffle_i64x2(x[2], x[3], 0xee));
      _mm512_storeu_si512(v + a + i, x3(_mm512_loadu_si512(v + a + i), _mm512_shuffle_i64x2(p, q, 0x88),
                                        _mm512_shuffle_i64x2(p, q, 0xdd)));
    }
  }
  void fin(TK &K, long a, int c) {
    int J = 2 * nq;
    alignas(64) u128 f[96] = {}, t[16];
    for (int q = 0; q < nq; q++) {
      fold8(K.g + 128 * q, t);
      lin8v(LT2P, t, t, 16);
      for (int r = 0; r < 8; r++) memcpy(f + 12 * r + 2 * q, t + 2 * r, 32);
    }
    if (!nw)
      for (int r = 0; r < c; r++) memcpy(F + J * (a + r), f + 12 * r, 16 * J);
    for (int e = 0; e < nw; e++)
      if (c == 1)
        for (int j = 0; j < J; j++) v_[e][a] ^= kmul(Wn[e][J * a + j], f[j]);
      else if (nq < 3)
        wsum<1>(f, a, Wc_[e], v_[e]);
      else if (nq < 5)
        wsum<2>(f, a, Wc_[e], v_[e]);
      else
        wsum<3>(f, a, Wc_[e], v_[e]);
  }
  // values on w_a, D<=a<R D, and the first nk coefficients -> coefficients
  void interp(u128 *v, int R, int nk) {
    long D = 1L << nl;
    pl->run(R - 1, [&](long r, int) {
      u128 *a = v + (r + 1) * D;
      for (long i = 0; i < D; i += 4) kfft(a + i, 1, 2, (r + 1) * D + i, 1);
      for (int l = 2; l < nl; l++)
        for (long b = 0; b < D; b += 2L << l) {
          V t = B4(om(((r + 1) * D + b) >> l));
          for (long i = b; i < b + (1L << l); i += 4) {
            V x = _mm512_loadu_si512(a + i), y = vx(x, _mm512_loadu_si512(a + i + (1L << l)));
            _mm512_storeu_si512(a + i + (1L << l), y);
            _mm512_storeu_si512(a + i, vx(x, kmul4(t, y)));
          }
        }
    });
    u128 I[256] = {1};
    kitft(I, 1, k, 0, R);
    pl->run(D / 8, [&](long o, int t) {
      V *a = tk[t].tmp;
      u128 d[8], *p = v + 8 * o;
      memcpy(d, p, 128);
      for (int r = 1; r < R; r++) lin8v(LP2T, p + r * D, (u128 *)(a + 2 * r), 8);
      cross(a, 2, 2, k, R, lam, 0, 0);
      for (int r = 0; r < R; r++) lin8v(LT2P, (u128 *)(a + 2 * r), p + r * D, 8);
      for (int e = 0; e < 8 && 8 * o + e < nk; e++) {
        u128 x = d[e] ^ p[e];
        for (int r = 0; r < R; r++) p[r * D + e] ^= kmul(x, I[r]);
      }
    });
  }
  void lay(TK &K, V *A, int j0, int j1, PQ &Q) {
    for (int j = j0;;) {
      int o = 8 * (j & 1);
      const char *p = Q.get(PKL);
      asmKQ(A + o, A + (o ^ 8), K.w.tmp, p, Q.sl);
      if (++j == j1) return;
      linK(A, o ^ 8, RCK + 11 + j);
    }
  }
  // block u: lowest layers, layers j0..j1, then (j1<nl) inverse into the slices of So and, if on, the remaining layers
  void block(TK &K, const V *b, u32 u, int j0, int j1, V *So, int n1, int on, PQ &Q) {
    V *A = ip ? (V *)b : K.S;
    if (u < 8192) {
      const char *p = Q.get(200 * 64);
      u64 t[36];
      twe(t, 8 * u);
      asmLk(b, A, t, p, Q.sl);
    } else {
      int e = topbit(u) - 12;
      for (int h = 0; h < 1 << e; h++)
        pass<0, 0>(3 - e, b + 400 * h, 400 << e, 2, A + 400 * h, 400 << e, 2, 200, 8 * u >> e);
      while (e--)
        for (int h = 0; h < 8; h++)
          if (!(h >> e & 1)) lay0(A + 400 * h, A + 400 * (h + (1 << e)), 400, (u32)omegat((8 * u + h) >> e));
    }
    if (j1 < nl) {
      for (int r = 0; r < 8; r++) lay(K, A + 400 * r, j0, j1, Q), linK(A + 400 * r, 8 * (j1 & 1), RCK + 11 + j1);
      long cs = ssz(n1);
      p4k<1, 1>(A, So + upos(n1, u), 200 * cs, cs, 8 * u, (char *)K.S);
      if (!on) return;
      j0 = j1;
    }
    for (int r = 0; r < 8; r++)
      lay(K, A + 400 * r, j0, nl, Q), packK(A + 400 * r, 8 * (nl & 1), RCK + 11 + nl, nq, K.g + 16 * r);
    fin(K, 8L * u, 8);
  }
  void fwd(TK &K, int n, const V *s, V *o, u32 q, u32 lo, u32 hi, const Part *P) {
    if (q >= hi || q + (1u << n) <= lo) return;
    if (n < 7) return fwd_up<1>(n, s, K.tmp, o, BKS, 1, q, lo, hi);
    int L = pb(n), m = n - L, g = k > L ? k - L : 0;
    long c = 2 << m, d = c >> g, st = upos(n, 1 << m);
    if (L == 4 && (q + (1u << n) - 1) >> m > 255) {
      for (long u = 0; u < 1 << n; u++) memcpy(K.tmp + 2 * u, s + upos(n, u), 128);
      return fwd_up<1>(n, K.tmp, K.tmp, o, BKS, 1, q, lo, hi);
    }
    for (int e = 0; e < 1 << g; e++) {
      const V *x = s + upos(n, e * d / 2);
      if (n == 10 && g < 4)
        b16<0, 128 + PAD>(x, 0, K.tmp + e * d, 0, d, q >> m);
      else if (L == 4)
        b16<0>(x, st, K.tmp + e * d, c + PAD, d, q >> m);
      else
        pass<0, 0>(L, x, st, 2, K.tmp + e * d, c + PAD, 2, d / 2, q >> m);
    }
    if (m == 6) {
      int a = lo > q ? (lo - q) >> 6 : 0, b = std::min(1u << L, (hi - q + 63) >> 6), p = topbit(q + (1u << n) - 1);
      (p <= 10   ? asmG3
       : p == 11 ? asmG2
       : p == 12 ? asmG1
                 : asmG0)(K.tmp + a * (128 + PAD), K.t2, o + 64L * a * BKS, P + a, b - a);
    } else
      for (int r = 0; r < 16; r++)
        fwd_up<1>(m, K.tmp + r * (c + PAD), K.tmp + r * (c + PAD), o + ((long)r << m) * BKS, BKS, 1, q + (r << m), lo,
                  hi);
  }
  // values on the cosets 1..R-1 of slice x -> coefficients, in place; nx is fetched meanwhile
  void inv(TK &K, int R, int n, int m, V *s, const V *z, const char *nx) {
    long c = 2 << m, cp = upos(n, 1 << m);
    int sp = n >= 7 && k < pb(n);
    V *a = sp ? K.tmp + 4096 : s;
    if (sp) cp = c + 1;
    long sl = 64 * (ssz(n) / 4), pl_ = nx ? ssz(n) / 4 / (R - 1 + c / 4) + 1 : 0;
    auto pfx = [&] {
      for (long e = 0; e < pl_; e++, nx += 64) UN
        for (int i = 0; i < 4; i++) _mm_prefetch(nx + i * sl, _MM_HINT_T1);
    };
    for (int r = 1; r < R; r++) {
      pfx();
      if (sp)
        for (long u = 0; u < 1 << m; u++) memcpy(a + r * cp + 2 * u, s + upos(n, ((long)r << m) + u), 128);
      inv_up(m, a + r * cp, 2, a + r * cp, 1, r << m);
    }
    int ch = c < 4 ? c : 4;
    for (int o = 0; o < c; o += ch) {
      pfx();
      cross(a + o, cp, ch, k, R, lam, z, o || !z ? 0 : 2);
    }
    if (sp)
      for (long u = 0; u < 1L << n; u++) memcpy(s + upos(n, u), a + (u >> m) * cp + 2 * (u & ((1 << m) - 1)), 128);
  }
  // F[J*a+j] for a<R (nodes) and 2^nl<=a<R 2^nl, polynomial basis
  void run(int R, const u128 *Z, u128 *F_) {
    k = 0;
    while ((1 << k) < R) k++;
    int R8 = (R + 7) & ~7, k3 = k < 3 ? 3 : k;
    F = F_;
    V *ND = (V *)aligned_alloc(64, 25600L * R8), *Z0 = (V *)aligned_alloc(64, 25600 * 8);
    for (int r = 1; r < R; r++) {
      u8 n = 1, d = 1;
      for (int s = 1; s < R; s++)
        if (s != r) n = GM[n][WE[s]], d = GM[d][WE[s] ^ WE[r]];
      int i = 1;
      while (GM[d][i] != 1) i++;
      lam[r] = MM[GM[n][i]];
    }
    int nm = ns > 1 ? k + sch[ns - 2] - 3 : k3 - 3, bl = std::max(std::min(nm + hb, 10), std::max(nm, 7));
    need(S, sS, 1600 * ssz(nm));
    need(S1, sS1, 1600 * ssz(ns > 2 ? k + sch[ns - 3] - 3 : k3 - 3));
    need(B, sB, ((size_t)nb << bl) * BKS + 8192);
    V *src = ns & 1 ? S : S1, *dst = ns & 1 ? S1 : S;
    pl->run(R, [&](long r, int t) {
      load(Z + r * 8 * mb, ND + 400 * r);
      linK(ND + 400 * r, 0, ROT + 64);
    });
    pl->run(200, [&](long c, int t) {
      V *s = tk[t].tmp;
      for (int r = 0; r < 1 << k3; r++)
        s[2 * r] = r < R ? ND[400 * r + 2 * c] : ZV, s[2 * r + 1] = r < R ? ND[400 * r + 2 * c + 1] : ZV;
      itft(s, 2, 2, k, 0, R);
      for (int r = 0; r < 1 << k3; r++) memcpy(src + (200 * (r & 7) + c) * ssz(k3 - 3) + 2 * (r >> 3), s + 2 * r, 128);
    });
    pl->run(R, [&](long r, int t) {
      TK &K = tk[t];
      V *A = ND + 400 * r;
      PQ Q(K.S);
      for (int i = 0, j = 0; i < ns; j = sch[i++]) {
        lay(K, A, j, sch[i], Q);
        if (i < ns - 1) {
          linK(A, 8 * (sch[i] & 1), RCK + 11 + sch[i]);
          if (!r) memcpy(Z0 + 400 * i, A, 25600);
        }
      }
      packK(A, 8 * (nl & 1), RCK + 11 + nl, nq, K.g);
      fin(K, r, 1);
    });
    int j0 = 0;
    u32 done = 0;
    for (int i = 0; i < ns; i++) {
      int j1 = sch[i], n = (i ? k + j0 : k3) - 3, n1 = k + j1 - 3,
          nz = k >= 4 ? (R + (1 << (k - 3)) - 1) >> (k - 3) : 8;
      u32 lo = std::max(1u << (j1 - 3), done), hc = R << (j1 - 3), U = 1u << bl,
          on = i == ns - 2 ? 1u << (nl - 3) : ~0u, hi = on <= hc ? 1u << n1 : hc;
      long cs = ssz(n), pz = n == 10 ? cs * nz / 8 : cs;
      // batches of U units; with two buffers the reading of one batch overlaps the filling of the next; units in
      // [hc,hi) run all remaining layers
      u32 r0 = 0, r1 = 0;
      int s = 0, iv = i > 0;
      for (u32 q = lo >> n << n; q < hi || r0 < r1; q += U, s ^= nb - 1, iv = 0) {
        u32 q1 = std::min(q + U, hi);
        int f = q < hi, fu = f && n == 10 && q >= lo && q + 1024 == q1 && q1 <= 16384;
        V *By = B + (long)s * U * BKS - (long)q * BKS;
        u64 ta[16];
        if (f && n >= 8 && U <= 1024) {
          for (int e = 0; e < 16; e++)
            mkpart(P[0][e], q + 64 * e),
                P[0][e].pad[0] = 64 * (upos(n, (e + 1) / 2 * 8) - upos(n, e / 2 * 8) + 1 - 2 * (e & 1)) - 1024;
          for (int l = 0; l < 4; l++)
            for (int e = 0; e < 8 >> l; e++) ta[(8 >> l) + e] = TWE[(q >> (l + 7)) + e].a;
        }
        for (int ph = 0; ph < 3 - nb; ph++) {
          if (ph) r0 = std::max(q, lo), r1 = q1, f = 0;
          const V *Bz = ph ? By : B + (long)(s ^ 1) * U * BKS - ((long)q - U) * BKS;
          long N = (long)r1 - r0;
          std::atomic<long> ctr{0};
          std::atomic<int> cn{f ? 0 : 1600};
          pl->run(T, [&](long, int t) {
            TK &K = tk[t];
            long x = ctr++;
            V *po = 0;
            int X = 0, c0, c1;
            COLS C{&cn, T, 32};
            for (;;) {
              long nx = x < N ? ctr++ : x;
              C.take(x < N ? N : 0, c0, c1);
              if (x >= N && c0 == c1) break;
              if (r0 + x < r1) {
                PQ Q(K.S);
                {
                  if (r0 + nx < r1) Q.add(Bz + (r0 + nx) * BKS, 204800, 5);
                  for (int e = 0; e < 2; e++)
                    if (c0 + e < c1) Q.add(src + (c0 + e) * cs, 64 * pz, 5);
                }
                block(K, Bz + (r0 + x) * BKS, r0 + x, j0, r0 + x < hc ? j1 : nl, dst, n1, r0 + x >= on, Q);
              }
              for (long c = c0; c < c1; c++) {
                V *y = src + c * cs;
                if (iv)
                  inv(K, R, n, j0 - 3, y, c < 200 ? Z0 + 400 * (i - 1) + 2 * c : 0,
                      (char *)(c + 1 < c1 ? y + cs
                               : C.fill() ? src + C.a * cs
                                          : 0));
                if (!fu)
                  for (u32 e = q; e < q1; e += 1u << n)
                    fwd(K, n, y, By + (long)e * BKS + 2 * c, e, lo, hi, P[0] + ((e - q) >> 6));
                else {
                  if (po)
                    HT[2 * std::max(nz - 5, 0) + X](K.tmp, K.t2, po, P[0], ta, y), X ^= 1;
                  else
                    for (int e = 0; e < 64; e++)
                      b16<0>(y + upos(n, e), 128 + PAD, K.tmp + 16 * (e & 7) + 2 * (e >> 3), 133, 2, q >> 6);
                  po = By + (long)q * BKS + 2 * c;
                }
              }
              x = nx;
            }
            if (po) HT[X](K.tmp, K.t2, po, P[0], ta, K.S);
          });
        }
        if (nb == 2 && f)
          r0 = std::max(q, lo), r1 = q1;
        else
          r0 = r1 = 0;
      }
      done = on <= hc ? hi : 0;
      j0 = j1;
      std::swap(src, dst);
    }
    free(ND);
    free(Z0);
  }
};
