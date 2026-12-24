// layer_units.h: fast path of layers.h for units of 128 rows. Group = two units; slot u = (lam2, lam3, i7 or s0); register i = (lam0, lam1,
// i0..3); byte e = i4..6 Weights U(p) tg eq(t, u) by three Karatsuba levels (E = sum t^a V, dim V = 24); rounds i4, i5 on differences
// folded from bits; nodes start at i6
#pragma once
#include "layer_kernels.h"
#define PAR _Pragma("omp parallel for schedule(dynamic) if(NT>1)")
#ifndef LFM
#define LFM (VW > 2 ? 175 : 150) // rows of the plain path that cost as much as a full group (256 rows)
#endif
#ifndef JB
#define JB 5 // row bits on the grid (5 or 6)
#endif
#ifndef LFT
#define LFT (VW > 2 ? 200 : 80) // least work (135 = one group) for threads
#endif
#ifndef LFJ
#define LFJ (VW > 2 ? 15 : 7)
#endif
#define NI_ static __attribute__((noinline))
static const auto compress = G; // lf has an array named G
namespace lf {
struct Gr {
  int s, lh, ih, m, c;
  u32 lv;
  E w[8], q[8], tg;
}; // q = sqrt w
static vector<Gr> gr;
static int KS, ev, e1, NN_, NG, NT;
static V8 *CP;
static EV *LG, *ND, LN[NV];
static E FB[24], T[16], F1[8], *NQ, G[729], wg[729];
static u8 *SC;
static u64 B0[25], C0[25];
#define XC(k, g, u, i) (CP + ((((k) - 1l) * NG + (g)) * 512 + 64 * (u) + (i)) * 25) // states before rounds 4, 8, ..
static V8 *src(V8 *, int, int, int, int);
static void *raw(size_t n) { return ar::get(n, 0); }
// tasks: thread k takes its own share first (data stay near), then helps the others
static int TS, CT[64][16];
AI int get_(int k, int n, int nt) {
  for (int i = 0; i < nt; i++) {
    int j = (k + i) % nt, c = j * n / nt, e = (j + 1) * n / nt;
    if (c + CT[j][0] < e && (c += __atomic_fetch_add(CT[j], 1, 0)) < e) {
      return c;
    }
  }
  return -1;
}
AI int nxt(int k, int &a, int &b) {
  int c = get_(k, NT < 2 ? 1 : NG * TS, NT);
  a = c / TS * 5 + c % TS * 5 / TS;
  b = NT < 2 ? 5 * NG : c / TS * 5 + (c % TS + 1) * 5 / TS;
  if (TS > 4 && NT > 1) a = c % NG * 5 + c / NG, b = a + 1;
  return c >= 0;
} // rows a..b
#define PK_(nt)                                                                                                                            \
  memset(CT, 0, sizeof CT);                                                                                                                \
  _Pragma("omp parallel for schedule(static,1) if(nt_>1)") for (int k = 0; k < nt_; k++)
AI int rmk(int a, int b, int g) {
  int m = 0;
  for (int y = 0; y < 5; y++) m |= (5 * g + y >= a && 5 * g + y < b) << y;
  return m;
}
template <class T> AI T xt(const T *s, int st, int a, int b) {
  T z = s[st * (a & 1) + 2 * st * (b & 1)];
  if (a == 2) z ^= s[st + 2 * st * (b & 1)];
  if (b == 2) {
    z ^= s[2 * st + st * (a & 1)];
    if (a == 2) z ^= s[3 * st];
  }
  return z;
}
template <int k, class T> AI T xk(const T *q) {
  return k % 3 < 2 ? xt(q + k % 3, 2, k / 3 % 3, k / 9) : xt(q, 2, k / 3 % 3, k / 9) ^ xt(q + 1, 2, k / 3 % 3, k / 9);
}
static int inv(const E *c, E *iv) {
  static V8 r[192];
  for (int i = 0; i < 192; i++) r[i] = V8{c[i].a[0], c[i].a[1], c[i].a[2]}, r[i][3 + i / 64] = 1ull << i % 64;
  for (int b = 0; b < 192; b += 2) {
    V8 t[4] = {};
    auto bt = [&](int i) { return ((u64 *)(r + i))[b / 64] >> b % 64 & 3; };
    int p = b;
    while (!bt(p))
      if (++p == 192) return 0;
    std::swap(r[p], r[b]);
    int a = bt(b), d;
    for (p = b + 1;; p++) {
      if (p == 192) return 0;
      if ((d = bt(p)) && d != a) break;
    }
    std::swap(r[p], r[b + 1]);
    t[a] = r[b];
    t[d] = r[b + 1];
    t[a ^ d] = t[a] ^ t[d];
    for (int i = 0; i < 192; i++) r[i] ^= t[bt(i)];
    r[b] = t[1];
    r[b + 1] = t[2];
  }
  for (int i = 0; i < 192; i++) iv[i] = E(r[i][3], r[i][4], r[i][5]);
  return 1;
}
// raw six-product sums
struct X6 {
  VV a[6];
};
AI X6 x6(const EV &x) { return {{x.a[0], x.a[1], x.a[2], x.a[0] ^ x.a[1], x.a[0] ^ x.a[2], x.a[1] ^ x.a[2]}}; }
AI void ms6(X6 &s, const X6 &x, const X6 &y) {
  U_ for (int i = 0; i < 6; i++) s.a[i] ^= CLM(x.a[i], y.a[i], 0) ^ CLM(x.a[i], y.a[i], 0x11);
}
AI void k6(VV *r, const VV *p) {
  VV t = p[5] ^ p[0];
  r[0] = t ^ p[1] ^ p[2];
  r[1] = t ^ p[3];
  r[2] = p[4] ^ p[0] ^ p[1];
}
AI AC ac6(const X6 &s) {
  AC r = {};
  k6(r.e, s.a);
  return r;
}
AI EV m2(const X6 &a, const X6 &x, const X6 &b, const X6 &y) {
  AC r;
  VV p[6];
  U_ for (int i = 0; i < 6; i++) p[i] = CLM(x.a[i], a.a[i], 0) ^ CLM(y.a[i], b.a[i], 0);
  k6(r.e, p);
  U_ for (int i = 0; i < 6; i++) p[i] = CLM(x.a[i], a.a[i], 0x11) ^ CLM(y.a[i], b.a[i], 0x11);
  k6(r.o, p);
  return red(r);
}
AI EV m1(const X6 &a, const X6 &x) {
  AC r;
  VV p[6];
  U_ for (int i = 0; i < 6; i++) p[i] = CLM(x.a[i], a.a[i], 0);
  k6(r.e, p);
  U_ for (int i = 0; i < 6; i++) p[i] = CLM(x.a[i], a.a[i], 0x11);
  k6(r.o, p);
  return red(r);
}
static X6 U6[NV]; // [y][j][x]
#define BAR asm volatile("" ::: "memory");
// cover form on one vector of positions: d[x * st]; l = linear part
template <int ln> AI void qd(X6 &s, const X6 *U, const EV *d, int st, const EV *l = 0) {
  EV t = m2(U[0], x6(d[2 * st]), U[4], x6(d[0]));
  ms6(s, x6(ln ? t ^ l[LV] : t), x6(d[st]));
  BAR t = m2(U[1], x6(d[2 * st]), U[2], x6(d[4 * st]));
  ms6(s, x6(ln ? t ^ l[3 * LV] : t), x6(d[3 * st]));
  BAR t = m1(U[3], x6(d[0]));
  ms6(s, x6(ln ? t ^ l[4 * LV] : t), x6(d[4 * st]));
  if (ln) {
    BAR ms6(s, x6(l[0]), x6(d[0]));
    ms6(s, x6(l[2 * LV]), x6(d[2 * st]));
  }
}
static E qq(const EV *a, const EV *b, int ym) {
  X6 s = {};
  for (int y = 0; y < 5; y++)
    if (ym >> y & 1)
      for (int j = 0; j < LV; j++) {
        EV d[5];
        int o = 5 * y * LV + j;
        if (b) {
          U_ for (int x = 0; x < 5; x++) d[x] = a[o + x * LV] ^ b[o + x * LV];
          BAR
        }
        qd<0>(s, U6 + 5 * (y * LV + j), b ? d : a + o, b ? 1 : LV);
      }
  return hs(ac6(s));
}

// node work in independent jobs: 0 fold, 1 scale, 2 value, 3 quadratic part
struct Op {
  int t;
  EV *a;
  const EV *b;
  E x, *o;
};
static vector<Op> ops;
static vector<int> job;
static E op1(Op &p, int y0, int y1, int ym) {
  EV *a = p.a;
  const EV *b = p.b;
  if (p.t < 2) {
    X6 X = x6(bc(p.x));
    for (int j = 5 * LV * y0; j < 5 * LV * y1; j++) a[j] = p.t ? m1(X, x6(a[j])) : a[j] ^ m1(X, x6(a[j] ^ b[j]));
    return E();
  }
  X6 s = {};
  for (int y = y0; y < y1; y++)
    if (ym >> y & 1)
      for (int j = 0; j < LV; j++) {
        int o = 5 * y * LV + j;
        if (p.t < 3) qd<1>(s, U6 + 5 * (y * LV + j), a + o, LV, LN + o);
        else {
          EV d[5];
          if (b) {
            U_ for (int x = 0; x < 5; x++) d[x] = a[o + x * LV] ^ b[o + x * LV];
            BAR
          }
          qd<0>(s, U6 + 5 * (y * LV + j), b ? d : a + o, b ? 1 : LV);
        }
      }
  return hs(ac6(s));
}
static void run(int ym, int nt) {
  int n = job.size(), m = ops.size(), nt_ = std::min(nt, 64);
  if (NG && NT > 1 && TS > 4) {
    vector<E> r(5 * m);
    if (m) { PK_() for (int y; (y = get_(k, 5, nt_)) >= 0;) for (int i = 0; i < m; i++) r[y * m + i] = op1(ops[i], y, y + 1, ym); }
    for (int i = 0; i < 5 * m; i++)
      if (E *o = ops[i % m].o) *o = i < m ? r[i] : *o + r[i];
  } // few groups: by rows, as they were made
  else {
    if (n <= LFJ) nt_ = 1;
    vector<std::array<long, 3>> q;
    for (int i = 0, b = 0; i < n; b = job[i++])
      if (b < job[i]) q.push_back({(long)ops[b].a, b, job[i]});
    if (nt_ > 1) std::sort(q.begin(), q.end());
    PK_() for (int c; (c = get_(k, q.size(), nt_)) >= 0;) for (int i = q[c][1]; i < q[c][2]; i++) {
      E z = op1(ops[i], 0, 5, ym);
      if (ops[i].o) *ops[i].o = z;
    }
  }
  ops.clear();
  job.clear();
}
static void mu6(const EV *U) {
  for (int l = 0; l < 25; l++)
    for (int j = 0; j < LV; j++) U6[5 * (l / 5 * LV + j) + l % 5] = x6(U[l * LV + j]);
}
#ifdef PORT
#include "layer_units_portable.h"
#else
#ifndef NA
#define NA 1
#endif
enum { ST = 41, SR = 64 * ST + 3, SCB = 64 * 13312, RBY = 64 * SR };
static V8 *XS, FM[192];
static WS wi, w2;
#define LXT(g, y, u) (XS + (5l * (g) + (y)) * SR + 5 * (u))
#define PT1(p) _mm_prefetch((char *)(p), _MM_HINT_T1)
template <int x> AI void rc_(V8 *B, V8 *A, V8 *C) {
  V8 D = (V8)_mm512_rol_epi64((__m512i)C[(x + 1) % 5], 1);
#define RP(y) B[y + 5 * ((2 * x + 3 * y) % 5)] = (V8)_mm512_rol_epi64((__m512i)X3(A[x + 5 * y], C[(x + 4) % 5], D), RHO[x + 5 * y]);
  RP(0) RP(1) RP(2) RP(3) RP(4)
}
AI void lin(V8 *A, V8 *B) {
  V8 C[5];
  U_ for (int x = 0; x < 5; x++) C[x] = X3(X3(A[x], A[x + 5], A[x + 10]), A[x + 15], A[x + 20]);
  rc_<0>(B, A, C);
  rc_<1>(B, A, C);
  rc_<2>(B, A, C);
  rc_<3>(B, A, C);
  rc_<4>(B, A, C);
}
#define CH3(a, b, c) (V8) _mm512_ternarylogic_epi64((__m512i)(a), (__m512i)(b), (__m512i)(c), 0xd2)
template <int tb> NI_ void xrun(int r0, int r1, int g, int u, int mk) {
  for (int i = 0; i < 64; i++) {
    V8 a[25], b[25], t[25], *p = src(t, r0 / 4, g, u, i), *o = LXT(g, 0, u) + i * ST;
    U_ for (int c = 0; c < 25; c++) a[c] = p[c], PT1(p + 50 + c);
    if (tb) U_ for (int y = 0; y < 5; y++) if (mk >> y & 1) U_ for (int x = 0; x < 5; x++) __builtin_prefetch(o + 2 * ST + y * SR + x, 1);
    for (int r = r0; r < r1; r++) {
      lin(a, b);
      U_ for (int i = 0; i < 25; i++) a[i] = CH3(b[i], b[i / 5 * 5 + (i + 1) % 5], b[i / 5 * 5 + (i + 2) % 5]);
      a[0] ^= RC[24 - NRD + r];
    }
    if (tb) {
      lin(a, b);
      U_ for (int y = 0; y < 5; y++) if (mk >> y & 1) U_ for (int x = 0; x < 5; x++) o[y * SR + x] = PB(b[5 * y + x]);
    } else U_ for (int c = 0; c < 25; c++) XC(r1 / 4, g, u, i)[c] = a[c];
  }
}
static void gat(V8 *A, const u64 **p) {
  for (int l = 0; l < 24; l += 8) {
    for (int e = 0; e < 8; e++) A[l + e] = (V8)_mm512_loadu_si512(p[e] + l);
    t8(A + l);
  }
  for (int e = 0; e < 8; e++) A[24][e] = p[e][24];
}
AI V8 ph8(const V8 *a) {
  V8 b[4], c[2];
  U_ for (int i = 0; i < 4; i++) b[i] = UL(a[2 * i], a[2 * i + 1]) ^ UH(a[2 * i], a[2 * i + 1]);
  U_ for (int i = 0; i < 2; i++) c[i] = SH(b[2 * i], b[2 * i + 1], 0x88) ^ SH(b[2 * i], b[2 * i + 1], 0xdd);
  return SH(c[0], c[1], 0x88) ^ SH(c[0], c[1], 0xdd);
}
template <int k> AI void kb(V8 *o, V8 *st, const V8 *p, const V8 *m, int n, u32 lv) {
  if (lv >> k & 1) {
    V8 z[9 * NA] = {};
    const V8 *q = p, *w = m + 48 * k;
    for (int j = n; j > 0; j -= 2, q += 48 * NA, w += 6) {
      V8 v[6];
      U_ for (int i = 0; i < 6; i++) {
        v[i] = w[i];
        asm("" : "+v"(v[i]));
      }
      U_ for (int a = 0; a < 3 * NA; a++) {
        V8 f = xk<k>(q + 8 * a), g = xk<k>(q + 24 * NA + 8 * a);
        U_ for (int i = 0; i < 3; i++) z[3 * a + i] = X3(z[3 * a + i], AF(f, v[i]), AF(g, v[3 + i]));
      }
    }
    o[k] ^= ph8(z);
    st[k] = z[8];
    if (NA > 1) o[31 + k] ^= ph8(z + 9), st[32 + k] = z[9 * NA - 1];
  }
  if constexpr (k < 26) kb<k + 1>(o, st, p, m, n, lv);
}
NI_ void ka(V8 *o, V8 *st, const V8 *p, const V8 *m, int n, u32 lv) {
  for (int i = 0; i < 31 * NA; i++) __builtin_prefetch(o + 31 * NA + i, 1, 2);
  kb<0>(o, st, p, m, n, lv);
  for (int i = 0; i < 4 * NA; i++) o[i / 4 * 31 + 27 + i % 4] ^= ph8(st + 8 * i);
} // six points; an odd n reads one zero chunk
template <int t, int b, int cu> static void pr1(V8 *p, const V8 *x, int nr, int m, const V8 *c) {
  for (int h = 0; h < nr; h++, p += 120 * NA, x += 16 * ST, c += 5)
    for (int u = 0; u < 8; u++)
      if (m >> u & 1) {
        V8 a[3][5];
        U_ for (int y = 0; y < 5; y++) {
          const V8 *z = x + 5 * u + y;
          U_ for (int k = 0; k < 2; k++) a[k][y] = b < 2
                                                       ? xt(z + (2 * b + k) * ST, 4 * ST, t % 3, t / 3)
                                                       : xt(z + k * ST, 4 * ST, t % 3, t / 3) ^ xt(z + (k + 2) * ST, 4 * ST, t % 3, t / 3);
          a[2][y] = a[0][y] ^ a[1][y];
        }
        U_ for (int i = 0; i < 15; i++) {
          V8 *r = a[i / 5];
          int y = i % 5;
          p[24 * NA * y + i / 5 * 8 + u] =
              cu && i < 10 ? CH3(r[y], r[(y + 1) % 5], r[(y + 2) % 5]) ^ c[y] : r[(y + 1) % 5] & r[(y + 2) % 5];
        }
      }
}
#define C(t) pr1<t, 0, 0>, pr1<t, 1, 0>, pr1<t, 2, 0>, pr1 < t, 0, t % 3 < 2 && t<6>, pr1 < t, 1, t % 3 < 2 && t<6>, pr1<t, 2, 0>,
static void (*const PR[54])(V8 *, const V8 *, int, int, const V8 *) = {C(0) C(1) C(2) C(3) C(4) C(5) C(6) C(7) C(8)};
#undef C
template <int t> static void xs1(V8 *o, const V8 *x, int nu) {
  for (int i = 0; i < 16; i++, o += ST, x += ST)
    for (int j = 0; j < nu; j++) o[j] = xt(x + j, 16 * ST, t % 3, t / 3);
}
static void (*const XS1[9])(V8 *, const V8 *, int) = {xs1<0>, xs1<1>, xs1<2>, xs1<3>, xs1<4>, xs1<5>, xs1<6>, xs1<7>, xs1<8>};
static void prep(const E *iv, const E *c) {
  wi.need(3);
  w2.need(11);
  for (int k = 0; k < 3; k++) wi.mk(k, iv + 64 * k);
  for (int k = 0; k < 11; k++) w2.mk(k, c + 64 * k);
}
#ifndef LRB
#define LRB 2
#endif
NI_ void ft(V8 *, u64);
static void tr(int j) {
  for (int i = 0; i < 40; i++)
    if (gr[j / 5].m >> i / 5 & 1) ft(XS + (long)j * SR + i, B0[j % 5 * 5 + i % 5]);
}
static void grid(int k, int r, int ym, const EV *U) {
  V8 *Y = (V8 *)(SC + (long)SCB * k), *p = Y + 2000, *KM = p + 800, *st = KM + 1300, *P2 = st + 64, c[15];
  memset(P2, 0, 64 * 31 * 81 * (JB - 3));
  for (int j, je, ja, dn; nxt(k, j, je) && (ja = j, dn = -1);)
    while (j < je) {
      int rw[3], nr = 0;
      Gr &g0 = gr[j / 5];
      for (; j < je && nr < std::min(3, LRB + (g0.c < 19 || j == je - 1)) && gr[j / 5].m == g0.m; j++) {
        if (j / 5 != dn) {
          dn = j / 5;
          for (int u = 0; u < 8; u++)
            if (g0.m >> u & 1) xrun<1>(r & ~3, r, dn, u, rmk(ja, je, dn));
        }
        if (ym >> j % 5 & 1) rw[nr++] = j;
        else tr(j);
      }
      if (!nr) continue;
      for (int l = 0; l < 5 * nr; l++) {
        int ln = rw[l / 5] % 5 * 5 + l % 5;
        V8 x[24], q[3][8], y[8], z[27];
        EV o[9], w = bc(gr[rw[l / 5] / 5].tg);
        c[l] = PB(V8{} + C0[ln]);
        for (int i = 0; i < 8; i++) {
          EV a = vmul(U[8 * ln + i], w);
          U_ for (int h = 0; h < 3; h++) x[3 * i + h] = PB(a.a[h]);
        }
        wi.run(o, x, 8, 3, 8);
        for (int i = 0; i < 24; i++)
          q[i % 3][i / 3] =
              AF(IDR, PB((V8)_mm512_permutexvar_epi64(_mm512_setr_epi64(7, 6, 5, 4, 3, 2, 1, 0), (__m512i)o[i / 3].a[i % 3])));
        for (int h = 0; h < 3; h++) t8(q[h]);
        for (int h = 0; h < 3; h++) {
          for (int i = 0; i < 8; i++) y[i] = ((V8 *)q)[3 * i + h];
          U_ for (int b = 1; b < 8; b *= 2) U_ for (int i = 0; i < 8; i++) if (i & b) y[i] ^= y[i ^ b];
          ext<3>(z, y);
          for (int i = 0; i < 27; i++) KM[48 * i + 3 * l + h] = z[i];
        }
      }
      memset(p, 0, 64 * 768);
      memset(st, 0, 4096);
      int nu = 5 * (32 - __builtin_clz(g0.m));
      for (int t = 0; t < 81 * (JB - 3); t++) {
        int t3 = t / 27;
        if (t % 27 == 0)
          for (int h = 0; h < nr; h++) XS1[t3](Y + 16 * ST * h, XS + (long)rw[h] * SR, nu);
        PR[t % 27 / 3 * 6 + 3 * (t3 % 3 < 2 && t3 < 6) + t % 3](p + t % NA * 24, Y, nr, g0.m, c);
        if (t % NA == NA - 1 || t == 242) ka(P2 + 31 * (t - t % NA), st, p, KM, 5 * nr, g0.lv);
      }
      while (nr--) tr(rw[nr]);
    }
  for (int t = 0; t < 81 * (JB - 3); t++) {
    u64 *o = (u64 *)Y, *q = (u64 *)(P2 + 31 * t);
    memset(Y, 0, 64 * 33);
    for (int i = 0; i < 27; i++, o += 3) {
      U_ for (int a = 0; a < 8; a++) o[a / 3 * 88 + a % 3] = q[8 * i + a];
      o[178] = q[216 + i];
    }
    w2.run(LG + 732 * k + 3 * t, Y, 3, 11, 8);
  }
}
static EV WV[16];
static void mkf(int md, const E *r) {
  E w[256];
  eql(r, 6 + md - (md > 1 && KS > 2), w);
  if (md < 2) {
    for (int i = 0; i < 128; i++) put(WV, i, w[i]);
    return;
  }
  for (int a = 0; a < 8; a++) {
    V8 q[3][8], t[3];
    for (int e = 0; e < 8; e++) {
      mk8(t, w + 64 * (e & 3 >> KS / 3) + 8 * a, 0);
      for (int c = 0; c < 3; c++) q[c][e] = t[c];
    }
    for (int c = 0; c < 3; c++) t8(q[c]);
    memcpy(FM + 24 * a, q, 1536);
  }
}
NI_ void ft(V8 *x, u64 z_) {
  V8 z = PB(V8{} + z_);
  for (int a = 0; a < 8; a++) {
    V8 t[8];
    U_ for (int i = 0; i < 8; i++) t[i] = x[(8 * a + i) * ST] ^ z;
    t8(t);
    U_ for (int b = 0; b < 8; b++) x[(8 * a + b) * ST] = AF(IDT, PB(t[b]));
  }
} // qword e, byte = position, bits = rows 8 a..
// differences over e0 (f0: o[21 (4 j + q)]) and e1 (f1: o[21 (4 j + q)]); fold of e0, e1 (f2)
NI_ void f0(EV *o, const V8 *x, const V8 *M) {
  V8 c[24] = {};
  for (int a = 0; a < 8; a += 2, x += 16 * ST) {
    V8 u = UL(x[0], x[ST]) ^ UH(x[0], x[ST]), v = UL(x[8 * ST], x[9 * ST]) ^ UH(x[8 * ST], x[9 * ST]);
    const u64 *m = (u64 *)(M + 3 * a);
    U_ for (int i = 0; i < 4; i++) PT1(x + SR + (i / 2 * 8 + i % 2) * ST);
    U_ for (int i = 0; i < 24; i++) c[i] = X3(c[i], AF(u, V8{} + m[i]), AF(v, V8{} + m[24 + i]));
  }
  U_ for (int h = 0; h < 3; h++) {
    t8(c + 8 * h);
    U_ for (int e = 0; e < 8; e++) o[21 * (e % 2 * 4 + e / 2)].a[h] = PB(c[8 * h + e]);
  }
}
NI_ void fm(EV *o, const V8 *x, const V8 *M) {
  V8 c[24] = {};
  U_ for (int a = 0; a < 4; a += 2, x += 16 * ST) {
    V8 u = x[0] ^ x[32 * ST], v = x[8 * ST] ^ x[40 * ST];
    const u64 *m = (u64 *)(M + 3 * a);
    U_ for (int i = 0; i < 4; i++) PT1(x + SR + (i / 2 * 32 + i % 2 * 8) * ST);
    U_ for (int i = 0; i < 24; i++) c[i] = X3(c[i], AF(u, V8{} + m[i]), AF(v, V8{} + m[24 + i]));
  }
  U_ for (int h = 0; h < 3; h++) {
    t8(c + 8 * h);
    U_ for (int e = 0; e < 8; e++) o[21 * e].a[h] = PB(c[8 * h + e]);
  }
}
#define FE(md)                                                                                                                             \
  U_ for (int i = 0; i < 8; i++) {                                                                                                         \
    V8 p = md < 2 ? (V8)_mm512_broadcast_i32x4(((__m128i *)m)[i]) : m[i],                                                                  \
       q = md < 2 ? (V8)_mm512_broadcast_i32x4(((__m128i *)m)[24 + i]) : m[24 + i];                                                        \
    asm("" : "+v"(p), "+v"(q));                                                                                                            \
    U_ for (int j = 0; j < 2; j++) c[j][i] = X3(c[j][i], AF(u[j], p), AF(v[j], q));                                                        \
  }                                                                                                                                        \
  }                                                                                                                                        \
  U_ for (int j = 0; j < 2; j++) {                                                                                                         \
    V8 u[4];                                                                                                                               \
    U_ for (int i = 0; i < 4; i++) u[i] = UL(c[j][2 * i], c[j][2 * i + 1]) ^ UH(c[j][2 * i], c[j][2 * i + 1]);                             \
    V8 p = SH(u[0], u[1], 0x88), s = SH(u[0], u[1], 0xdd), q = SH(u[2], u[3], 0x88), t = SH(u[2], u[3], 0xdd);
NI_ void f1(EV *o, const V8 *x, const V8 *M) {
  V8 y[16];
  U_ for (int i = 0; i < 16; i++) {
    const V8 *p = x + (i / 2 * 8 + i % 2 * 2) * ST;
    y[i] = SH(p[0], p[ST], 0x88) ^ SH(p[0], p[ST], 0xdd);
    PT1(p + SR);
    PT1(p + SR + ST);
  }
  for (int h = 0; h < 3; h++) {
    V8 c[2][8] = {};
    const V8 *m = M + 2 * h;
    for (int a = 0; a < 8; a += 2, m += 12) {
      V8 *u = y + 2 * a, *v = u + 2;
      FE(1) EV *d = o + 84 * j;
      d[0].a[h] = PB(SH(p, q, 0x88));
      d[42].a[h] = PB(SH(p, q, 0xdd));
      d[21].a[h] = PB(SH(s, t, 0x88));
      d[63].a[h] = PB(SH(s, t, 0xdd));
    }
  }
}
NI_ void f2(EV *o, const V8 *x, const V8 *pf) {
  for (int b = 0; b < 8; b += 2)
    for (int h = 0; h < 3; h++) {
      V8 c[2][8] = {};
      const V8 *m = FM + 8 * h;
      for (int a = 0; a < 8; a += 2, m += 48) {
        V8 u[2], v[2];
        U_ for (int j = 0; j < 2; j++) u[j] = x[(8 * a + b + j) * ST], v[j] = x[(8 * a + 8 + b + j) * ST],
                                       PT1(pf + (8 * (a + h % 2) + b + j) * ST);
        FE(2) p ^= s;
        q ^= t;
        o[2 * (b + j)].a[h] = PB(SH(p, q, 0x88));
        o[2 * (b + j) + 1].a[h] = PB(SH(p, q, 0xdd));
      }
    }
}
enum { SWB = 24, SAB = 38400 };
static void smk(u8 *m, const E *w) { mk8((V8 *)m, w, 0); }
NI_ void sac(u8 *ac, const u64 *x, int n, const u8 *M, u8 *sc) {
  V8 *y = (V8 *)sc, o[25] = {};
  for (int a = 0; a < n; a++, x += 200) {
    V8 t[25];
    const u64 *p[8];
    U_ for (int e = 0; e < 8; e++) p[e] = x + 25 * e;
    gat(t, p);
    for (int l = 0; l < 25; l++) PT1(x + 400 + 8 * l), o[l] |= y[17 * l + a] = AF(IDT, PB(t[l]));
  }
  for (int l = 0; l < 25; l++)
    if (_mm512_test_epi64_mask((__m512i)o[l], (__m512i)o[l]) || l < 21) {
      V8 c[24], *q = (V8 *)ac + 24 * l;
      U_ for (int i = 0; i < 24; i++) c[i] = q[i];
      for (int a = 0; a < n; a += 2) {
        V8 u = y[17 * l + a], v = y[17 * l + a + 1];
        const u64 *m = (u64 *)M + 24 * a;
        U_ for (int i = 0; i < 24; i++) c[i] = X3(c[i], AF(u, V8{} + m[i]), AF(v, V8{} + m[24 + i]));
      }
      U_ for (int i = 0; i < 24; i++) q[i] = c[i];
    }
}
static void sfin(u8 *ac, E *o) {
  for (int l = 0; l < 25; l++) {
    V8 *c = (V8 *)ac + 24 * l;
    for (int h = 0; h < 3; h++) t8(c + 8 * h);
    for (int j = 0; j < 8; j++) {
      V8 a = PB(c[j]), b = PB(c[8 + j]), d = PB(c[16 + j]);
      U_ for (int t = 0; t < 3; t++) {
        V8 i = V8{0, 1, 2, 3, 4, 5, 6, 7} + 8 * t, k = i / 3 + i % 3 * 8;
        _mm512_storeu_si512((u64 *)(o + 64 * l + 8 * j) + 8 * t,
                            _mm512_mask_permutexvar_epi64(_mm512_permutex2var_epi64((__m512i)a, (__m512i)k, (__m512i)b),
                                                          0x924924 >> 8 * t & 255, (__m512i)k, (__m512i)d));
      }
    }
  }
}
// o[w LV + j] = fold of word w < BW of n rows (stride st) under smk tables
enum { BW = 8 };
NI_ void bf(EV *o, const u64 *x, long st, int n, const u8 *M) {
  V8 y[8][17], ac[8][24];
  for (int i = 0; i < n; i += 128) {
    int m = std::min(128, n - i) / 8;
    for (int a = 0; a < m; a++) {
      V8 t[8];
      U_ for (int e = 0; e < 8; e++) t[e] = (V8)_mm512_loadu_si512(x + (i + 8 * a + e) * st), PT1(x + (i + 8 * a + e) * st + 8);
      t8(t);
      U_ for (int l = 0; l < 8; l++) y[l][a] = AF(IDT, PB(t[l]));
    }
    for (int l = 0; l < 8; l++) {
      V8 c[24];
      U_ for (int k = 0; k < 24; k++) c[k] = i ? ac[l][k] : V8{};
      for (int a = 0; a < m; a += 2) {
        V8 u = y[l][a], v = y[l][a + 1];
        const u64 *q = (u64 *)M + 3 * i + 24 * a;
        U_ for (int k = 0; k < 24; k++) c[k] = X3(c[k], AF(u, V8{} + q[k]), AF(v, V8{} + q[24 + k]));
      }
      if (i + 128 < n) U_ for (int k = 0; k < 24; k++) ac[l][k] = c[k];
      else U_ for (int h = 0; h < 3; h++) {
          t8(c + 8 * h);
          U_ for (int j = 0; j < 8; j++) o[8 * l + j].a[h] = PB(c[8 * h + j]);
        }
    }
  }
}
// o[i] = weighted bits of the words x[of[k] + i], i < n <= 48
struct WB {
  WS w;
  void mk(int nk, const E *c) {
    w.need(nk);
    for (int k = 0; k < nk; k++) w.mk(k, c + 64 * k);
  }
  enum { N = 48 };
  void run(EV *o, const u64 *x, const long *of, int nk, int n) {
    V8 b[6 * 240];
    for (int k = 0; k < nk; k++)
      for (int g = 0; g < n / 8; g++) b[g * nk + k] = PB((V8)_mm512_loadu_si512(x + of[k] + 8 * g));
    w.run(o, b, n / 8, nk, 8);
  }
};
NI_ void f3(EV *o, int g, int y, int u_) {
  for (int l = 0; l < 40; l += 2)
    for (int h = 0; h < 3; h++) {
      V8 c[2][8] = {};
      const V8 *m = FM + 8 * h, *x = LXT(g, y, u_) + l / 8;
      for (int a = 0; a < 8; a += 2, m += 48) {
        V8 u[2], v[2];
        U_ for (int j = 0; j < 2; j++) u[j] = x[(8 * a + l % 8 + j) * ST], v[j] = x[(8 * a + 8 + l % 8 + j) * ST];
        FE(2) EV *d = o + l + j;
        d[0].a[h] = PB(SH(p, q, 0x88));
        d[2 * NV].a[h] = PB(SH(p, q, 0xdd));
        d[NV].a[h] = PB(SH(s, t, 0x88));
        d[3 * NV].a[h] = PB(SH(s, t, 0xdd));
      }
    }
}
typedef WS WS2;
typedef FD FD2;
AI void fold(int, EV *z, int g, int y, int u, int, int y2, int u2, int) {
  for (int x = 0; x < 5; x++) f2(z + 16 * x, LXT(g, y, u) + x, LXT(g, y2, u2) + x);
}
// md < 2: differences carry sqrt w(u), so products are summed over four u before U
enum { RQ = 2 };
NI_ void rq(int md, int g, int mk, int ym, const E *, AC *tt, u8 *sc) {
  int nu = 0, us[8];
  V8 *M = (V8 *)sc;
  EV *z = (EV *)(M + 384);
  for (int u = 0; u < 8; u++)
    if (gr[g].m >> u & 1) {
      EV c = bc(gr[g].q[u]);
      for (int a = 0; a < 8; a++) {
        EV p = vmul(WV[a], c), q = vmul(WV[8 + a], c);
        for (int h = 0; h < 3; h++) {
          V8 s = AF(IDR, PB(p.a[h])), t = AF(IDR, PB(q.a[h])), *o = M + 48 * nu + (3 * a + h << (md > 0)), i = {0, 8, 1, 9, 2, 10, 3, 11};
          if (md > 0)
            o[0] = (V8)_mm512_permutex2var_epi64((__m512i)s, (__m512i)i, (__m512i)t),
            o[1] = (V8)_mm512_permutex2var_epi64((__m512i)s, (__m512i)(i + 4), (__m512i)t);
          else o[0] = s;
        }
      }
      us[nu++] = u;
    }
  for (int y = 0; y < 5; y++)
    if (mk >> y & 1) {
      if (ym >> y & 1)
        for (int b = 0; b < 8; b += 1 << md + 1)
          for (int u0 = 0; u0 < nu; u0 += 4) {
            int n = std::min(4, nu - u0);
            for (int j = 0; j < 5 * n; j++)
              (md > 0 ? f1 : md ? fm : f0)(z + j % 5 * 4 + j / 5, LXT(g, y, us[u0 + j / 5]) + j % 5 + b * ST, M + 48 * (u0 + j / 5));
            for (int i = 0; i < 8; i++) {
              X6 a = {};
              for (int x = 0; x < 5; x++) {
                const EV *c = z + 21 * i + (x + 1) % 5 * 4, *d = z + 21 * i + (x + 2) % 5 * 4;
                VV p[6] = {}, q[6] = {};
                for (int u = 0; u < n; u++) {
                  X6 f = x6(c[u]), k = x6(d[u]);
                  U_ for (int l = 0; l < 6; l++) p[l] ^= CLM(f.a[l], k.a[l], 0), q[l] ^= CLM(f.a[l], k.a[l], 0x11);
                }
                AC s;
                k6(s.e, p);
                k6(s.o, q);
                ms6(a, x6(red(s)), U6[5 * (8 * y + b + (i >> 2 - md)) + x]);
              }
              AC f = ac6(a);
              U_ for (int h = 0; h < 3; h++) tt[i & (8 >> md + 1) - 1].e[h] ^= f.e[h];
            }
          }
    }
}
#endif
// KS 0: u2 = i7, e2 = i6; 1: s0, i6; 2: s0, s1; 3: u2 = i5, e1 e2 = s0 s1, nodes start at i5. nu[s] rows take this path. ih counts 64 rows,
// un 32
AI int sl(const Gr &g, int u, int e) { return g.s + (KS > 2 ? e / 2 : (KS ? u / 4 : 0) + (KS > 1 ? e / 4 * 2 : 0)); }
AI int un(const Gr &g, int u, int e) { return 2 * g.ih + (KS > 2 ? u / 4 : (KS ? 0 : u / 4 * 4) + (KS > 1 ? e / 2 % 2 : e / 2)); }
static const int *sU, *sN;
static const u64 *const *sI;
static V8 *src(V8 *t, int k, int j, int u, int i) {
  if (k) return XC(k, j, u, i);
  static const u64 zz[128] = {};
  Gr &g = gr[j];
  const u64 *p[8];
  for (int e = 0; e < 8; e++) {
    int s = sl(g, u, e), w = 32 * un(g, u, e) + e % 2 * 16 + i / 4;
    p[e] = w < sN[s] && w < sU[s] ? sI[s] + ((16l * g.lh + u % 4 * 4 + i % 4) * sU[s] + w) * 25 : zz;
    U_ for (int l = 25; l < 57; l += 8) __builtin_prefetch(p[e] + l);
  }
  gat(t, p);
  return t;
}
static void done() {
  ar::put(ND);
  ar::put(CP);
  ar::put(XS);
  ar::put(NQ);
}
static int setup(int J, int LR, int NC, int *nu, const int *u, const u64 *const *In) {
  int tot, bs = 1 << 30, bp = 0, um = 0;
  for (int s = 0; s < J; s++) um = std::max(um, u[s]);
  for (int p = 0; p <= 65; p++) {
    int q = p < 65 ? p : bp, c = 0;
    KS = q % 4;
    int k2 = std::min(KS, 2), z = (KS ? 256 >> KS : 128) - 1;
    if (k2 >= J || q < 64 && (LR < 8 || q / 4 >> J || 2 * um <= z + 1)) continue;
    for (int s = 0; s < 4; s++) {
      nu[s] = s < J && q < 64 ? u[s] + (q / 4 >> s & 1) * z & ~z : 0;
      if (s < J && u[s] > nu[s]) c += (u[s] - nu[s]) * NC * 64;
    }
    if (c) c += 20 * LFM;
    gr.clear();
    tot = 0;
    for (int s = 0; s < J; s += 1 << k2)
      for (int h = 0; h < NC / 4; h += 4)
        for (int i = 0; 64 * i < um; i += 4 >> k2) {
          Gr g = {s, h / 4, i};
          for (int j = 0; j < 8; j++)
            if (32 * un(g, j, j % 4 * 2) < nu[sl(g, j, j % 4 * 2)]) g.m |= (1 << std::min(4, NC / 4 - h)) - 1 << (j & 4);
          if (!g.m) continue;
          for (int k = 0; k < 27; k++)
            for (int j = 0; j < 8; j++)
              if (g.m >> j & 1 && k % 3 + j % 2 != 1 && k / 3 % 3 + j / 2 % 2 != 1 && k / 9 + j / 4 != 1) g.lv |= 1 << k;
          tot += 5 * (g.c = __builtin_popcount(g.lv));
          c += LFM * (10 * g.c + (KS > 2 ? 100 : 94 + KS / 2 * 2) * __builtin_popcount(g.m));
          gr.push_back(g);
        }
    if (tot) c += 60 * LFM;
    if (c < bs) bs = c, bp = q;
  }
  if (!(NG = gr.size())) return 0;
  static int cap;
  if (!cap) {
    int n = omp_get_max_threads();
    SC = (u8 *)big((long)SCB * n);
    LG = (EV *)big(192 * 732 * n);
    E a(3, 5, 7), z(1);
    for (int i = 0; i < 192; i++, a = a * a)
      if (i % 24 == 0) z = z * a;
    FB[0] = E(1);
    for (int i = 1; i < 24; i++) FB[i] = FB[i - 1] * z;
  }
  NN_ = 2 << KS / 3;
  ND = (EV *)raw(307200l * NG * (VW > 2 ? NN_ : 4));
  CP = (V8 *)raw(819200l * ((NRD - 1) / 4) * NG + 8192);
  XS = (decltype(XS))raw(RBY * (5l * NG + 1));
  NQ = (E *)raw(768 * NG);
  cap = 1;
  sU = u;
  sN = nu;
  sI = In;
  NT = std::min({omp_get_max_threads(), tot < LFT ? 1 : 5 * NG, 64});
  TS = NG >= 3 * NT ? 1 : 2 * NG >= 3 * NT ? 2 : 5;
#ifdef __aarch64__ // cores differ in speed
  TS = NG >= 8 * NT ? 1 : NG >= 4 * NT ? 2 : 5;
#endif
  int nt_ = NT;
  PK_()
  for (int j; (j = get_(k, 8 * NG, NT)) >= 0;) if (gr[j / 8].m >> j % 8 & 1) for (int r = 0; r + 4 < NRD; r += 4)
      xrun<0>(r, r + 4, j / 8, j % 8, 0);
  return 1;
}
static void layer(int ly, int ym, int LH, int LR, int NI, const E *r, const EV *UV, const u64 *b0, const u64 *c0) {
  memcpy(B0, b0, 200);
  memcpy(C0, c0, 200);
  int kv = KS ? 2 + LR + LH : 9;
  ev = KS > 1 ? kv + 1 : 8;
  e1 = 7;
  if (KS > 2) std::swap(kv, e1);
  E t[3] = {r[2 + LR], r[3 + LR], r[kv]};
  static E q[192], iv[192], c[704];
  memcpy(q, FB, sizeof FB);
  for (int n = 0;; n++) {
    for (int b = 0; b < 3; b++)
      for (int j = 0; j < 24 << b; j++) q[(24 << b) + j] = q[j] * t[b];
    if (inv(q, iv)) break;
    if (n == 2000) STOP;
    for (int j = 0; j < 24; j++) {
      u64 cv[4] = {}, m[8] = {(u64)n, (u64)j}, o[8];
      compress(cv, m, TG(K_BASIS, 0), o, 64, 27);
      q[j] = E(o[0], o[1], o[2]);
    }
  } // any V with E = sum t^a V serves; a hashed V does with probability 0.284 or more, unless the t^a are dependent
  for (int k = 0; k < 27; k++) {
    E z(1);
    for (int b = 0, j = k; b < 3; b++, j /= 3) z = z * (j % 3 == 0 ? t[b] + E(1) : j % 3 == 1 ? t[b] : t[b] + t[b] * t[b]);
    for (int i = 0; i < 24; i++) c[24 * k + i] = z * q[i];
  }
  prep(iv, c);
  E sr[40];
  for (int b = 7; b < NI; b++) {
    E z = r[b];
    for (int i = 0; i < 63; i++) z = z * z;
    sr[b] = fr64(fr64(z));
  }
  E st[3] = {sr[2 + LR], sr[3 + LR], sr[kv]};
  for (auto &g : gr) {
    E z(1), y(1);
    u32 id = g.ih | (g.lh | g.s << LH - 2) << LR - 4;
    for (int b = 8; b < NI; b++)
      if (b - LR != 2 && b - LR != 3 && b != kv && b != ev && b != e1)
        z = z * (r[b] + E(~id >> b - 8 & 1)), y = y * (sr[b] + E(~id >> b - 8 & 1));
    eql(t, 3, g.w, g.tg = z);
    eql(st, 3, g.q, y);
  }
  for (int l = 0; l < 25; l++)
    for (int j = 0; j < LV; j++) {
      int a = l / 5 * 5 + (l + 4) % 5;
      VV m, n;
      for (int i = 0; i < VW; i++) m[i] = (B0[a] >> j * VW + i & 1) - 1, n[i] = -(B0[l / 5 * 5 + (l + 1) % 5] >> j * VW + i & 1);
      U_ for (int h = 0; h < 3; h++) LN[l * LV + j].a[h] =
          UV[l * LV + j].a[h] ^ UV[(l / 5 * 5 + (l + 3) % 5) * LV + j].a[h] & m ^ UV[a * LV + j].a[h] & n;
    }
  int nt_ = NT;
#ifdef __aarch64__
  if (AHEAD) {
    PK_() for (int j; (j = get_(k, 8 * NG, NT)) >= 0;) xrows(ly, j / 8, j % 8 * 8, j % 8 * 8 + 8);
  }
#endif
  PK_() grid(k, ly, ym, UV);
  E e[8];
  EV eg[GV];
  E re[3] = {r[6], r[e1], r[ev]};
  eql(re, 3, e);
  for (int i = 0; i < 8; i++) put(eg, i, e[i]);
  for (int i = 0; i < (JB - 3) * 243; i++) {
    AC a = {};
    for (int j = 0; j < GV; j++) {
      EV &z = LG[i * GV + j];
      for (int k = 1; k < NT; k++) z = z ^ (&z)[732 * GV * k];
      macs(a, z, eg[j]);
    }
    G[i] = hs(a);
  }
  wg[0] = E(1);
}
// part of round b < 9
static void round(int b, int ym, const E *r, E *h) {
  if (b < JB) {
    E m[32], o[3];
    eql(r + b + 1, 5 - b, m);
    for (int i = 0; i < 32 >> b; i++) {
      int g = 0;
      for (int u = 5; u--;) g = 3 * g + (i >> u & 1);
      for (int j = 0; j < 3; j++) o[j] += m[i] * G[3 * g + j];
    }
    h[0] += o[0] + o[1] + o[2];
    h[1] += o[2];
    return;
  }
  int md = b - 6 + (b > 6 && KS > 2), vl = md > 1 && KS > 1;
  if (md > 2) return;
  if (b == JB)
    for (int j = 0; j < GV << 6 - JB; j++) {
      AC s = {};
      for (int i = 0; i < (JB > 5 ? 729 : 243); i++) mac(s, LG[(i + j / GV * 243) * GV + j % GV], bc(wg[i]));
      EV t = red(s);
      for (int i = 0; i < VW; i++) T[(j % GV * VW + i << 6 - JB) + j / GV] = get(&t, i);
    }
  mkf(md, r);
  int nq = 8 >> md + 1, n = nq + (md > 1);
  memset(F1, 0, 192);
  memset(NQ, 0, 768 * NG);
  int nt_ = NT;
  PK_() {
    AC tt[8] = {};
    EV *z = (EV *)(SC + (long)SCB * k);
    for (int j0, je = -1; nxt(k, j0, je);)
      for (int g = j0 / 5; 5 * g < je; g++) {
        int mk = rmk(j0, je, g) & (md > (VW > 2) ? 31 : ym);
        if (md < RQ) rq(md, g, mk, ym, r, tt, (u8 *)z);
        else if (mk)
          for (int u = 0; u < 8; u++)
            if (gr[g].m >> u & 1) {
              X6 s[8] = {};
              for (int y = 0; y < 5; y++)
                if (mk >> y & 1) {
                  int nx = mk >> y + 1 << y + 1, on = ym >> y & 1;
                  EV *d = ND + (8l * g + u) * NN_ * NV + 5 * y * LV;
                  if (KS > 2) f3(d, g, y, u);
                  else {
                    if (md == 1 + (VW > 2))
                      for (int j = 0; j < 120; j++)
                        __builtin_prefetch((u8 *)d + 64 * j, 1, 2), __builtin_prefetch((u8 *)(d + NV) + 64 * j, 1, 2);
                    fold(md, z, g, y, u, on, __builtin_ctz(nx ? nx : mk), u + !nx, k);
                    if (md > 1)
                      for (int j = 0; j < 5 * LV; j++)
                        U_ for (int c = 0; c < 3; c++) z[2 * j].a[c] = (d[j].a[c] = z[2 * j].a[c]) ^ (d[j + NV].a[c] = z[2 * j + 1].a[c]);
                  }
                  if (on && vl)
                    for (int q = 0; q < NN_; q++) {
                      X6 a = s[q];
                      for (int j = 0; j < LV; j++) qd<1>(a, U6 + 5 * (y * LV + j), d + q * NV + j, LV, LN + 5 * y * LV + j);
                      s[q] = a;
                    }
                  else if (on)
                    for (int q = 0; q < nq; q++) {
                      X6 a = s[q];
                      for (int j = 0; j < LV; j++) qd<0>(a, U6 + 5 * (y * LV + j), z + n * j + q, n * LV);
                      s[q] = a;
                    }
                }
              if (md > 1)
                for (int q = 0; q < NN_; q++) {
                  E f = hs(ac6(s[q]));
                  _Pragma("omp critical") NQ[(8 * g + u) * NN_ + q] += f;
                }
              else
                for (int q = 0; q < n; q++) macs(tt[q], red(ac6(s[q])), bc(gr[g].w[u]));
            }
      }
    _Pragma("omp critical") for (int q = 0; q < n; q++) F1[q] += hs(tt[q]);
  }
  E w[8], re[3] = {r[6], r[e1], r[ev]};
  eql(re + md + 1, 2 - md, w);
  if (!vl)
    for (int q = 0; q < nq; q++) h[0] += w[q] * (T[2 * q] + T[2 * q + 1] + F1[q]), h[1] += w[q] * F1[q];
}
// o[1600 lam + p] = sum over rows of w(row) bit p; w lists the rows of all lanes
static void sin(int J, int NC, const int *u, const u64 *const *In, const E *w, int n, E *o) {
  static u8 *M, *S;
  static int cap;
  if (!S) S = (u8 *)big(98304l * omp_get_max_threads());
  if (n > cap) free(M), M = (u8 *)big(SWB * (cap = n));
  for (int a = 0; a < n / 8; a++) smk(M + 8l * SWB * a, w + 8 * a);
  _Pragma("omp parallel for schedule(static,1) if(n>255)") for (int l = 0; l < NC; l++) {
    u8 *ac = S + 98304 * omp_get_thread_num();
    memset(ac, 0, SAB);
    for (int s = 0, b = 0; s < J; b += u[s++])
      for (int i = 0; i < u[s]; i += 128)
        sac(ac, In[s] + 25l * (l * u[s] + i), std::min(128, u[s] - i) / 8, M + (long)SWB * (b + i), ac + SAB);
    sfin(ac, o + 1600 * l);
  }
}
static void bind(int b, E x) {
  if (b < JB) {
    int nw = 1;
    while (b--) nw *= 3;
    for (int g = 0; g < 243 / nw; g++) G[g] = G[3 * g] + x * (G[3 * g] + G[3 * g + 1] + (x + E(1)) * G[3 * g + 2]);
    for (int i = 0; i < nw; i++) wg[i] += wg[nw + i] = wg[i] * x, wg[2 * nw + i] = wg[i] * x;
  } else
    for (int q = 0; q < 8; q++) T[q] = T[2 * q] + x * (T[2 * q] + T[2 * q + 1] + (x + E(1)) * F1[q]);
}
} // namespace lf
#undef LXT
#undef XC
#undef XB
#undef SM
#undef NM
#undef UP
#undef RP
#undef BAR
#undef NA
#undef PK_
#undef FE
