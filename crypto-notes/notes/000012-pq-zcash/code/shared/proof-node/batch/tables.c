// deferred tables, evaluation and accumulation rounds
#include "interface.h"
#include "programs.h"
// helpers, N tables, program tables
#define CL _mm512_clmulepi64_epi128
#define ZV _mm512_setzero_si512()
#define BF _mm512_broadcast_i32x4
#define R(i, n) for (long i = 0; i < (long)(n); i++)
#define MAC(c, x, y) \
  { \
    V x_ = x, y_ = y; \
    (c)[0] = vx((c)[0], CL(x_, y_, 0)); \
    (c)[1] = vx((c)[1], CL(x_, y_, 0x11)); \
    (c)[2] = vx3((c)[2], CL(x_, y_, 1), CL(x_, y_, 0x10)); \
  }
AI V rd3(const V *c) { return vred(vx(c[0], _mm512_bslli_epi128(c[2], 8)), vx(c[1], _mm512_bsrli_epi128(c[2], 8))); }
AI F rh3(const V *c) {
  F l = vh(c[0]), h = vh(c[1]), m = vh(c[2]);
  return fred(fx(l, _mm_slli_si128(m, 8)), fx(h, _mm_srli_si128(m, 8)));
}
AI V G4(const F *b, const u32 *i) {
  return _mm512_mask_broadcast_i32x4(
      _mm512_mask_broadcast_i32x4(_mm512_mask_broadcast_i32x4(BF(b[i[0]]), 0xf0, b[i[1]]), 0xf00, b[i[2]]), 0xf000,
      b[i[3]]);
}
AI V vf(V a, V r0, V r1) {
  V l = vx(CL(a, r0, 0), CL(a, r1, 1)), h = vx(CL(a, r0, 0x10), CL(a, r1, 0x11));
  return vx3(l, _mm512_bslli_epi128(h, 8), CL(h, _mm512_set1_epi64(0x87), 1));
}
AI V x64(V r) { return vx(_mm512_bslli_epi128(r, 8), CL(r, _mm512_set1_epi64(0x87), 1)); }
static void scl(F *o, const F *a, F c, long n) {
  V r = BF(c), s = x64(r);
  for (long i = 0; i < n; i += 4) VS(o + i, vf(VL(a + i), r, s));
}
static void axp(F *o, const F *a, F c, long n) {
  V r = BF(c), s = x64(r);
  for (long i = 0; i < n; i += 4) VS(o + i, vx(VL(o + i), vf(VL(a + i), r, s)));
}
static void eqt(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (long i = (1L << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = fx(o[i], x);
      o[2 * i + 1] = x;
    }
}
static void *ah_(long n) {
  long a = n >> 18 ? 2 << 20 : 64;
  n = n + 63 + a & -a;
  void *p = aligned_alloc(a, n);
  return p;
}
static void *al_(long n) { return calloc(n + 128, 1); }
// scratch of one thread, zeroed, freed when the thread ends
#include <pthread.h>
static pthread_key_t tk_;
static void tf_(void *p) {
  for (long *q = p, *r; q; q = r) r = (long *)*q, munmap(q, q[1]);
}
__attribute__((constructor)) static void t0_(void) {
  if (pthread_key_create(&tk_, tf_)) abort();
}
__attribute__((destructor)) static void t1_(void) { pthread_key_delete(tk_); }
static void *at_(long n) {
  long *q = mmap(0, n += 128, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (q == MAP_FAILED) abort();
  IF_BLOCK(madvise(q, n, MADV_HUGEPAGE);)
  *q = (long)pthread_getspecific(tk_);
  q[1] = n;
  pthread_setspecific(tk_, q);
  return q + 8;
}
// zeroed, never freed
static void *ap_(long n) {
  static u8 *a, *e;
  u8 *r;
  n = n + 127 & -64;
  _Pragma("omp critical(tba)")
  {
    if (e - a < n) {
      long z = n + (64 << 20);
      a = mmap(0, z, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
      IF_BLOCK(madvise(a, z, MADV_HUGEPAGE);)
      e = a + z;
    }
    r = a;
    a += n;
  }
  return r;
}
static void *pm0(void *q, long n) {
  void *a = memcpy(ap_(n), q, n);
  free(q);
  return a;
}
#define PM(x, n) x = pm0(x, (n) * sizeof *(x));
#define PC(c) PM(c.i, c.o[c.n] + 4) PM(c.o, c.n + 1)
typedef struct {
  F x[8][512];
  u32 n[8];
} Xv; // zero padded vectors
static void mkx(Xv *v, const F *const x[8], const u32 *len) {
  R(g, 8) {
    memset(v->x[g], 0, 16 << GMX[g]);
    if (x[g])
      memcpy(v->x[g], x[g], 16 * (v->n[g] = len[g]));
    else
      v->x[g][0] = F1, v->n[g] = 1;
  }
}
static void tens(F *o, const F *hi, long n, const F *lo) {
  R(i, n) scl(o + 64 * i, lo, hi[i], 64);
}
// ---- N tables
typedef F W[64];
static const u8 SG[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
#define XI(x) ((x) < 24 ? (x) / 12 * 32 + 20 + (x) % 12 : (x) + 40)
#define IOI(l) ((l) % 3 ? 10 * (l) - 10 : 32 + 10 * ((l) & 1))
#define Z_ for (int z = 0; z < 64; z++)
#define Z4 for (int z = 0; z < 64; z += 4)
#define ZI(z, k, c) (((z) & 32) | ((((z) >> 2) + (k)) & 7) << 2 | (((z) + (c)) & 3))
#define XL(S, x) S[XI(x)]
#define MW_(i) io[2 + (sg[2 * (z & 3) + i] >> 2)][(z & 60) | (sg[2 * (z & 3) + i] & 3)]
static F *b0(W *S, int hr, int z) {
  return hr == 13 ? S[39] + z : hr > 9 ? XL(S, 74 + hr) + z : XL(S, 8 * hr + (z >> 2 & 7)) + (z & 35);
}
#define TOP (l == 3 && (z & 28) == 28)
// transposed program, multilinear in kq, E, s
static void utr(int l, const F *kq, const F *E, const F *s, W *u, W *uw, W *uc) {
  W eA, eB, eC, e0, a, b, c, d, t, mm, *io = u + IOI(l);
  F *st[4] = {a, b, c, d};
  memset(u, 0, 128 * 1024);
  memset(uw, 0, 128 * 1024);
  scl(e0, E, s[0], 64);
  scl(eA, E, s[1], 64);
  scl(eB, E, s[2], 64);
  scl(t, E, s[3], 64);
  Z_ {
    eC[z] = TOP ? F0 : e0[z];
    if (TOP) eA[z] = F0;
  }
  R(i, 4) scl(st[i], e0, kq[112 + i], 64), memcpy(io[6 + i], st[i], 1024), scl(uw[112 + i], t, kq[112 + i], 64);
#define ADT(j, p, q) \
  { \
    V r0 = BF(k[j]), r1 = x64(r0); \
    Z4 { \
      V A = vf(VL(eA + z), r0, r1), B = vf(VL(eB + z), r0, r1), C = vf(VL(eC + z), r0, r1), w = VL(p + z); \
      VS(K[j] + z, vx3(vx(w, A), B, C)); \
      if (l == 3 && !TOP) { \
        F *y = XL(u, 6 * hr + j) + z + 4; \
        VS(y, vx(VL(y), C)); \
      } \
      VS(p + z, vx(w, A)); \
      VS(q + z, vx3(VL(q + z), w, B)); \
    } \
  }
#define ADM(j, i) \
  { \
    memset(mm, 0, 1024); \
    ADT(j, a, mm) \
    Z_ MW_(i) = fx(MW_(i), mm[z]); \
  }
#define RT(p, k, c) \
  { \
    Z_ t[ZI(z, k, c)] = p[z]; \
    memcpy(p, t, 1024); \
  }
#define XA(p, q) Z4 VS(p + z, vx(VL(p + z), VL(q + z)));
  for (int hr = 13; hr >= 0; hr--) {
    W *K = uw + 8 * hr;
    const F *k = kq + 8 * hr;
    int sb = hr & 1 ? 3 : 1;
    const u8 *sg = SG[hr >> 1] + 8 * (hr & 1);
    memcpy(K[6], b, 1024);
    RT(c, 0, 2) RT(d, 0, 4 - sb) scl(t, e0, k[6], 64);
    Z_ {
      b[ZI(z, l < 3 ? 2 : 1, sb)] = t[z];
      if (l == 3) *b0(u, hr, z) ^= t[z];
    }
    XA(c, b)
    ADT(5, c, d)
    RT(d, 2, 0) XA(a, d)
    ADM(4, 1)
    ADT(3, a, b)
    RT(b, 3, 0) XA(c, b)
    ADT(2, c, d)
    RT(d, 4, 0) XA(a, d)
    ADM(1, 0)
    ADT(0, a, b)
  }
  memcpy(io[0], a, 1024);
  memcpy(io[1], b, 1024);
  memcpy(uc[0], c, 1024);
  memcpy(uc[1], d, 1024);
  if (!l)
    R(hr, 14) Z_ {
        R(j, 6)
          if (z & 28) XL(u, 6 * hr + j)[z] ^= uw[8 * hr + j][z];
        *b0(u, hr, z) ^= uw[8 * hr + 6][z];
      }
}
// forward program: o[gate][z] += sum_sel s_sel form; uw is changed at l=0
static void fwd(int l, W *u, W *uw, W *uc, const F *s, W *o) {
  W a, b, c, d, t, mm, *io = u + IOI(l);
  V s0 = BF(s[0]), s1 = BF(s[1]), s2 = BF(s[2]);
  if (!l)
    R(hr, 14) Z_ {
        R(j, 6)
          if (z & 28) uw[8 * hr + j][z] ^= XL(u, 6 * hr + j)[z];
        uw[8 * hr + 6][z] ^= *b0(u, hr, z);
      }
  memcpy(a, io[0], 1024);
  memcpy(b, io[1], 1024);
  memcpy(c, uc[0], 1024);
  memcpy(d, uc[1], 1024);
#define AF_(j, p, q) \
  Z4 { \
    V k = VL(K[j] + z), P = VL(p + z), Q = VL(q + z), y[3] = {VL(o[8 * hr + j] + z), ZV, ZV}; \
    MAC(y, vx(k, Q), s2) \
    if (!TOP) { \
      MAC(y, vx(k, P), s1) \
      MAC(y, l == 3 ? vx(k, VL(XL(u, 6 * hr + j) + z + 4)) : k, s0) \
    } \
    VS(o[8 * hr + j] + z, rd3(y)); \
    VS(p + z, vx3(k, P, Q)); \
  }
#define RF(p, k, c) \
  { \
    Z_ t[z] = p[ZI(z, k, c)]; \
    memcpy(p, t, 1024); \
  }
  R(hr, 14) {
    W *K = uw + 8 * hr;
    int sb = hr & 1 ? 3 : 1;
    const u8 *sg = SG[hr >> 1] + 8 * (hr & 1);
    AF_(0, a, b)
    Z_ mm[z] = MW_(0);
    AF_(1, a, mm)
    XA(d, a)
    RF(d, 4, 0) AF_(2, c, d)
    XA(b, c)
    RF(b, 3, 0) AF_(3, a, b)
    Z_ mm[z] = MW_(1);
    AF_(4, a, mm)
    XA(d, a)
    RF(d, 2, 0) AF_(5, c, d)
    XA(b, c)
    Z_ t[z] = l < 3 ? b[ZI(z, 2, sb)] : fx(b[ZI(z, 1, sb)], *b0(u, hr, z));
    axp(o[8 * hr + 6], t, s[0], 64);
    RF(c, 0, 2) RF(d, 0, 4 - sb) memcpy(b, K[6], 1024);
  }
  F *st[4] = {a, b, c, d};
  R(i, 4) {
    XA(st[i], io[6 + i])
    axp(o[112 + i], st[i], s[0], 64);
    axp(o[112 + i], uw[112 + i], s[3], 64);
  }
}
#define NLAY(t) ((t) < 4 ? (t) : (t) < 7 ? (t) - 3 : (t) - 7)
// ---- program tables. T = sum over groups (hi, o) of e[hi] ou[o] D[pattern]; D = xor of Z; Z = y[sel,lo] PS[psi]; PS = xor of coef IP[phi]
#ifndef ZT
#define ZT 1
#endif
typedef struct {
  u32 *o, *i;
  long n;
} Cs; // lists: i[o[k]..o[k+1])
typedef struct {
  const Pg *P;
  long nvt, nhi, ng, no, npc, nz, nq;
  F *vp, *vc, *cc, *kc;
  u8 *vz, *vy, *vi;
  u32 *pv, (*pl)[4], *vo, *cp, *zp, *zs, *zq, *ip, *is, *iq, *ho, *go, *gd, *gs, *gp;
  Cs ps, pt, tg, iu, kq, gk;
  u32 *cell, *term, *owner, shift; // packed lists for evaluation alone (tb_pack)
} PT;
static PT *PTB[TMAX];
static long mO = 8192, mI, mQ = 8192, mS;
#define UP(a, b) \
  if (a < (b)) a = b;
static int c64(const void *a, const void *b) { return *(u64 *)a < *(u64 *)b ? -1 : *(u64 *)a > *(u64 *)b; }
typedef struct {
  Cs c;
  u32 *h;
  long m;
} In;
static void in0(In *t, long n) {
  t->c.o = al_(4 * n + 8);
  t->c.i = al_(8 * n + 64);
  t->c.n = 0;
  for (t->m = 1024; t->m < 2 * n;) t->m *= 2;
  t->h = al_(4 * t->m);
}
static u32 intern(In *t, const u32 *a, long n) {
  u64 x = n;
  R(i, n) x = (x ^ a[i]) * 0x9e3779b97f4a7c15, x ^= x >> 31;
  u32 *o = t->c.o;
  for (long q = x * 0x9e3779b97f4a7c15 >> 20 & t->m - 1;; q = q + 1 & t->m - 1) {
    u32 k = t->h[q];
    if (!k) {
      memcpy(t->c.i + o[t->c.n], a, 4 * n);
      o[t->c.n + 1] = o[t->c.n] + n;
      return (t->h[q] = ++t->c.n) - 1;
    }
    if (o[k] - o[k - 1] == n && !memcmp(t->c.i + o[k - 1], a, 4 * n)) return k - 1;
  }
}
// bucket pairs (key, value) by key
static Cs bkt(const u32 *k, const u32 *v, long n, long nk) {
  Cs c = {al_(4 * nk + 12), al_(4 * n + 16), nk};
  R(i, n) c.o[k[i] + 2]++;
  R(i, nk) c.o[i + 2] += c.o[i + 1];
  R(i, n) c.i[c.o[k[i] + 1]++] = v ? v[i] : i;
  return c;
}
int tb_prog(int id, const Pg *P) {
  PT *p = PTB[id] = al_(sizeof *p);
  p->P = P;
  u32 *vi = al_(12L * P->nview);
  p->vp = al_(2048L * 3 * P->nview);
  p->vz = al_(3L * P->nview);
  p->vy = al_(3L * P->nview);
  p->pv = al_(4L * P->nphi);
  p->pl = al_(16L * P->nphi);
  R(k, P->nphi) {
    int pl = P->phi[2 * k], v = P->phi[2 * k + 1], ty = pl < 20 ? pl & 1 : 2;
    if (pl >= 52) {
      if (v) abort();
      p->pv[k] = ~0u;
      p->pl[k][0] = pl - 52;
      continue;
    }
    if (!vi[3 * v + ty]) {
      long n = p->nvt++;
      vi[3 * v + ty] = n + 1;
      p->vy[n] = ty;
      R(b, 128) {
        int j = ty == 2 ? b : 32 * (b & 3) + ((b & 28) | b >> 5);
        F x = p->vp[128 * n + j] = P->view[128L * v + b];
        if (!fz(x)) p->vz[n] |= 1 << j / 32;
      }
    }
    p->pv[k] = vi[3 * v + ty] - 1;
    R(c, 4) p->pl[k][c] = ppos(pl, ty == 2 ? 32 * c : c) >> 6;
  }
  free(vi);
  long n = 0, nn = 0;
  p->vo = al_(16 * p->nvt + 8);
  p->vc = al_(2048 * p->nvt);
  p->vi = al_(128 * p->nvt);
  R(c, 4 * p->nvt) {
    R(i, 32)
      if (!fz(p->vp[32 * c + i]))
        p->vc[n] = p->vp[32 * c + i], p->vi[n++] = i + 32 * (p->vy[c / 4] < 2 ? p->vy[c / 4] : c & 1);
    p->vo[c + 1] = n;
  }
  R(s, 4)
    R(i, s < 3 ? P->ns : P->nx) nn += P->fo[P->S[s][i] + 1] - P->fo[P->S[s][i]];
  p->nhi = (P->ns > P->nx ? P->ns : P->nx) + 63 >> 6;
  In C, S, Z, D;
  in0(&C, nn);
  in0(&S, nn);
  in0(&Z, nn);
  in0(&D, nn);
  u64 *b = al_(8 * nn);
  u32 *t = al_(4 * nn + 64), *u = al_(4 * nn + 64), *gh = al_(4 * nn + 16 * p->nhi), np4 = P->nphi + 3 & -4;
  p->ho = al_(4 * p->nhi + 8);
  p->go = al_(4 * nn + 16 * p->nhi);
  p->gd = al_(4 * nn + 16 * p->nhi);
  intern(&D, t, 0);
  n = 0;
  R(h, p->nhi) {
    long m = 0;
    R(q, 256) {
      long j = 64 * h + q % 64, f = j < (q < 192 ? P->ns : P->nx) ? P->S[q / 64][j] : 0;
      for (long e = P->fo[f]; e < P->fo[f + 1]; e++) {
        u32 *a = P->atom + 3 * P->ent[2 * e], k[2] = {a[1], P->ent[2 * e + 1]};
        b[m++] = (u64)*a << 40 | q << 32 | (k[1] ? np4 + intern(&C, k, 2) : *k);
      }
    }
    qsort(b, m, 8, c64);
    for (long e = 0; e < m;) {
      long o = b[e] >> 40, z = 0;
      while (e < m && b[e] >> 40 == o) {
        long q = b[e] >> 32, y = 0;
        for (; e < m && b[e] >> 32 == q; e++) t[y++] = b[e];
        u32 k = (q & 255) << 24 | intern(&S, t, y);
        u[z++] = intern(&Z, &k, 1);
      }
      if (o / 64 >= p->no) p->no = o / 64 + 1;
      gh[n] = h << 15 | o;
      p->go[n] = o;
      p->gd[n++] = intern(&D, u, z);
    }
    p->ho[h + 1] = n = n + 3 & -4;
  }
  p->ps = S.c;
  p->pt = D.c;
  p->npc = C.c.n;
  p->nz = Z.c.n;
  if (S.c.n >> 24 || np4 + p->npc > 262000 || p->nvt > 16384) IF_TOP(return 0) NOT_TOP(abort());
  p->cp = al_(4 * p->npc + 16);
  p->cc = al_(16 * p->npc + 64);
  R(i, p->npc) p->cp[i] = C.c.i[2 * i], p->cc[i] = P->coef[C.c.i[2 * i + 1]];
  p->tg = bkt(p->gd, gh, n, D.c.n);
  // z used once is inlined in its pattern (list iu: pos<<24|psi), the others are shared (zp, zs; list pt)
  n = D.c.o[D.c.n];
  memset(t, 0, 4 * p->nz);
  R(i, n) t[D.c.i[i]]++;
  p->zp = al_(4 * p->nz + 16);
  p->zs = al_(4 * p->nz + 16);
  long y = 0, z = 0;
  R(i, Z.c.n)
    if (t[i] > ZT) p->zp[y] = Z.c.i[i] >> 24, p->zs[u[i] = y++] = Z.c.i[i] & 0xffffff;
  p->nz = y;
  p->iu = (Cs){al_(4 * D.c.n + 8), al_(4 * n + 16), D.c.n};
  y = 0;
  for (long k = 0, i = 0; k < D.c.n; k++) {
    for (long e = D.c.o[k + 1]; i < e; i++) {
      u32 x = D.c.i[i];
      if (t[x] > ZT)
        D.c.i[y++] = u[x];
      else
        p->iu.i[z++] = Z.c.i[x];
    }
    D.c.o[k + 1] = y;
    p->iu.o[k + 1] = z;
  }
  p->iq = al_(4 * z + 16);
  p->zq = al_(4 * p->nz + 16);
  p->ip = al_(4 * z + 16);
  p->is = al_(4 * z + 16);
  R(i, z) p->ip[i] = p->iu.i[i] >> 24, p->is[i] = p->iu.i[i] & 0xffffff;
  // adjoint lists by selector: q = (sel, psi), k = (sel, phi, coef), g = (sel, phi)
  In Q, K, G;
  in0(&Q, nn);
  in0(&K, nn);
  in0(&G, nn);
  R(i, p->nz) {
    u32 k = p->zp[i] >> 6 << 24 | p->zs[i];
    p->zq[i] = intern(&Q, &k, 1);
  }
  R(i, z) {
    u32 k = p->ip[i] >> 6 << 24 | p->is[i];
    p->iq[i] = intern(&Q, &k, 1) << 6 | p->ip[i] & 63;
  }
  p->nq = Q.c.n;
  n = 0;
  R(q, p->nq) {
    u32 y = Q.c.i[q] & 0xffffff;
    for (long i = S.c.o[y]; i < S.c.o[y + 1]; i++) {
      u32 k = Q.c.i[q] - y | S.c.i[i];
      t[n] = intern(&K, &k, 1);
      u[n++] = q;
    }
  }
  p->kq = bkt(t, u, n, K.c.n);
  p->kc = al_(16 * K.c.n);
  R(i, K.c.n) {
    u32 y = K.c.i[i] & 0xffffff, k = K.c.i[i] - y | (y < np4 ? y : p->cp[y - np4]);
    t[i] = intern(&G, &k, 1);
    u[i] = 2 * i + (y >= np4);
    if (y >= np4) p->kc[i] = p->cc[y - np4];
  }
  p->gk = bkt(t, u, K.c.n, p->ng = G.c.n);
  p->gs = al_(4 * p->ng);
  p->gp = al_(4 * p->ng);
  R(i, p->ng) p->gs[i] = G.c.i[i] >> 24, p->gp[i] = G.c.i[i] & 0xffffff;
  In *fr[7] = {&S, &D, &C, &Z, &Q, &K, &G};
  R(i, 7) {
    free(fr[i]->h);
    if (i > 1) free(fr[i]->c.o), free(fr[i]->c.i);
  }
  free(b);
  free(t);
  free(u);
  free(gh);
  n = p->vo[4 * p->nvt];
  PM(p->vp, 128 * p->nvt)
  PM(p->vc, n) PM(p->vi, n) PM(p->vo, 4 * p->nvt + 1) PM(p->cp, p->npc + 4) PM(p->cc, p->npc + 4) PC(p->ps)
  PM(p->zp, p->nz + 4) PM(p->zs, p->nz + 4) PM(p->zq, p->nz) PC(p->pt)
  PC(p->iu)
  PM(p->ip, z + 4) PM(p->is, z + 4) PM(p->iq, z) n = p->ho[p->nhi];
  PM(p->go, n) PM(p->gd, n) PC(p->tg)
  PM(p->kc, p->kq.n) PC(p->kq)
  PC(p->gk)
  UP(mO, 64 * p->no)
  UP(mI, np4 + p->npc)
  UP(mQ, 4 * p->nvt)
  UP(mS, p->ps.n + p->nz + p->pt.n)
  return 1;
}
// shorter lists for a table that is only evaluated
void tb_pack(int id) {
  PT *p = PTB[id];
  long n = p->ho[p->nhi], e = 0;
  p->term = ap_(4 * (p->pt.o[p->pt.n] + p->pt.n));
  p->owner = ap_(4 * p->iu.o[p->pt.n] + 4);
  R(k, p->pt.n) {
    for (long i = p->pt.o[k]; i < p->pt.o[k + 1]; i++) p->term[e++] = 2 * p->pt.i[i];
    if (p->pt.o[k] == p->pt.o[k + 1]) p->term[e++] = 2 * p->nz;
    p->term[e - 1]++;
    for (long i = p->iu.o[k]; i < p->iu.o[k + 1]; i++) p->owner[i] = k;
  }
  while (1 << p->shift < 64 * p->no) p->shift++;
  if (p->pt.n >> 32 - p->shift) return;
  p->cell = ap_(4 * n);
  R(i, n) p->cell[i] = p->gd[i] << p->shift | p->go[i];
}
static __thread F *VAL, *OU, *IP, *QV, *SC;
static __thread long nVAL;
static void scr(long n) {
  if (!OU) OU = at_(16 * 13 << 15), IP = OU + 32768, QV = IP + 262144, SC = QV + 65536;
  if (n > nVAL) VAL = at_(16 * (nVAL = n + n / 2));
}
static void pq(PT *p, const F *x3) {
  R(c, 4 * p->nvt) {
    long e = p->vo[c], n = p->vo[c + 1] - e;
    QV[c] = !n ? F0 : n < 2 ? fm(p->vc[e], x3[p->vi[e]]) : fdot(p->vp + 32 * c, x3 + (p->vi[e] & 32), 32);
  }
}
#define XS(T, d, c, v) \
  { \
    long e = 0; \
    R(k, c.n) { \
      T s = {0}; \
      for (long b = c.o[k + 1]; e < b; e++) s ^= v[c.i[e]]; \
      d[k] = s; \
    } \
  }
static F *pdv(PT *p, const F *x5, const F *x4, const F *x3, const F *x0) {
  long ni = p->iu.o[p->pt.n];
  scr(p->ps.n + p->nz + p->pt.n + ni + 16);
  pq(p, x3);
  R(k, p->P->nphi)
    if (~p->pv[k]) {
      V c[3] = {ZV, ZV, ZV};
      MAC(c, VL(QV + 4 * p->pv[k]), G4(x4, p->pl[k]))
      IP[k] = rh3(c);
    } else
      IP[k] = fm(x4[p->pl[k][0] >> 6], x3[p->pl[k][0] & 63]);
  F *c = IP + (p->P->nphi + 3 & -4), *ps = VAL + 4, *d = ps + p->ps.n, *z = d + p->pt.n, y[256];
  for (long i = 0; i < p->npc; i += 4) VS(c + i, vm(G4(IP, p->cp + i), VL(p->cc + i)));
  XS(F, ps, p->ps, IP)
  tens(y, x5, 4, x0);
  for (long i = 0; i < p->nz; i += 4) VS(z + i, vm(G4(y, p->zp + i), G4(ps, p->zs + i)));
  F *u = z + p->nz + 4;
  for (long i = 0; i < ni; i += 4) VS(u + i, vm(G4(y, p->ip + i), G4(ps, p->is + i)));
  long e = 0, g = 0;
  if (p->term) { // without branches: the low bit of a term ends its pattern
    F s = F0, *o = d;
    z[p->nz] = F0;
    for (const u32 *t = p->term; o < d + p->pt.n; t++) {
      *o = s ^= z[*t >> 1];
      s &= _mm_set1_epi32((*t & 1) - 1);
      o += *t & 1;
    }
    R(i, ni) d[p->owner[i]] ^= u[i];
    return d;
  }
  R(k, p->pt.n) {
    F s = F0;
    for (long b = p->pt.o[k + 1]; e < b; e++) s ^= z[p->pt.i[e]];
    for (long b = p->iu.o[k + 1]; g < b; g++) s ^= u[g];
    d[k] = s;
  }
  return d;
}
static void pA(PT *p, const Xv *x, F *o) {
  F *d = pdv(p, x->x[5], x->x[4], x->x[3], x->x[0]);
  long q = 0;
  if (p->cell) {
    u32 s = p->shift, m = (1 << s) - 1;
    R(h, p->nhi) {
      V c[3] = {ZV, ZV, ZV};
      for (long b = p->ho[h + 1]; q < b; q += 4) {
        const u32 *t = p->cell + q, i[4] = {t[0] & m, t[1] & m, t[2] & m, t[3] & m},
                  j[4] = {t[0] >> s, t[1] >> s, t[2] >> s, t[3] >> s};
        MAC(c, G4(OU, i), G4(d, j))
      }
      o[h] = rh3(c);
    }
    return;
  }
  R(h, p->nhi) {
    V c[3] = {ZV, ZV, ZV};
    for (long b = p->ho[h + 1]; q < b; q += 4) MAC(c, G4(OU, p->go + q), G4(d, p->gd + q))
    o[h] = rh3(c);
  }
}
static void pD(PT *p, F (*e)[512], const F *e21, F *o) {
  F *d = pdv(p, e[5], e[4], e[3], e[0]), t[4];
  memset(o, 0, 16 << 15);
  long q = 0;
  R(h, p->nhi) {
    V r = BF(e21[h]), r1 = x64(r);
    for (long b = p->ho[h + 1]; q < b; q += 4) {
      VS(t, vf(G4(d, p->gd + q), r, r1));
      R(i, 4) o[p->go[q + i]] ^= t[i];
    }
  }
}
// ---- lane form: four children a register
static const int XO[9] = {0,
                          64,
                          128,
                          128 + (1 << GB2),
                          192 + (1 << GB2),
                          448 + (1 << GB2),
                          452 + (1 << GB2),
                          516 + (1 << GB2),
                          1028 + (1 << GB2)};
static __thread V *X4, *O4, *I4, *Q4, *S4;
static __thread long nS4;
static void scr4(long n) {
  if (!X4) X4 = at_(64 * (1328 + mO + mI + mQ)), O4 = X4 + 1328, I4 = O4 + mO, Q4 = I4 + mI;
  if (n > nS4) S4 = at_(64 * (nS4 = n > mS ? n : mS));
}
#define XG(g) (X4 + XO[g])
static void pq4(PT *p, const V *y) {
  long e = 0;
  R(c, 4 * p->nvt) {
    V a[3] = {ZV, ZV, ZV};
    long b = p->vo[c + 1];
    if (e == b) {
      Q4[c] = ZV;
      continue;
    }
    for (; e < b; e++) MAC(a, y[p->vi[e]], BF(p->vc[e]))
    Q4[c] = rd3(a);
  }
}
#define RF2(l, m) vx3(l, _mm512_bslli_epi128(m, 8), CL(m, _mm512_set1_epi64(0x87), 1))
static void ps4(PT *p) {
  scr4(p->ps.n + p->nz + p->pt.n);
  pq4(p, XG(3));
  R(k, p->P->nphi) {
    u32 *l = p->pl[k];
    if (~p->pv[k]) {
      V c[3] = {ZV, ZV, ZV}, *q = Q4 + 4 * p->pv[k];
      int z = p->vz[p->pv[k]];
      R(i, 4)
        if (z >> i & 1) MAC(c, q[i], XG(4)[l[i]])
      I4[k] = rd3(c);
    } else
      I4[k] = vm(XG(4)[*l >> 6], XG(3)[*l & 63]);
  }
  V *c = I4 + (p->P->nphi + 3 & -4);
  R(i, p->npc) c[i] = vm(I4[p->cp[i]], BF(p->cc[i]));
  XS(V, S4, p->ps, I4)
}
#define AC2(l, m, v, a, b) l = vx3(l, CL(v, a, 0), CL(v, b, 1)), m = vx3(m, CL(v, a, 0x10), CL(v, b, 0x11));
static void pA4(PT *p, V w, V *o) {
  ps4(p);
  V *d = S4 + p->ps.n, *z = d + p->pt.n, *y = Q4;
  R(s, 4) {
    V a = vm(w, XG(5)[s]);
    R(i, 64) y[128 * s + 2 * i + 1] = x64(y[128 * s + 2 * i] = vm(a, XG(0)[i]));
  }
  R(i, p->nz) z[i] = vf(S4[p->zs[i]], y[2 * p->zp[i]], y[2 * p->zp[i] + 1]);
  long e = 0, g = 0, q = 0;
  R(k, p->pt.n) {
    V l = ZV, m = ZV;
    for (long b = p->pt.o[k + 1]; e < b; e++) l ^= z[p->pt.i[e]];
    for (long b = p->iu.o[k + 1]; g < b; g++) {
      u32 t = p->iu.i[g];
      V v = S4[t & 0xffffff], *r = y + 2 * (t >> 24);
      AC2(l, m, v, r[0], r[1])
    }
    d[k] = RF2(l, m);
  }
  R(h, p->nhi) {
    V c[3] = {o[h], ZV, ZV};
    for (long b = p->ho[h + 1]; q < b; q++) MAC(c, O4[p->go[q]], d[p->gd[q]])
    o[h] = rd3(c);
  }
}
#define XL_(c, k, v) \
  ({ \
    V s_ = ZV; \
    for (long e_ = c.o[k]; e_ < c.o[(k) + 1]; e_++) s_ ^= v[c.i[e_]]; \
    s_; \
  })
// E = pattern weights (kept for pC4); e2 = (e21, e21 X^64) pairs
static void pB4(PT *p, V w, const F *e2, V *E, V *o) {
  ps4(p);
  V *z = S4 + p->ps.n, *y = Q4;
  memset(z, 0, 64 * p->nz);
  memset(y, 0, 32768);
  long g = p->tg.o[1], e = 0, u = 0;
  for (long k = 1; k < p->pt.n; k++) {
    V l = ZV, m = ZV;
    for (long b = p->tg.o[k + 1]; g < b; g++) {
      u32 t = p->tg.i[g];
      V v = O4[t & 32767], r0 = BF(e2[t >> 15 << 1]), r1 = BF(e2[t >> 14 | 1]);
      AC2(l, m, v, r0, r1)
    }
    E[k] = l = RF2(l, m);
    m = x64(l);
    for (long b = p->pt.o[k + 1]; e < b; e++) z[p->pt.i[e]] ^= l;
    for (long b = p->iu.o[k + 1]; u < b; u++) {
      u32 t = p->iu.i[u];
      V v = S4[t & 0xffffff], *r = y + 2 * (t >> 24);
      AC2(r[0], r[1], v, l, m)
    }
  }
  R(i, p->nz) y[2 * p->zp[i]] ^= vm(z[i], S4[p->zs[i]]);
  R(i, 64) {
    V c[3] = {ZV, ZV, ZV};
    R(s, 4) MAC(c, XG(5)[s], RF2(y[128 * s + 2 * i], y[128 * s + 2 * i + 1]))
    o[i] ^= vm(w, rd3(c));
  }
}
AI V cd4(const V *b, long st, const F *c, long n) {
  V a[3] = {ZV, ZV, ZV};
  R(k, n) MAC(a, b[k * st], BF(c[k]))
  return rd3(a);
}
AI V vd4(const V *b, const V *c, long n) {
  V a[3] = {ZV, ZV, ZV};
  R(k, n) MAC(a, b[k], c[k])
  return rd3(a);
}
static void pC4(PT *p, const V *E, const F *e0, V *s, V w, V *o) {
  scr4(p->nq + p->nz);
  V *z = S4 + p->nq;
  memset(S4, 0, 64 * (p->nq + p->nz));
  long e = 0, u = 0;
  for (long k = 1; k < p->pt.n; k++) {
    V l = E[k], m = x64(l);
    for (long b = p->pt.o[k + 1]; e < b; e++) z[p->pt.i[e]] ^= l;
    for (long b = p->iu.o[k + 1]; u < b; u++) S4[p->iq[u] >> 6] ^= vf(BF(e0[p->iq[u] & 63]), l, m);
  }
  R(i, p->nz) S4[p->zq[i]] ^= vm(z[i], BF(e0[p->zp[i] & 63]));
  V y[64];
  R(i, 64) y[i] = vm(w, XG(3)[i]);
  pq4(p, y);
  R(g, p->ng) {
    V d[3] = {ZV, ZV, ZV};
    for (long i = p->gk.o[g]; i < p->gk.o[g + 1]; i++) {
      u32 k = p->gk.i[i];
      V x = XL_(p->kq, k / 2, S4);
      if (k & 1)
        MAC(d, x, BF(p->kc[k / 2]))
      else
        *d ^= x;
    }
    V a = s[g] = rd3(d), *q = o + 256 * p->gs[g], b = x64(a);
    u32 k = p->gp[g], *l = p->pl[k], v = p->pv[k];
    if (~v) {
      R(c, 4)
        if (p->vz[v] >> c & 1) q[l[c]] ^= vf(Q4[4 * v + c], a, b);
    } else
      q[*l >> 6] ^= vf(y[*l & 63], a, b);
  }
}
// lo half: t[g][64] would be child independent; done through the views
static void pL4(PT *p, const V *s, const F *e54, V w, V *o) {
  scr4(0);
  memset(Q4, 0, 256 * p->nvt);
  V c[64][2];
  memset(c, 0, sizeof c);
  R(g, p->ng) {
    u32 k = p->gp[g], *l = p->pl[k], v = p->pv[k];
    const F *q = e54 + 256 * p->gs[g];
    V a = s[g], b = x64(a);
    if (~v) {
      R(i, 4)
        if (p->vz[v] >> i & 1) Q4[4 * v + i] ^= vf(BF(q[l[i]]), a, b);
    } else
      c[*l & 63][0] ^= vf(BF(q[*l >> 6]), a, b);
  }
  long e = 0;
  R(k, 4 * p->nvt) {
    V a = Q4[k], b = x64(a);
    for (long z = p->vo[k + 1]; e < z; e++) {
      V *q = c[p->vi[e]], v = BF(p->vc[e]);
      q[0] = vx3(q[0], CL(v, a, 0), CL(v, b, 1)), q[1] = vx3(q[1], CL(v, a, 0x10), CL(v, b, 0x11));
    }
  }
  R(i, 64) o[i] ^= vm(w, RF2(c[i][0], c[i][1]));
}
void tb_init(void) { f_init(); }
// evaluation and rounds
static __thread W *NB_;
static __thread Xv *XV_;
static void ns_(void) {
  scr(0);
  if (!NB_) NB_ = at_(1024 * (128 * 3 + 2)), XV_ = at_(sizeof(Xv));
}
static F d2(const F *M, long n, const F *hi, const F *lo) {
  F y[512];
  R(i, n) y[i] = fz(hi[i]) ? F0 : fdot(M + 64 * i, lo, 64);
  return fdot(y, hi, n);
}
static void outer(const Xv *x) {
  tens(OU, x->x[7], x->n[7], x->x[6]);
  static __thread long hw;
  if (hw > x->n[7]) memset(OU + 64 * x->n[7], 0, 1024 * (hw - x->n[7]));
  hw = x->n[7];
}
// values of n tables on one tensor: <T, x7 (x) .. (x) x0>, x[g]=0 means e_0; thread safe
void tb_evalm(int n, const u32 *tab, const F *const x_[8], const u32 *len, F *o) {
  ns_();
  Xv *x = XV_;
  mkx(x, x_, len);
  outer(x);
  static __thread W *nb;
  if (!nb) nb = at_(4096 * 262);
  R(l, 4)
    R(i, n)
      if (tab[i] < TP && NLAY(tab[i]) == l) {
        int t = tab[i];
        W *NB_ = nb + 262 * l;
        F *key = NB_[258];
        if (memcmp(key, x->x[2], 2048) || memcmp(key + 128, x->x[0], 1024) || memcmp(key + 192, x->x[5], 64))
          memcpy(key, x->x[2], 2048), memcpy(key + 128, x->x[0], 1024), memcpy(key + 192, x->x[5], 64),
              utr(l, key, key + 128, key + 192, NB_, NB_ + 128, NB_ + 256);
        o[i] = fm(fm(x->x[1][0], *OU), t < TNC ? d2(NB_[t < 4 ? 0 : 128],
                                                    t == 1 || t == 2 ? 20
                                                    : t < 4          ? 128
                                                                     : 116,
                                                    x->x[4], x->x[3])
                                               : fm(x->x[3][0], fdot(NB_[256], x->x[4], 128)));
      }
  R(i, n) {
    int t = tab[i];
    if (t >= TP) {
      PT *p = PTB[t];
      long m = p->nhi + 255 >> 8 << 2;
      memset(SC, 0, 1024 * m);
      pA(p, x, SC);
      o[i] = d2(SC, m, x->x[2], x->x[1]);
    }
  }
}
F tb_sh[128]; // tests only: shifts that a cheating prover adds to the claimed values
// value of claim c of P from the form values; all claims on the same tensor are evaluated at the first; *dn = 0 at the start of a run
F tb_clm(const Pg *P, u32 c, const F *fv, u64 *dn) {
  static __thread F v[128], t[8][512];
  static __thread u8 dd[128];
  if (!*dn) memset(dd, 0, 128), *dn = 1;
  if (!dd[c]) {
    const F *y[8];
    u32 n[8], tb[64], k = 0;
    const u32 *q = P->clm[c].fac;
    F o[64];
    R(g, 8) {
      y[g] = 0;
      n[g] = 1;
      if (~q[g]) {
        Fac *f = P->fac + q[g];
        R(i, n[g] = f->len) t[g][i] = fv[P->S[3][f->off + i]];
        y[g] = t[g];
      }
    }
    R(i, P->nclm)
      if (!memcmp(q, P->clm[i].fac, 32)) tb[k++] = P->clm[i].tab;
    tb_evalm(k, tb, y, n, o);
    k = 0;
    R(i, P->nclm)
      if (!memcmp(q, P->clm[i].fac, 32)) v[i] = o[k++], dd[i] = 1;
  }
  return v[c] ^ tb_sh[c];
}
// If set, this replaces the rounds of dense(). ranked_join.c and top_join.c use it to send their own messages.
void (*tb_hook)(Tr *, F *, long, int, F *);
// nr rounds on flat arrays of np<<nr entries, top bit first
static void dense(Tr *t, F *U, F *W_, long np, int nr, F *pt) {
  if (tb_hook) {
    tb_hook(t, W_, np, nr, pt);
    R(j, np) U[j] = F1;
    return;
  }
  R(i, nr) {
    long h = np << nr - 1 - i, h4 = h & -4;
    F m[2] = {F0, F0}, p = i ? pt[i - 1] : F0;
    V r = BF(p), r1 = x64(r);
    _Pragma("omp parallel if(h>8192)")
    {
      V c[3] = {ZV, ZV, ZV}, d[3] = {ZV, ZV, ZV};
#define FL(A, j) \
  ({ \
    V a_ = VL(A + j); \
    if (i) a_ = vx(a_, vf(vx(a_, VL(A + j + 2 * h)), r, r1)), VS(A + j, a_); \
    a_; \
  })
#define FS(A, j) (i ? A[j] ^= fm(p, A[j] ^ A[j + 2 * h]) : A[j])
      _Pragma("omp for")
      for (long j = 0; j < h4; j += 4) {
        V a = FL(U, j), b = FL(W_, j), e = FL(U, j + h), f = FL(W_, j + h);
        MAC(c, a, b)
        MAC(d, vx(a, e), vx(b, f))
      }
      _Pragma("omp critical")
      m[0] ^= rh3(c), m[1] ^= rh3(d);
    }
    for (long j = h4; j < h; j++) {
      F a = FS(U, j), b = FS(W_, j), e = FS(U, j + h), f = FS(W_, j + h);
      m[0] ^= fm(a, b);
      m[1] ^= fm(a ^ e, b ^ f);
    }
    tr_send(t, m, 2);
    pt[i] = tr_ch(t, 1);
  }
  if (nr)
    R(j, np) U[j] ^= fm(pt[nr - 1], U[j] ^ U[j + np]), W_[j] ^= fm(pt[nr - 1], W_[j] ^ W_[j + np]);
}
typedef struct {
  const u32 *fac;
  int n, c[64], rc, hn, n7;
  long so, eo;
  F *H, lo[64], *h;
  u8 nz[512];
  int tp;
} Set;
double tb_tm[8];
static void ldx(Xv *x, const Pg *P, const Set *s, const F *X) {
  const F *p[8];
  u32 n[8];
  R(g, 8) {
    u32 f = s->fac[g];
    p[g] = ~f ? X + P->fac[f].off : 0;
    n[g] = ~f ? P->fac[f].len : 1;
  }
  mkx(x, p, n);
}
AI V g4p(const F *const *p, long i) {
  return _mm512_mask_broadcast_i32x4(
      _mm512_mask_broadcast_i32x4(_mm512_mask_broadcast_i32x4(BF(p[0][i]), 0xf0, p[1][i]), 0xf00, p[2][i]), 0xf000,
      p[3][i]);
}
static void putu(V *U, long st, const Pg *P, u32 f, int b, const F *const *X) {
  long n = ~f ? P->fac[f].len : 0, o = n ? P->fac[f].off : 0;
  if (n > 1 << b) abort();
  R(i, 1 << b) U[st * i] = i < n ? g4p(X, o + i) : ZV;
  if (!~f) *U = BF(F1);
}
static void ld4(const Pg *P, const Set *s, const F *const *X, int ou) {
  scr4(0);
  R(g, 8) putu(XG(g), 1, P, s->fac[g], GMX[g], X);
  if (ou)
    R(i, s->n7) {
      V a = XG(7)[i], b = x64(a);
      R(j, 64) O4[64 * i + j] = vf(XG(6)[j], a, b);
    }
}
static F *pool(int i, long n) {
  static F *p[8];
  static long z[8];
  if (n > z[i]) free(p[i]), p[i] = ah_(16 * (z[i] = n));
  return p[i];
}
static void cols(F *y, long st, const F *M, long n, const F *e, long es) {
  R(h, 4) {
    V c[4][3];
    memset(c, 0, sizeof c);
    R(j, n) {
      V a = BF(e[j * es]);
      _Pragma("GCC unroll 4")
      R(i, 4) MAC(c[i], a, VL(M + 64 * j + 16 * h + 4 * i))
    }
    R(i, 4) {
      F t[4];
      VS(t, rd3(c[i]));
      R(u, 4) y[st * (16 * h + 4 * i + u)] ^= t[u];
    }
  }
} // y[z] += sum_j e_j M[j][z]
#define PB(n) \
  _Pragma("omp parallel for schedule(dynamic)") \
  for (long J = 0; J < B * (n); J++)
#define BX(n, r) \
  long b = J / (n), r = (n) - 1 - J % (n), ix = r * B + b; \
  const F *Xp[4]; \
  R(j, 4) Xp[j] = X + (4 * b + j < K ? 4 * b + j : 0) * P->nx;
#define TMK(i) tb_tm[i] = now() - t0, t0 = now();
#define CB(z) \
  R(i_, (z)->n) \
    for (int c = (z)->c[i_], tb = P->clm[c].tab, o_ = 1; o_; o_ = 0)
void ac_rounds(Tr *t, const Pg *P, long K, const F *X, const F *wk, const F *wc, F pt[8][9], F *T) {
  static Set S[64];
  static F e[8][512], e21[16384], e2[32768], e54[1024], *h[TMAX], *HN;
  int ns = 0, nc = 0, rs[64], w1[64], n2[64], hn[64];
  long mo[65] = {0}, sz = 0, ez = 0, B = K + 3 >> 2;
  u64 us = 0;
  const u32 *gb = P->gb;
  double t0 = now();
  R(c, P->nclm) {
    const Clm *q = P->clm + c;
    int s = 0;
    int omp_get_max_threads(void), tp = K < 8 && q -> tab >= TP && omp_get_max_threads() > 1;
    while (s < ns && (tp || S[s].tp || memcmp(S[s].fac, q->fac, 32))) s++;
    if (s > 63) abort();
    Set *z = S + s;
    if (s == ns) {
      ns++;
      z->tp = tp;
      z->fac = q->fac;
      z->n = z->hn = 0;
      z->n7 = 1;
      int r = 0;
      while (r < nc && (tp || S[rs[r]].tp || memcmp(S[rs[r]].fac, q->fac, 12))) r++;
      if (r == nc) rs[nc++] = s, w1[r] = 1, n2[r] = hn[r] = 0;
      z->rc = r;
    }
    z->c[z->n++] = c;
    us |= 1ULL << q->tab;
    int a = 116, b = 1, r = z->rc;
    if (q->tab >= TP)
      a = PTB[q->tab]->nhi + 63 >> 6, b = PTB[q->tab]->no;
    else
      z->hn |= q->tab < TNC ? 2 : 1, hn[r] = 116;
    if (q->tab >= TP) w1[r] = 64;
    if (a > n2[r]) n2[r] = a;
    if (b > z->n7) z->n7 = b;
  }
  R(r, nc) mo[r + 1] = mo[r] + n2[r] * w1[r] + 64 * hn[r];
  R(s, ns) {
    S[s].so = sz;
    S[s].eo = ez;
    sz += 1024;
    CB(S + s) if (tb >= TP) sz += PTB[tb]->ng, ez += PTB[tb]->pt.n;
  }
  if (sz < mo[nc]) sz = mo[nc];
  long np = B * nc, nq = B * ns;
  V *M = (V *)pool(0, 4 * B * sz), *U = (V *)pool(1, nq * 2048), *Vv = (V *)pool(2, nq * 2048),
    *sc = (V *)pool(3, 4 * nq), *f5 = (V *)pool(4, 4 * nq), *w4 = (V *)pool(5, 4 * B),
    *Eb = (V *)pool(6, 4 * B * ez + 4);
  w4[B - 1] = ZV;
  memcpy(w4, wk, 16 * K);
#define RD(g, n) \
  dense(t, (F *)U, (F *)Vv, 4 * n, gb[g], pt[g]); \
  memset(e[g], 0, 8192); \
  eqt(pt[g], gb[g], e[g]);
#define PU(g, n, f, val) \
  R(i, 1 << gb[g]) Vv[n * i + ix] = val; \
  putu(U + ix, n, P, f[g], gb[g], Xp);
  PB(nc) {
    BX(nc, r) ns_();
    Xv *x = XV_;
    V *m = M + b * sz + mo[r];
    memset(m, 0, 64 * n2[r] * w1[r]);
    R(j, 4)
      if (4 * b + j < K) {
        F w0 = wk[4 * b + j], *mj = (F *)m + j;
        W *u = NB_, *o = (W *)(m + n2[r] * w1[r]) + j * hn[r];
        memset(o, 0, 1024 * hn[r]);
        R(l, 4) {
          u64 dn = 0;
          R(s0, ns)
            if (S[s0].rc == r && S[s0].hn && !(dn >> s0 & 1)) {
              int any = 0;
              for (int s = s0; s < ns; s++)
                if (S[s].rc == r && S[s].fac[5] == S[s0].fac[5]) {
                  dn |= 1ULL << s;
                  int ld = 0;
                  CB(S + s) if (tb < TP && NLAY(tb) == l) {
                    int pa = tb < 4 ? 1 : tb < 7 ? 2 : 4, f_ = any & pa;
                    any |= pa;
                    if (!ld++) ldx(x, P, S + s, Xp[j]);
                    F w = fm(fm(w0, wc[c]), fm(x->x[6][0], x->x[7][0])), q[128];
                    if (tb >= TNC)
                      (f_ ? axp : scl)(u[256], x->x[4], fm(w, x->x[3][0]), 128);
                    else {
                      scl(q, x->x[4], w, 128);
                      R(i, tb == 1 || tb == 2 ? 20 : tb < 4 ? 128 : 116)
                        (f_ ? axp : scl)(u[i + (tb < 4 ? 0 : 128)], x->x[3], q[i], 64);
                    }
                  }
                }
              if (any && ~any & 1) memset(u, 0, 131072);
              if (any && ~any & 2) memset(u + 128, 0, 131072);
              if (any && ~any & 4) memset(u + 256, 0, 2048);
              if (any) fwd(l, u, u + 128, u + 256, x->x[5], o);
            }
        }
        R(i, hn[r]) mj[4 * i * w1[r]] = fdot(o[i], x->x[0], 64);
      }
    R(s, ns)
      if (S[s].rc == r) {
        int ld = 0;
        CB(S + s) if (tb >= TP) {
          if (!ld++) ld4(P, S + s, Xp, 1);
          pA4(PTB[tb], vm(w4[b], BF(wc[c])), m);
        }
      }
    V y[64];
    putu(y, 1, P, S[rs[r]].fac[1], 6, Xp);
    PU(2, np, S[rs[r]].fac, i < n2[r] ? vd4(m + w1[r] * i, y, w1[r]) : ZV)
  }
  TMK(0)
  RD(2, np) memcpy(sc, U, 64 * np);
  PB(nc) {
    BX(nc, r) V *m = M + b * sz + mo[r];
    PU(1, np, S[rs[r]].fac, i < w1[r] ? vm(sc[ix], cd4(m + i, w1[r], e[2], n2[r])) : ZV)
  }
  RD(1, np) R(i, np) sc[i] = vm(sc[i], U[i]);
  tens(e21, e[2], 1 << GB2, e[1]);
  R(i, 64 << GB2) e2[2 * i] = e21[i], e2[2 * i + 1] = fm(e21[i], _mm_set_epi64x(1, 0));
  TMK(1)
  PB(nc) {
    BX(nc, r) V y[64];
    memset(y, 0, 4096);
    R(j, 4)
      if (4 * b + j < K) {
        W *o = (W *)(M + b * sz + mo[r] + n2[r] * w1[r]) + j * hn[r];
        cols((F *)y + j, 4, *o, hn[r], e21, 64);
      }
    R(s, ns)
      if (S[s].rc == r) {
        int ld = 0;
        V *E = Eb + b * ez + S[s].eo;
        CB(S + s) if (tb >= TP) {
          if (!ld++) ld4(P, S + s, Xp, 1);
          pB4(PTB[tb], vm(w4[b], BF(wc[c])), e2, E, y);
          E += PTB[tb]->pt.n;
        }
      }
    PU(0, np, S[rs[r]].fac, vm(sc[ix], y[i]))
  }
  TMK(2)
  RD(0, np) R(i, np) U[i] = vm(vm(sc[i], U[i]), w4[i % B]);
  R(i, nq) sc[i] = U[S[i / B].rc * B + i % B];
  if (!HN) HN = ap_(16L * 11 << 15);
  _Pragma("omp parallel for schedule(dynamic)")
  for (int i = 0; i < 16; i++) {
    int l = i >> 2, s = i & 3;
    if (us & 2047) {
      F q[4] = {F0, F0, F0, F0}, c[128];
      q[s] = e[1][0];
      ns_();
      utr(l, e[2], e[0], q, (W *)(HN + (l * 4 + s << 13)), l ? (W *)(HN + ((3 + l) * 4 + s << 13)) : NB_, (W *)c);
      R(j, 128) HN[((7 + l) * 4 + s << 13) + 64 * j] = c[j];
    }
  }
  _Pragma("omp parallel for schedule(dynamic)")
  for (int s = 0; s < ns; s++)
    if (S[s].hn) {
      Set *z = S + s;
      if (!z->H) z->H = ap_(16 << 15);
      memset(z->H, 0, 16 << 15);
      CB(z) if (tb < TP) axp(z->H, HN + (tb << 15), wc[c], 1 << 15);
      R(j, 512) {
        V a = ZV;
        R(i, 16) a |= VL(z->H + 64 * j + 4 * i);
        z->nz[j] = _mm512_test_epi64_mask(a, a) > 0;
      }
    }
  TMK(3)
  PB(ns) {
    BX(ns, s) Set *z = S + s;
    V *m = M + b * sz + z->so, *q = m + 1024, w = sc[ix], y[64], *E = Eb + b * ez + z->eo;
    ld4(P, z, Xp, 0);
    *O4 = vm(*XG(6), *XG(7));
    memset(m, 0, 65536);
    if (z->hn) {
      V a = vm(w, *O4);
      R(i, 64) y[i] = vm(a, XG(3)[i]);
      R(j, 512)
        if (z->nz[j]) m[j / 128 * 256 + j % 128] = cd4(y, 1, z->H + 64 * j, z->hn & 2 ? 64 : 1);
    }
    CB(z) if (tb >= TP) pC4(PTB[tb], E, e[0], q, vm(w, BF(wc[c])), m), E += PTB[tb]->pt.n, q += PTB[tb]->ng;
    PU(5, nq, z->fac, vd4(m + 256 * i, XG(4), 128))
  }
  TMK(4)
  RD(5, nq) memcpy(f5, U, 64 * nq);
  PB(ns) {
    BX(ns, s) V *m = M + b * sz + S[s].so;
    PU(4, nq, S[s].fac, i < 128 ? vm(f5[ix], cd4(m + i, 256, e[5], 4)) : ZV)
  }
  RD(4, nq) R(i, nq) sc[i] = vm(sc[i], vm(f5[i], U[i]));
  R(i, 4) scl(e54 + 256 * i, e[4], e[5][i], 256);
  _Pragma("omp parallel for schedule(dynamic)")
  for (int s = 0; s < ns; s++)
    if (S[s].hn) {
      memset(S[s].lo, 0, 1024);
      R(j, 4) cols(S[s].lo, 1, S[s].H + 8192 * j, 128, e54 + 256 * j, 1);
    }
  PB(ns) {
    BX(ns, s) Set *z = S + s;
    V *q = M + b * sz + z->so + 1024, y[64];
    memset(y, 0, 4096);
    if (z->hn) {
      V a = BF(F1);
      R(g, 2)
        if (~z->fac[6 + g]) a = vm(a, g4p(Xp, P->fac[z->fac[6 + g]].off));
      R(i, 64) y[i] = vm(a, BF(z->lo[i]));
    }
    CB(z) if (tb >= TP) pL4(PTB[tb], q, e54, BF(wc[c]), y), q += PTB[tb]->ng;
    PU(3, nq, z->fac, vm(sc[ix], y[i]))
  }
  RD(3, nq) R(i, nq) sc[i] = vm(sc[i], U[i]);
  TMK(5)
  _Pragma("omp parallel for schedule(dynamic)")
  for (int b = TMAX - 1; b >= 0; b--)
    if (us >> b & 1) {
      if (!h[b]) h[b] = ap_(16 << 15);
      if (b >= TP)
        pD(PTB[b], e, e21, h[b]);
      else {
        F a = F0;
        R(s, 4) a ^= d2(HN + (b * 4 + s << 13), 128, e54 + 256 * s, e[3]);
        *h[b] = a;
      }
    }
  R(s, ns) {
    Set *z = S + s;
    if (!z->h) z->h = ap_(16 << 15);
    memset(z->h, 0, 1024 * z->n7);
    CB(z) axp(z->h, h[tb], wc[c], tb < TP ? 4 : 64 * z->n7);
  }
  PB(ns) {
    BX(ns, s) Set *z = S + s;
    V y[64];
    putu(y, 1, P, z->fac[6], 6, Xp);
    R(i, 64) y[i] = vm(y[i], sc[ix]);
    PU(7, nq, z->fac, i < z->n7 ? cd4(y, 1, z->h + 64 * i, 64) : ZV)
  }
  RD(7, nq) R(i, nq) sc[i] = vm(sc[i], U[i]);
  R(s, ns) memset(S[s].lo, 0, 1024), cols(S[s].lo, 1, S[s].h, S[s].n7, e[7], 1);
  PB(ns){BX(ns, s) PU(6, nq, S[s].fac, vm(sc[ix], BF(S[s].lo[i])))} RD(6, nq) R(b, TMAX) if (us >> b & 1) T[b] =
      d2(h[b], b < TP ? 4 : 512, e[7], e[6]);
  TMK(6)
}
// digest of the expanded gate tables: for l, kq = e_p, sel = e_s, e_z = X^z, the 258 x 64 words of NU, NW, NC; BLAKE3 of the 2,048 digests
void tb_ndg(u8 *o) {
  static u8 d[2048][32];
  _Pragma("omp parallel for")
  for (int i = 0; i < 2048; i++) {
    F k[128] = {0}, e[64], s[4] = {0};
    W *u = aligned_alloc(64, 262 * 1024);
    memset(u, 0, 262 * 1024);
    k[i >> 2 & 127] = s[i & 3] = F1;
    for (int z = 0; z < 64; z++) e[z] = uf((u128)1 << z);
    utr(i >> 9, k, e, s, u, u + 128, u + 256);
    b3(d[i], 32, u, 258 * 1024);
    free(u);
  }
  b3(o, 32, d, sizeof d);
}
#include "table_bytes.h"
