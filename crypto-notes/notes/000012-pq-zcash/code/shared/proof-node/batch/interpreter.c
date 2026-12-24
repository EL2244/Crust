// interpreter (native check and witness), lane prover and its tail
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#if FORM < 3
#include "formats.h"
#endif
#define R(i, n) for (long i = 0; i < (long)(n); i++)
#define PF _Pragma("omp parallel for schedule(dynamic)")
#define CL _mm512_clmulepi64_epi128
#define BF _mm512_broadcast_i32x4
#define BQ _mm512_set1_epi64
#define ZV _mm512_setzero_si512()
#define U _Pragma("GCC unroll 16")
#define MAC(c, x, y) \
  { \
    V x_ = x, y_ = y; \
    (c)[0] = vx((c)[0], CL(x_, y_, 0)); \
    (c)[1] = vx((c)[1], CL(x_, y_, 0x11)); \
    (c)[2] = vx3((c)[2], CL(x_, y_, 1), CL(x_, y_, 0x10)); \
  }
AI V red3(V *c) { return vred(vx(c[0], _mm512_bslli_epi128(c[2], 8)), vx(c[1], _mm512_bsrli_epi128(c[2], 8))); }
typedef struct {
  F l, m, h;
} W3;
#define C1_ _mm_clmulepi64_si128
AI void mc(W3 *w, F a, F b) {
  w->l ^= C1_(a, b, 0);
  w->h ^= C1_(a, b, 17);
  w->m ^= C1_(a, b, 1) ^ C1_(a, b, 16);
}
AI F rd(W3 w) { return fred(w.l ^ _mm_slli_si128(w.m, 8), w.h ^ _mm_srli_si128(w.m, 8)); }
static void eqt(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (long i = (1L << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = fx(o[i], x);
      o[2 * i + 1] = x;
    }
}
static int lg(long n) {
  int k = 0;
  while (1L << k < n) k++;
  return k;
}
static F qd(F v, F *m, F r) { return m[0] ^ fm(r, v ^ m[1] ^ fm(r, m[1])); }
static void fold(F *a, long h, F r) {
  long i = 0;
  V r0 = BF(r), r1 = BF(fm(r, _mm_set_epi64x(1, 0)));
  for (; i + 4 <= h; i += 4) {
    V x = VL(a + i), d = vx(x, VL(a + i + h)), l = vx3(x, CL(d, r0, 0), CL(d, r1, 1)),
      u = vx(CL(d, r0, 0x10), CL(d, r1, 0x11));
    VS(a + i, vx3(l, _mm512_bslli_epi128(u, 8), CL(u, BQ(0x87), 1)));
  }
  for (; i < h; i++) a[i] ^= fm(r, a[i] ^ a[i + h]);
}
static void q2(const F *a, const F *b, long h, F *m) {
  V c[6] = {ZV, ZV, ZV, ZV, ZV, ZV};
  long i = 0;
  for (; i + 4 <= h; i += 4) {
    V x = VL(a + i), y = VL(b + i);
    MAC(c, x, y)
    MAC(c + 3, vx(x, VL(a + i + h)), vx(y, VL(b + i + h)))
  }
  m[0] ^= vh(red3(c));
  m[1] ^= vh(red3(c + 3));
  for (; i < h; i++) m[0] ^= fm(a[i], b[i]), m[1] ^= fm(a[i] ^ a[i + h], b[i] ^ b[i + h]);
}
static void eqv(const F *r, int n, F *o) {
  if (n < 8) return eqt(r, n, o);
  F a[64], *b = malloc(16L << n - 6);
  eqv(r, n - 6, b);
  eqt(r + n - 6, 6, a);
  _Pragma("omp parallel for if(n>15)")
  R(i, 1L << n - 6) {
    V x = BF(b[i]), y = BF(fm(b[i], _mm_set_epi64x(1, 0)));
    R(j, 16) {
      V d = VL(a + 4 * j), u = vx(CL(d, x, 0x10), CL(d, y, 0x11));
      VS(o + 64 * i + 4 * j, vx3(vx(CL(d, x, 0), CL(d, y, 1)), _mm512_bslli_epi128(u, 8), CL(u, BQ(0x87), 1)));
    }
  }
  free(b);
}
// per-program data
typedef struct {
  u8 n, b[16];
  u32 mk;
  F *t;
} Vw;
typedef struct {
  const Pg *P;
  Vw *vw;
  u32 *ew, *ac, *co, *cp, *oa, *ob, *of, ncol, nop;
  F *om;
} Px;
static Px PX[80];
static int npx;
static int c64(const void *a, const void *b) { return *(u64 *)a < *(u64 *)b ? -1 : *(u64 *)a > *(u64 *)b; }
Px *gk_px(const Pg *P) {
  R(i, npx)
    if (PX[i].P == P) return PX + i;
  Px *x = PX + npx++;
  x->P = P;
  x->vw = calloc(P->nview, sizeof(Vw));
  R(v, P->nview) {
    Vw *w = x->vw + v;
    const F *m = P->view + 128 * v;
    R(i, 128)
      if (!fz(m[i])) w->mk |= 1u << i / 4;
    R(b, 16)
      if (w->mk >> 2 * b & 3) w->b[w->n++] = b;
    w->t = aligned_alloc(64, 4096 * w->n);
    R(j, w->n) {
      F *t = w->t + 256 * j;
      *t = F0;
      R(k, 8)
        R(i, 1 << k) t[(1 << k) + i] = t[i] ^ m[8 * w->b[j] + k];
    }
  }
  x->ew = malloc(8L * P->nent);
  if (P->ncoef >> 20 || P->nview >> 12) abort();
  R(e, P->nent) {
    u32 *a = P->atom + 3 * P->ent[2 * e];
    x->ew[2 * e] = a[2];
    x->ew[2 * e + 1] = P->phi[2 * a[1] + 1] << 20 | P->ent[2 * e + 1];
  }
  u64 *k = malloc(8L * P->natom);
  long n = 0;
#define KEY(a) ((u64)(a[0] >> P->inb) << 40 | (u64)P->phi[2 * a[1]] << 24 | a[1])
  R(i, P->natom) k[i] = KEY((P->atom + 3 * i));
  qsort(k, P->natom, 8, c64);
  R(i, P->natom)
    if (!n || k[n - 1] != k[i]) k[n++] = k[i];
  x->ncol = n;
  x->co = calloc(4, P->nu + 1);
  x->cp = malloc(4 * n);
  R(i, n) x->cp[i] = k[i] & 0xffffff, x->co[(k[i] >> 40) + 1] = i + 1;
  R(i, P->nu)
    if (x->co[i + 1] < x->co[i]) x->co[i + 1] = x->co[i];
  x->ac = malloc(4L * P->natom);
  R(i, P->natom) {
    u32 *a = P->atom + 3 * i;
    u64 y = KEY(a);
    x->ac[i] = (u64 *)bsearch(&y, k, n, 8, c64) - k << P->inb | (a[0] & 63) << 3 | a[0] >> 6 & 7;
  }
  free(k);
  u32 *id = calloc(4, P->nform);
  x->of = malloc(4L * P->nform);
  x->oa = malloc(8L * P->ns);
  x->ob = x->oa + P->ns;
  x->nop = 1;
  *x->of = 0;
  R(s, 2)
    R(p, P->ns) {
      u32 f = P->S[s][p];
      if (f && !id[f]) x->of[id[f] = x->nop++] = f;
      x->oa[s * P->ns + p] = id[f];
    }
  while (x->nop & 3) x->of[x->nop++] = 0;
  free(id);
  x->om = aligned_alloc(64, 16L << P->sp);
  return x;
}
AI F vap(const Vw *w, const F *x) {
  F r = F0;
  for (int j = 0; j < w->n; j++) r ^= w->t[256 * j + ((u8 *)x)[w->b[j]]];
  return r;
}
#include "fast_eval.h"
V *gk_raw;
F gk_cd; // tests: word cw is shifted by gk_cd where it is defined
static void putraw(const Pg *P, long k, u32 pos, const u32 *cv, const u32 *m) {
  u32 q = pos >> 3,
      *o = (u32 *)(gk_raw + (((long)(q >> 7) << Gg) + k) * TS + 32 * (q >> 1 & 63)) + 2 * (pos & 7) + (q & 1);
  R(i, 8) o[16 * i] = cv[i], o[128 + 16 * i] = P->ct[8 * q + i];
  R(i, 16) o[256 + 16 * i] = m[i];
}
// returns the number of false rows; k>=0 writes the calls of client k; er = (slot, error) of the first 64
long gk_run(const Pg *P, const u8 *in, F *w, F *fv, long k, F *er, long cw) {
  Px *x = gk_px(P);
  u32 fi = 1, ni = 0, n0 = 0;
  u64 dn = 0;
  const Gx *gx;
  F iv[512];
  if (fv != w + P->nword) abort();
  _Pragma("omp critical(gx)")
  gx = gx_of(x);
  long bad = 0;
  memset(w, 0, 16L * P->nword);
  *w = F1;
  *fv = F0;
#define EV(n) fi = gx_to(x, gx, w, fv, fi, n);
#define HK(i) \
  if (i == cw) w[i] ^= gk_cd;
#define BAD(p, e) \
  { \
    if (er && bad < 64) er[2 * bad] = uf(p), er[2 * bad + 1] = e; \
    bad++; \
  }
  for (const u32 *p = P->op; *p;) switch (*p) {
    case 1:
      memcpy(w + p[1], in, p[2]);
      in += p[2];
      if (~p[3]) w[p[1]] ^= P->coef[p[3]];
      HK(p[1])
      p += 4;
      break;
    case 2: {
      EV(p[4]) u32 c = P->S[2][p[1]];
      W3
      a = {fv[c], F0, F0};
      for (u32 i = p[1]; i < p[1] + p[2]; i++) mc(&a, fv[P->S[0][i]], fv[P->S[1][i]]);
      F y = p[2] ? rd(a) : a.l;
      if (~p[3]) {
        w[p[3]] = y;
        if (p[3] == cw) {
          w[cw] ^= gk_cd;
          BAD(p[1], gk_cd)
        }
        fv[c] ^= w[p[3]];
      } else if (!fz(y))
        BAD(p[1], y)
      p += 5;
      break;
    }
    case 4:
      EV(p[4]) if (gx->run[ni]) gx_inv(x, gx, w, n0 = ni, iv);
      w[p[1]] = fm(fv[p[2]], iv[ni++ - n0]);
      HK(p[1])
      p += 5;
      break;
    case 5: {
      EV(p[5]) int b = fz(fv[p[2]]) ? 0 : 2;
      w[p[1] + b] = fv[p[3]];
      w[p[1] + b + 1] = fv[p[4]];
      memcpy(w + p[1] + 2 - b, in, 32);
      in += 32;
      R(i, 4) HK(p[1] + i)
      p += 6;
      break;
    }
    case 6: {
      F a[6], o[4];
      R(i, 6) a[i] = w[p[2 + i]];
      const u32 *c = P->ct + (p[1] & -8);
      NOT_TOP(if (FGN(c[4]) && c[5] == GHI) {
        F *s = w + p[8];
        fg1((u32 *)a, (u32 *)(a + 2), c[4], (u32 *)o);
        s[0] = o[0] ^ (s[2] = o[2] ^ a[0]);
        s[1] = o[1] ^ (s[3] = o[3] ^ a[1]);
      } else)
      gx_b3(a, c, w + p[8]);
      if (k >= 0) putraw(P, k, p[1], (u32 *)a, (u32 *)(a + 2));
      p += 9;
      break;
    }
    case 7: {
      EV(p[3]) F tb_clm(const Pg *, u32, const F *, u64 *);
      w[p[2]] = tb_clm(P, p[1], fv, &dn);
      HK(p[2])
      p += 4;
      break;
    }
    }
  EV(P->nform) return bad;
}
#if FORM > 1
F *gk_om(const Pg *P, const F *nu) {
  F *o = gk_px(P)->om;
  eqv(nu, P->sp, o);
  for (int s = 1; s < 13; s++)
    for (long p = P->cls[s]; p < P->cls[s - 1]; p += 1 << s) {
      F x = F0;
      R(i, 1 << s) x ^= o[p + i];
      R(i, 1 << s) o[p + i] = x;
    }
  memset(o + P->ns, 0, 16 * ((1L << P->sp) - P->ns));
  return o;
}
AI V gab(V x, const u64 *m) {
  V r;
  asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0" : "=v"(r) : "v"(x), "m"(*m));
  return r;
}
AI void t8(V *a) {
  V b[8], c[8];
  U for (int i = 0; i < 8; i += 2) {
    b[i] = _mm512_unpacklo_epi64(a[i], a[i + 1]);
    b[i + 1] = _mm512_unpackhi_epi64(a[i], a[i + 1]);
  }
  U for (int h = 0; h < 8; h += 4) U for (int i = 0; i < 2; i++) {
    c[h + i] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0x88);
    c[h + i + 2] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0xdd);
  }
  U for (int i = 0; i < 4; i++) {
    a[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88);
    a[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
  }
}
static V PI_, IB_, MA_, MB_;
static void mk8(const F *w, u64 *M) {
  V a = VL(w), b = VL(w + 4), s = BQ(0x0102040810204080ULL);
  VS(M, _mm512_gf2p8affine_epi64_epi8(s, _mm512_permutex2var_epi8(a, MA_, b), 0));
  VS(M + 8, _mm512_gf2p8affine_epi64_epi8(s, _mm512_permutex2var_epi8(a, MB_, b), 0));
}
#define TRB(x) _mm512_gf2p8affine_epi64_epi8(BQ(0x8040201008040201ULL), _mm512_permutexvar_epi8(PI_, x), 0)
AI void ac16(V *a, const V *const *p, long o, long n, const u64 *M) {
  V s[16];
  U for (int i = 0; i < 16; i++) s[i] = a[i];
  for (long g = 0; g < n; g++, M += 16) {
    V x = TRB(p[g][o]);
    _mm_prefetch((char *)(p[g] + o + 3), _MM_HINT_T0);
    U for (int i = 0; i < 16; i++) s[i] = vx(s[i], gab(x, M + i));
  }
  U for (int i = 0; i < 16; i++) a[i] = s[i];
}
AI void o16(V *a, F *d) {
  V t[16];
  b3t16((u8 *)a, 64, t);
  U for (int j = 0; j < 16; j++) VS(d + 4 * j, _mm512_permutexvar_epi8(IB_, t[j]));
}
static long bu(const Pg *P, int l, int a, int b) {
  return b < 2 * P->C ? 4 * (l * C0 * Ga[0] + a * P->C + b / 2) + (b & 1)
                      : 4 * GnEu + l * H0 * Ga[0] + a * P->H + b - 2 * P->C;
}
extern F eb_u[8][2048], eb_v[8], eb_p[2][2048];
int gk_ch; // tests only: a cheating prover adjusts a last value so that the sumcheck's final equation holds
double gk_tm[12];
static F *SC, *HC, *T6, *WF_, *SU;
static u64 *MX;
void gk_init(IF_RANKED(Fm *f) IF_TOP(const Pg *P)) {
  f_init();
  u8 b[64], c[64];
  R(q, 8)
    R(n, 8) b[8 * q + 7 - n] = 8 * n + q;
  PI_ = VL(b);
  R(o, 16)
    R(k, 4) b[16 * k + o] = 4 * o + k;
  IB_ = VL(b);
  R(o, 8)
    R(k, 8) b[8 * o + 7 - k] = 16 * k + o, c[8 * o + 7 - k] = 16 * k + o + 8;
  MA_ = VL(b);
  MB_ = VL(c);
  long n = 0, m = 0, z = 0;
  IF_RANKED(R(l, f->nl)) {
    Px *x = gk_px(IF_RANKED(f->P[l]) IF_TOP(P));
    if (n < x->ncol << x->P->inb) n = x->ncol << x->P->inb;
    if (m < 1 << x->P->sp) m = 1 << x->P->sp;
    if (z < x->P->nform) z = x->P->nform;
  }
  SC = big(16 * n);
  HC = big(16 * n);
  T6 = big(80 * m);
  WF_ = big(16 * z);
  SU = big(16 << 19);
  MX = big(8192L IF_RANKED(*f->a[0] << f->g + 1) IF_TOP(<< Gg + 1));
}
// lists read by the tail: places with their columns; cell of an entry; slots of a form; entries of a column
static u32 *GM_, *TK_, *EX_, *FO_, *FS_, *CO_, *CE_, ntk;
static V PM_;
static void tl_init(const Pg *P, Px *x) {
  u8 b[64];
  R(i, 64) b[i] = i % 8 * 8 + i / 8;
  PM_ = VL(b);
  TK_ = malloc(12L * x->ncol + 12);
  R(u, P->nu - 1)
    for (u32 c = x->co[u], q = -1; c < x->co[u + 1]; c++) {
      u32 p = P->phi[2 * x->cp[c]];
      if (p < 20) p &= -2;
      if (p != q) TK_[3 * ntk] = u, TK_[3 * ntk + 1] = q = p, TK_[3 * ntk++ + 2] = c;
    }
  TK_[3 * ntk + 2] = x->co[P->nu - 1];
  EX_ = malloc(8L * P->nent + 256);
  FO_ = calloc(4, P->nform + 2);
  CO_ = calloc(4, x->ncol + 2);
  R(e, P->nent) CO_[((EX_[2 * e] = x->ac[P->ent[2 * e]]) >> 9) + 2]++, EX_[2 * e + 1] = P->ent[2 * e + 1];
  memset(EX_ + 2 * P->nent, 0, 256);
  R(j, 4)
    R(p, j < 3 ? P->ns : P->nx)
      if (P->S[j][p]) FO_[P->S[j][p] + 2]++;
  R(f, P->nform) FO_[f + 2] += FO_[f + 1];
  R(c, x->ncol) CO_[c + 2] += CO_[c + 1];
  GM_ = calloc(4, x->ncol);
  R(e, P->nent) GM_[EX_[2 * e] >> 9] |= 1 << (EX_[2 * e] >> 2 & 15);
  FS_ = calloc(4, FO_[P->nform + 1] + 64);
  CE_ = calloc(8, P->nent + 64);
  R(j, 4)
    R(p, j < 3 ? P->ns : P->nx)
      if (P->S[j][p]) FS_[FO_[P->S[j][p] + 1]++] = j << P->sp | p;
  if (P->nform >> 23) abort();
  R(f, P->nform)
    for (u32 e = P->fo[f]; e < P->fo[f + 1]; e++) {
      u32 *o = CE_ + 2 * CO_[(EX_[2 * e] >> 9) + 1]++;
      o[0] = f << 9 | EX_[2 * e] & 511;
      o[1] = EX_[2 * e + 1];
    }
}
// columns of one place (a hint word, or a word of two calls): bytes of 64 words a register, eight clients a pass
static void scol(const Pg *P, Px *x, const V *IN, const u32 *q, const F *e, long ng) {
  static __thread V *y;
  if (!y) y = big(64 * 2400);
  u64 *M = (u64 *)(y + 2048);
  int u = *q, pl = q[1], nl = pl < 20 ? 4 : 2, o[130];
  for (long k0 = 0; k0 < ng; k0 += 8) {
    int kc = ng - k0 < 8 ? ng - k0 : 8;
    R(k, kc)
      R(i, nl) {
        const V *b = BLK(IN, bu(P, 0, 0, 2 * u + (nl > 2 ? !(i % 3) : pl > 35)), k0 + k) +
                     (nl > 2 ? pl / 2 + 10 * (i > 1) : (pl - 20 & 15) * 2 + i);
        R(g, 8) {
          V z[8];
          U for (int j = 0; j < 8; j++) z[j] = _mm512_permutexvar_epi8(PM_, b[256 * g + 32 * j]);
          t8(z);
          U for (int j = 0; j < 8; j++) y[256 * k + 32 * g + 8 * i + j] = z[j];
        }
      }
    for (u32 c = q[2]; c < q[5]; c++) {
      const u32 *f = P->phi + 2 * x->cp[c];
      const F *vw = P->view + 128 * f[1];
      int n = 0;
      R(t, 16) {
        F s[8];
        R(i, 8) s[i] = vw[nl > 2 ? i % 4 * 32 + t % 4 * 8 + (i & 4) + t / 4 : 8 * t + i];
        V a = VL(s), b = VL(s + 4);
        if (!_mm512_test_epi64_mask(a | b, a | b)) continue;
        R(k, kc) {
          if (ng > 1) VS(s, vm(a, BF(e[k0 + k]))), VS(s + 4, vm(b, BF(e[k0 + k])));
          mk8(s, M + 16 * n);
          o[n++] = 256 * k + (nl > 2 ? t / 4 * 8 + *f % 2 * 4 + t % 4 : t);
        }
      }
      o[n] = 0;
      memset(M + 16 * n, 0, 128);
      R(g, 8) {
        V a[16], *d = (V *)SC + 128L * c + 16 * g;
        U for (int i = 0; i < 16; i++) a[i] = k0 ? d[i] : ZV;
        for (int j = 0; j < n; j += 2) {
          V s = y[32 * g + o[j]], t = y[32 * g + o[j + 1]];
          U for (int i = 0; i < 16; i++) a[i] = vx3(a[i], gab(s, M + 16 * j + i), gab(t, M + 16 * j + 16 + i));
        }
        if (k0 + 8 < ng) {
          U for (int i = 0; i < 16; i++) d[i] = a[i];
        } else
          o16(a, (F *)d);
      }
    }
  }
}
// a column under three coins at once; values at {0, 1, inf}^3
AI void fold3(V *a, u32 m, const V *e) {
  R(z, 16) {
    V l = ZV, u = ZV;
    if (m >> z & 1) {
      U for (int j = 0; j < 8; j++) {
        V d = a[16 * j + z];
        l = vx3(l, CL(d, e[j], 0), CL(d, e[8 + j], 1));
        u = vx3(u, CL(d, e[j], 0x10), CL(d, e[8 + j], 0x11));
      }
    }
    a[z] = vx3(l, _mm512_bslli_epi128(u, 8), CL(u, BQ(0x87), 1));
  }
}
#define M3_(c, a0, a1, b0, b1) \
  { \
    V p0 = a0, p1 = a1, q0 = b0, q1 = b1; \
    MAC(c, p0, q0) \
    MAC(c + 3, p1, q1) \
    MAC(c + 6, vx(p0, p1), vx(q0, q1)) \
  }
AI void g9(V *c, V a0, V a1, V a2, V a3, V b0, V b1, V b2, V b3) {
  M3_(c, a0, a1, b0, b1)
  M3_(c + 9, a2, a3, b2, b3)
  M3_(c + 18, vx(a0, a2), vx(a1, a3), vx(b0, b2), vx(b1, b3))
}
static __attribute__((noinline)) void g27(V *c, const V *a, const V *b) {
  g9(c, a[0], a[16], a[32], a[48], b[0], b[16], b[32], b[48]);
  g9(c + 27, a[64], a[80], a[96], a[112], b[64], b[80], b[96], b[112]);
  g9(c + 54, vx(a[0], a[64]), vx(a[16], a[80]), vx(a[32], a[96]), vx(a[48], a[112]), vx(b[0], b[64]), vx(b[16], b[80]),
     vx(b[32], b[96]), vx(b[48], b[112]));
}
#define LZ(X, o) ((o) < n4 ? VL(X + (o)) : ZV)
#define FD_(x, y) \
  ({ \
    V x_ = x, d_ = vx(x_, y), u_ = vx(CL(d_, r0, 0x10), CL(d_, r1, 0x11)); \
    vx3(vx3(x_, CL(d_, r0, 0), CL(d_, r1, 1)), _mm512_bslli_epi128(u_, 8), CL(u_, BQ(0x87), 1)); \
  })
#define TM(i) \
  { \
    double q = now(); \
    gk_tm[i] += q - t0; \
    t0 = q; \
  }
void gk_tail(Tr *t, const Pg *P, int l, const V *IN, F v, const F *rp, int ln, F *om, F *kap, const F *pb, Wt *w,
             F *s) {
  double t0 = now();
  Px *x = gk_px(P);
  int ib = P->inb, nb = 2 * P->C + P->H, ub = lg(P->nu);
  long ng = Ga[l] << Gg, n = 1L << P->sp;
  static F e[8192], ei[512];
  F m[4], rho[24], rc[24], sg[4];
  memset(e, 0, 128);
  eqt(rp, ln, e);
  if (!TK_) tl_init(P, x);
  PF R(j, ntk) scol(P, x, IN, TK_ + 3 * j, e, ng);
  for (long c = x->co[P->nu - 1]; c < x->ncol; c++)
    memset(SC + (c << ib), 0, 16 << ib), SC[c << ib] = pb[P->phi[2 * x->cp[c]] - 52];
  TM(0)
  F *A = T6, *B = A + n, *C = B + n, *D = C + n, *Kp = D + n, *O = om, dk = F1;
  long nd = 4, n4 = P->ns + 3 & -4;
  while (nd < P->nx) nd *= 2;
  _Pragma("omp parallel")
  {
    _Pragma("omp for schedule(dynamic,2048)")
    R(f, P->nform) {
      F a = F0;
      for (u32 k = P->fo[f]; k < P->fo[f + 1]; k++) {
        _mm_prefetch((char *)(SC + EX_[2 * k + 48]), _MM_HINT_T0);
        F y = SC[EX_[2 * k]];
        a ^= EX_[2 * k + 1] ? fm(y, P->coef[EX_[2 * k + 1]]) : y;
      }
      WF_[f] = a;
    }
    _Pragma("omp for schedule(dynamic)")
    for (long j = 0; j < 3 * n; j += 4096) {
      const u32 *s = P->S[j / n] + j % n;
      long z = (long)P->ns - j % n;
      z = z < 0 ? 0 : z > 4096 ? 4096 : z;
      R(p, z) T6[j + p] = WF_[s[p]];
      if (z || j % n < n / 2) memset(T6 + j + z, 0, 16 * (4096 - z));
    }
  }
  memset(D, 0, 16 * nd);
  memset(Kp, 0, 16 * nd);
  R(p, P->nx) D[p] = WF_[P->S[3][p]];
  memcpy(Kp, kap, 16L * P->nx);
  F ds = fdot(D, Kp, nd);
  if (getenv("DBG")) {
    F y = ds;
    R(p, n) y ^= fm(O[p], C[p] ^ fm(A[p], B[p]));
    printf("lane %d slot claim ok %d\n", l, fe(y, v));
  }
  R(i, P->sp) {
    n /= 2;
    m[0] = m[1] = m[2] = F0;
    long st = n < 2048 ? n : 2048;
    V r0 = BF(i ? rho[i - 1] : F0), r1 = BF(fm(i ? rho[i - 1] : F0, _mm_set_epi64x(1, 0)));
    if (n >= nd)
      m[0] = m[1] = fm(ds, fs(dk));
    else {
      if (2 * n == nd)
        R(p, nd) D[p] = fm(D[p], dk), Kp[p] = fm(Kp[p], dk);
      q2(D, Kp, n, m);
    }
    if (n > 3) {
      _Pragma("omp parallel if(n>4096)")
      {
        V c[9];
        R(k, 9) c[k] = ZV;
        _Pragma("omp for schedule(dynamic) nowait")
        for (long j = 0; j < n; j += st)
          for (long k = j; k < j + st; k += 4) {
            V a0 = VL(A + k), b0 = VL(B + k), o0 = VL(O + k), c0 = VL(C + k);
            if (!i && k + n >= n4) {
              V p2 = vm(a0, b0), y[3] = {ZV, ZV, ZV};
              MAC(y, o0, vx(p2, c0))
              MAC(c + 6, o0, p2)
              U for (int q = 0; q < 6; q++) c[q] = vx(c[q], y[q % 3]);
              continue;
            }
            V a1 = VL(A + k + n), b1 = VL(B + k + n), o1 = VL(O + k + n), c1 = VL(C + k + n);
            if (i) {
              VS(A + k, a0 = FD_(a0, LZ(A, k + 2 * n)));
              VS(A + k + n, a1 = FD_(a1, LZ(A, k + 3 * n)));
              VS(B + k, b0 = FD_(b0, LZ(B, k + 2 * n)));
              VS(B + k + n, b1 = FD_(b1, LZ(B, k + 3 * n)));
              VS(C + k, c0 = FD_(c0, LZ(C, k + 2 * n)));
              VS(C + k + n, c1 = FD_(c1, LZ(C, k + 3 * n)));
              VS(O + k, o0 = FD_(o0, LZ(O, k + 2 * n)));
              VS(O + k + n, o1 = FD_(o1, LZ(O, k + 3 * n)));
            }
            V p0 = vx(vm(a0, b0), c0), p1 = vx3(vm(a1, b1), c1, p0), p2 = vm(vx(a0, a1), vx(b0, b1)), od = vx(o0, o1);
            MAC(c, o0, p0)
            MAC(c + 6, od, p2)
            MAC(c + 3, o1, p2)
            MAC(c + 3, od, p1)
          }
        _Pragma("omp critical")
        R(k, 3) m[k] ^= vh(red3(c + 3 * k));
      }
    } else
      R(k, n) {
        F p0 = fm(A[k], B[k]) ^ C[k], p1 = fm(A[k + n], B[k + n]) ^ C[k + n] ^ p0,
          p2 = fm(A[k] ^ A[k + n], B[k] ^ B[k + n]), od = O[k] ^ O[k + n];
        m[0] ^= fm(O[k], p0);
        m[2] ^= fm(od, p2);
        m[1] ^= fm(O[k + n], p2) ^ fm(od, p1);
      }
    tr_send(t, m, 3);
    F r = rho[i] = tr_ch(t, 2);
    v = m[0] ^ fm(r, v ^ m[1] ^ m[2] ^ fm(r, m[1] ^ fm(r, m[2])));
    if (n >= nd)
      dk ^= fm(dk, r);
    else
      fold(D, n, r), fold(Kp, n, r);
    if (n < 5) fold(A, n, r), fold(B, n, r), fold(C, n, r), fold(O, n, r);
  }
  m[0] = *A;
  m[1] = *B;
  m[2] = *C;
  m[3] = *D;
  if (gk_ch > 0) m[2] ^= fm(finv(*O), v ^ fm(*O, m[2] ^ fm(m[0], m[1])) ^ fm(*Kp, *D));
  IF_BLOCK(void top_test(int, int); F at = F1; R(i, P->sp) at = fm(at, rho[i] ^ uf(~P->pad[3] >> P->sp - 1 - i & 1));
           top_test(1, !fz(at));)
  int pl = tr_pl;
  tr_pl = 0;
  tr_send(t, m, 2);
  tr_pl = pl;
  tr_send(t, m + 2, 2);
  tr_xof(t, 1, rc, 2);
  eqt(rc, 2, sg);
  v = fdot(sg, m, 4);
  TM(1)
  eqv(rho, P->sp, O);
  extern int pc_rk;
  NOT_BLOCK(pc_rk = Gmo && fz(O[P->pad[3]]);)
  _Pragma("omp parallel")
  {
    _Pragma("omp for schedule(dynamic,512)")
    for (long p = 0; p < n4; p += 4) {
      V y = VL(O + p);
      VS(A + p, vm(y, BF(sg[0])));
      VS(B + p, vm(y, BF(sg[1])));
      VS(C + p, vm(y, BF(sg[2])));
      if (p < nd) VS(D + p, vm(y, BF(sg[3])));
    }
    _Pragma("omp for schedule(dynamic,2048)")
    R(f, P->nform) {
      F a = F0;
      for (u32 k = FO_[f]; k < FO_[f + 1]; k++) _mm_prefetch((char *)(T6 + FS_[k + 24]), _MM_HINT_T0), a ^= T6[FS_[k]];
      WF_[f] = a;
    }
  }
  F g3[27] = {0};
  V e3[16];
  if (ib != 9) abort();
  _Pragma("omp parallel")
  {
    V c[81];
    memset(c, 0, sizeof c);
    _Pragma("omp for schedule(dynamic,16) nowait")
    R(k, x->ncol) {
      F *a = HC + (k << 9);
      for (u32 q = GM_[k]; q; q &= q - 1) {
        U for (int j = 0; j < 8;
               j++)((V *)a)[16 * j + __builtin_ctz(q)] = ZV,
                                     _mm_prefetch((char *)(SC + (k << 9) + 64 * j + 4 * __builtin_ctz(q)), _MM_HINT_T0);
      }
      for (const u32 *z = CE_ + 2 * CO_[k]; z < CE_ + 2 * CO_[k + 1]; z += 2)
        _mm_prefetch((char *)(WF_ + (z[32] >> 9)), _MM_HINT_T0),
            a[*z & 511] ^= z[1] ? fm(WF_[*z >> 9], P->coef[z[1]]) : WF_[*z >> 9];
      for (u32 q = GM_[k]; q; q &= q - 1) g27(c, (V *)a + __builtin_ctz(q), (V *)SC + 128 * k + __builtin_ctz(q));
    }
    _Pragma("omp critical")
    R(j, 27) g3[j] ^= vh(red3(c + 3 * j));
  }
  for (int i = 0, d = 9; i < 3; i++, d /= 3) {
    m[0] = m[1] = F0;
    R(j, 4 >> i) m[0] ^= g3[j / 2 * 3 + j % 2], m[1] ^= g3[2 * d + j / 2 * 3 + j % 2];
    tr_send(t, m, 2);
    v = qd(v, m, rc[i] = tr_ch(t, 1));
    R(j, d) g3[j] ^= fm(rc[i], g3[j] ^ g3[d + j] ^ g3[2 * d + j] ^ fm(rc[i], g3[2 * d + j]));
  }
  eqt(rc, 3, g3);
  R(j, 8) e3[j] = BF(g3[j]), e3[8 + j] = BF(fm(g3[j], _mm_set_epi64x(1, 0)));
  for (long i = 3; i < ib; i++) {
    long h = 1 << ib - 1 - i;
    m[0] = m[1] = F0;
    _Pragma("omp parallel if(h>15)")
    {
      F y[2] = {F0, F0};
      V c[6] = {ZV, ZV, ZV, ZV, ZV, ZV}, r0 = BF(i ? rc[i - 1] : F0),
        r1 = BF(fm(i ? rc[i - 1] : F0, _mm_set_epi64x(1, 0)));
      _Pragma("omp for schedule(dynamic,16) nowait")
      R(k, x->ncol) {
        F *a = HC + (k << ib), *b = SC + (k << ib);
        if (i == 3) fold3((V *)a, GM_[k], e3), fold3((V *)b, -1, e3);
        if (h < 4) {
          fold(a, 2 * h, rc[i - 1]), fold(b, 2 * h, rc[i - 1]);
          q2(a, b, h, y);
          continue;
        }
        for (long j = 0; j < h; j += 4) {
          V a0 = VL(a + j), a1 = VL(a + j + h), b0 = VL(b + j), b1 = VL(b + j + h);
          if (i > 3) {
            VS(a + j, a0 = FD_(a0, VL(a + j + 2 * h)));
            VS(a + j + h, a1 = FD_(a1, VL(a + j + 3 * h)));
            VS(b + j, b0 = FD_(b0, VL(b + j + 2 * h)));
            VS(b + j + h, b1 = FD_(b1, VL(b + j + 3 * h)));
          }
          MAC(c, a0, b0)
          MAC(c + 3, vx(a0, a1), vx(b0, b1))
        }
      }
      _Pragma("omp critical")
      m[0] ^= y[0] ^ vh(red3(c)), m[1] ^= y[1] ^ vh(red3(c + 3));
    }
    tr_send(t, m, 2);
    v = qd(v, m, rc[i] = tr_ch(t, 1));
  }
  TM(2)
  eqt(rc, ib, ei);
  F *UU = SU + (1 << 18);
  if (ub > 6) abort();
  memset(SU, 0, 65536 << ub);
  memset(UU, 0, 65536 << ub);
  _Pragma("omp parallel for")
  R(j, 64 * ng) {
    long h = j / ng, g = j % ng;
    F y[8];
    R(i, 8) y[i] = fm(e[g], ei[8 * h + i]);
    mk8(y, MX + 16 * j);
  }
#if FORM == 2
  if (Gmo) memset(s + 2048, 0, 32768);
  PF R(j, 8 * nb + 2 * Gmo) {
    int B = j >> 3;
    if (B == nb && j % 8 < 6) continue;
    static __thread V a[32][16];
    static __thread F o[2048];
    const V *p[1032];
    memset(a, 0, sizeof a);
    R(g, ng) p[g] = BLK(IN, bu(P, l, g >> Gg, B), g & (1 << Gg) - 1);
    for (int h = j % 8 * 8; h < j % 8 * 8 + 8; h++)
      for (long g = 0; g < ng; g += 32)
        R(L, 32) ac16(a[L], p + g, 32 * h + L, ng - g < 32 ? ng - g : 32, MX + 16 * (h * ng + g));
    R(L, 32) o16(a[L], o + 64 * L);
    _Pragma("omp critical")
    R(i, 2048) (B < nb ? SU + 2048 * B : s + 2048)[i] ^= o[i];
  }
#else
  int sp_ = ng < 8 ? 1 : 8;
  PF R(j, sp_ * nb) {
    int B = j / sp_;
    static __thread V a[32][16];
    static __thread F o[2048];
    const V *p[1032];
    memset(a, 0, sizeof a);
    R(g, ng) p[g] = BLK(IN, bu(P, l, g >> Gg, B), g & (1 << Gg) - 1);
    if (ng < 8)
      for (int h = 0; h < 64; h += 8) {
        const V *y[64];
        R(i, 8 * ng) y[i] = p[i % ng] + 32 * (h + i / ng);
        R(L, 32) ac16(a[L], y, L, 8 * ng, MX + 16 * h * ng);
      }
    else
      for (int h = j % 8 * 8; h < j % 8 * 8 + 8; h++)
        for (long g = 0; g < ng; g += 32)
          R(L, 32) ac16(a[L], p + g, 32 * h + L, ng - g < 32 ? ng - g : 32, MX + 16 * (h * ng + g));
    R(L, 32) o16(a[L], o + 64 * L);
    _Pragma("omp critical")
    R(i, 2048) SU[2048 * B + i] ^= o[i];
  }
#endif
#if FORM == 4
  { // the ring places of the last segment, which belongs to no client
    static V a[32][16];
    static u64 M[256];
    const V *y[16];
    memset(a, 0, sizeof a);
    R(h, 16) mk8(ei + 8 * (48 + h), M + 16 * h), y[h] = BLK(IN, GnU - 1 - Gmo, 0) + 32 * (48 + h);
    R(L, 32) ac16(a[L], y, L, 16, M), o16(a[L], s + 2048 + 64 * L);
  }
#endif
  PF R(u, P->nu) for (int c = x->co[u]; c < x->co[u + 1]; c++) {
    const u32 *f = P->phi + 2 * x->cp[c];
    F *y = HC + ((long)c << ib), z = y[0] ^ fm(rc[ib - 1], y[0] ^ y[1]);
    if (*f >= 52)
      UU[4096 * u + *f - 52] = z;
    else
      R(i, 128)
        if (x->vw[f[1]].mk >> i / 4 & 1) UU[4096 * u + ppos(*f, i)] ^= fm(z, P->view[128 * f[1] + i]);
  }
  R(i, P->npub) SU[4096 * (P->nu - 1) + i] = fm(ei[0], pb[i]);
  R(i, ub + 1) {
    long h = 2048 << ub - i;
    m[0] = m[1] = F0;
    q2(UU, SU, h, m);
    tr_send(t, m, 2);
    v = qd(v, m, rc[ib + i] = tr_ch(t, 1));
    fold(UU, h, rc[ib + i]);
    fold(SU, h, rc[ib + i]);
  }
  F eu[128], q[9];
  eqt(rc + ib, ub + 1, eu);
  memset(eb_p[l], 0, 32768);
  R(i, P->npub) SU[i] ^= eb_p[l][i] = fm(fm(ei[0], eu[2 * P->nu - 2]), pb[i]);
  memcpy(s, SU, 32768);
  memcpy(eb_u[l], UU, 32768);
  eb_v[l] = v;
  memcpy(q, rc, 16 * ib);
  eqt(q, 9, w->in);
  memcpy(w->rl, rp + ln - Gg, 16 * Gg);
  eqt(rp, ln - Gg, e);
  memset(w->top, 0, 16 * GnU);
  R(a, Ga[l])
    R(b, nb) w->top[bu(P, l, a, b)] = fm(e[a], eu[b]);
  if (Gmo)
    memcpy(w[1].in, w->in, 8192), memset(w[1].in, 0, 6144), memset(w[1].top, 0, 16 * GnU),
        w[1].top[GnU - 1 - Gmo] = F1, memset(eb_u[1], 0, 32768);
  TM(3)
}
// node-layer lane
static F *OPV, *XS
, *ER;
static long NE_[1024];
#include "writers.h"
// st: statement out. returns the number of refused clients
int gk_wit(const Pg *P, V *IN, const u8 *const *in, F *st, u8 *ok) {
  Px *x = gk_px(P);
  long K = 1 << Gg, nm = P->pad[0], np = P->npub - 1 - nm;
  int bad = 0;
  gw_init(P);
  if (!OPV) OPV = big(16L * x->nop * K), XS
  = big(16L * P->nx * K + 64), ER = big(2048 * K);
#if FORM == 2
  PF R(k, K) {
    static __thread F *w;
    if (!w) w = aligned_alloc(64, 16L * (P->nword + P->nform + 3 & -4));
    F *fv = w + P->nword;
    ok[k] = !(NE_[k] = gk_run(P, in[k], w, fv, -1, ER + 128 * k, -1));
    gw_put(P, IN, k, w, (V *)(OPV + k * x->nop), x->of, x->nop);
    R(i, P->nx) XS
    [k * P->nx + i] = fv[P->S[3][i]];
    R(j, GW_.np) {
      u32 i = GW_.pw[j], p = P->loc[i] & 4095;
      {
        if (p - 53 >= nm)
          st[p - 53 + k * np] = w[i];
        else if (!k)
          st[p - 53] = w[i];
      }
    }
  }
  R(k, K) bad += !ok[k];
  return bad;
}
#else
  extern int Gdup;
  static long id, rp[1024];
  // With Gdup, each thread runs equal neighboring inputs only once, so a batch of copies is proved faster.
  // The inner top and the block proof, which run this code, turn this off by setting Gdup = 0.
  R(k, K) rp[k] = Gdup && k && !memcmp(in[k], in[k - 1], P->nin) ? rp[k - 1] : ++id;
  PF R(k, K) {
    static __thread F *w;
    static __thread long la, lk;
    if (!w) w = aligned_alloc(64, 16L * (P->nword + P->nform + 3 & -4));
    F *fv = w + P->nword;
    if (la == rp[k])
      NE_[k] = NE_[lk], memcpy(ER + 128 * k, ER + 128 * lk, 2048);
    else
      NE_[k] = gk_run(P, in[k], w, fv, -1, ER + 128 * k, -1);
    ok[lk = k] = !NE_[k];
    la = rp[k];
    gw_put(P, IN, k, w, (V *)(OPV + k * x->nop), x->of, x->nop);
    R(i, P->nx) XS
    [k * P->nx + i] = fv[P->S[3][i]];
    R(j, GW_.np) {
      u32 i = GW_.pw[j];
      st[(P->loc[i] & 4095) - 53 + np * k] = w[i];
    }
  }
  R(k, K) bad += !ok[k];
  return bad;
}
#endif
#if FORM == 2
extern int Gpl;
u32 *gk_dg;
void (*gk_k1)(F *);
// the lane with claims
void gk_prove(Tr *t, const Pg *P, const V *IN, const F *st, Wt *w, F *s) {
  double t0 = now();
  Px *x = gk_px(P);
  int g = Gg, nc = P->nclm, nf = P->nfac, kv = lg(nc), dg = nc ? 8 : 2, n = P->sp, NF = nf + 2, ng = 0;
  long K = 1 << g;
  F r0[32], c[48], pt[8][9], T[TMAX], wc[64], v = F0, kp = F1, rp[16], q[9], cf[64], *f = malloc(16 * NF * K);
  static F e[1024], ep[8][512], kap[1 << 14];
  const u32 *gf[64];
  if (nc) {
    tr_xof(t, 4, r0, g + kv);
    eqt(r0, g, e);
    eqt(r0 + g, kv, wc);
    R(k, K) {
      F y = F0;
      R(i, nc) y ^= fm(wc[i], XS[k * P->nx + P->voff + i]);
      v ^= fm(e[k], f[k * NF + nf] = y);
    }
    tr_send(t, &v, 1);
    {
      int z = K == 1 && nc == 1 << kv && P->ty->k == 77 ? lg(P->ty->par / P->ty->c->par) : 0, m = nc >> z, q = nf >> z;
      R(i, nc - m) {
        Clm *a = P->clm + i, *b = a + m;
        if (a->tab != b->tab) z = 0;
        R(j, 8)
          if (b->fac[j] != a->fac[j] + (~a->fac[j] ? q : 0)) z = 0;
      }
      if (z) {
        static F *X2;
        if (!X2) X2 = big(64L * P->nx + 64);
        Pg Q = *P;
        Q.nclm = m;
        R(i, nf) memcpy(X2 + i / q * P->nx + P->fac[i % q].off, XS + P->fac[i].off, 16 * P->fac[i].len);
        F w2[4], w3[64];
        eqt(r0, z, w2);
        eqt(r0 + z, kv - z, w3);
        ac_rounds(t, &Q, 1 << z, X2, w2, w3, pt, T);
      } else
        ac_rounds(t, P, K, XS, e, wc, pt, T);
    }
    tr_xof(t, 5, c, n + 1);
    kp = c[n];
    R(i, 8) eqt(pt[i], P->gb[i], ep[i]);
    R(i, nc) {
      const u32 *a = P->clm[i].fac;
      int j = 0;
      while (j < ng && memcmp(gf[j], a, 32)) j++;
      if (j == ng) gf[ng] = a, cf[ng++] = F0;
      F y = fm(wc[i], T[P->clm[i].tab]);
      R(k, 8)
        if (!~a[k]) y = fm(y, *ep[k]);
      cf[j] ^= y;
    }
    PF R(k, K) R(m, nf) {
      Fac *a = P->fac + m;
      W3
      y = {F0, F0, F0};
      R(i, a->len) mc(&y, XS[k * P->nx + a->off + i], ep[a->grp][i]);
      f[k * NF + m] = rd(y);
    }
    v = fm(v, kp);
    R(k, K)
      R(j, ng) {
        F y = fm(e[k], cf[j]);
        R(i, 8)
          if (~gf[j][i]) y = fm(y, f[k * NF + gf[j][i]]);
        v ^= y;
      }
  } else
    tr_xof(t, 5, c, n + g), memcpy(r0, c + n, 16 * g);
  TM(4)
  F *om = gk_om(P, c), k2 = fs(kp);
  R(k, K) {
    F y = F0;
    R(i, NE_[k] < 64 ? NE_[k] : 64) y ^= fm(om[ER[128 * k + 2 * i][0]], ER[128 * k + 2 * i + 1]);
    f[k * NF + nf + 1] = y;
  }
  R(i, g) {
    long h = K >> i + 1;
    eqt(r0 + i + 1, g - 1 - i, e);
    memset(q, 0, sizeof q);
    static F tq[512];
    int cs = h < 16 ? 16 : 1;
    memset(tq, 0, 16 * h);
    PF R(j, h * cs) {
      long k = j / cs;
      const F *a = OPV + k * x->nop, *b = a + h * x->nop;
      W3
      y = {F0, F0, F0};
      R(z, 13) {
        long p0 = P->cls[z], nr = (z ? P->cls[z - 1] : P->ns) - p0 >> z;
        for (long p = p0 + (nr * (j % cs) / cs << z), pe = p0 + (nr * (j % cs + 1) / cs << z); p < pe; p += 1 << z)
          if (x->oa[p]) {
            W3
            u = {F0, F0, F0};
            for (long o = p; o < p + (1 << z); o++) mc(&u, a[x->oa[o]] ^ b[x->oa[o]], a[x->ob[o]] ^ b[x->ob[o]]);
            mc(&y, rd(u), om[p]);
          }
      }
      F u = rd(y);
      _Pragma("omp critical")
      tq[k] ^= u;
    }
    R(k, h) {
      F *a = f + k * NF, *b = a + h * NF, y[10], z[9];
      R(m, NF) b[m] ^= a[m];
      memset(z, 0, sizeof z);
      R(j, ng) {
        int d = 0;
        *y = cf[j];
        R(u, 8)
          if (~gf[j][u]) {
            y[++d] = F0;
            for (int o = d; o >= 0; o--) y[o] = fm(y[o], a[gf[j][u]]) ^ (o ? fm(y[o - 1], b[gf[j][u]]) : F0);
          }
        R(o, d) z[o + 1] ^= y[o + 1];
      }
      z[2] ^= fm(k2, tq[k]);
      z[1] ^= fm(k2, tq[k] ^ b[nf + 1]);
      if (nc) z[1] ^= fm(kp, b[nf]);
      R(o, dg) q[o + 1] ^= fm(e[k], z[o + 1]);
    }
    tr_send(t, q + 1, dg);
    F r = rp[i] = tr_ch(t, nc ? 3 : 1), y = F0, u = F0;
    for (int o = dg; o; o--) y ^= q[o], u = fm(r, u ^ q[o]);
    v ^= u ^ fm(y, r0[i]);
    R(k, h) {
      R(m, NF) f[k * NF + m] ^= fm(r, f[(k + h) * NF + m]);
      f[k * NF + nf + 1] ^= fm(r ^ fs(r), tq[k]);
    }
    if (h > 1) {
      long z = h * x->nop;
      V r0_ = BF(r);
      _Pragma("omp parallel for")
      for (long o = 0; o < z; o += 4) VS(OPV + o, vx(VL(OPV + o), vm(r0_, vx(VL(OPV + o), VL(OPV + o + z)))));
    }
  }
  if (nc) {
    F y = v ^ fm(kp, f[nf]) ^ fm(k2, f[nf + 1]);
    R(j, ng) {
      F u = cf[j];
      R(i, 8)
        if (~gf[j][i]) u = fm(u, f[gf[j][i]]);
      y ^= u;
    }
    if (getenv("DBG")) printf("acc ok %d\n", fz(y));
    if (gk_ch) f[nf + 1] ^= fm(y, finv(k2));
    tr_send(t, f, NF);
    if (Gmo)
      R(i, gk_dg[3]) y = fm(tr_true[gk_dg[5 + 2 * i]], tr_true[gk_dg[6 + 2 * i]]), tr_send(t, &y, 1);
    F be = tr_ch(t, lg(nf + 1));
    y = F1;
    v = f[nf + 1];
    memset(kap, 0, sizeof kap);
    if (P->nx > 16384) abort();
    R(m, nf + 1) {
      y = fm(y, be);
      v ^= fm(y, f[m]);
      if (m < nf)
        R(i, 1 << lg(P->fac[m].len)) kap[P->fac[m].off + i] = fm(y, ep[P->fac[m].grp][i]);
      else
        R(i, 1 << kv) kap[P->voff + i] = fm(y, wc[i]);
    }
  }
  if (Gmo) {
    tr_pl = 2;
    tr_send(t, eb_v + 2, 4);
    tr_ch(t, lg(15 - 3 * Gpl + gk_dg[3]));
    gk_k1(kap + P->pad[1]);
    R(i, P->pad[2]) v ^= fm(kap[P->pad[1] + i], XS[P->pad[1] + i]);
  }
  long nm = P->pad[0], np = P->npub - 1 - nm;
  F pb[2048] = {F1};
  eqt(rp, g, e);
  memcpy(pb + 1, st, 16 * nm);
  R(k, K)
    R(i, np) pb[1 + nm + i] ^= fm(e[k], st[nm + k * np + i]);
  free(f);
  TM(5)
  gk_tail(t, P, 0, IN, v, rp, g, om, kap, pb, w, s);
}
#endif
#endif
#if FORM >= 3
#include "top_rounds.h"
#endif
