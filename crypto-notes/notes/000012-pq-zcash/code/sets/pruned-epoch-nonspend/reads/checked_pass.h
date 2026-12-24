// checked one-server pass: exact gadgets, unrounded mask; arithmetic and scan kernels of shared/private-read
#include "../../../shared/private-read/arith.h"
#include "../../../shared/private-read/kernels.h"
#define ZB 4 // bits of a gadget digit
#define TD 8 // digits
#define C1 0x88888888LL
#define C2 0x80808080LL
#define TK (TD + 4)
static void *alz(size_t n) {
  void *p = al(n);
  memset(p, 0, n);
  return p;
}
typedef u32 vu __attribute__((vector_size(4 * VL)));
typedef struct {
  u32 seed[8];
  size_t rows;
  double (*A)[2];
  double k1[TK][N][2];
  i32 *a;
} Pub;
typedef struct {
  u8 *D;
  u32 *U;
  i32 d2[4][N];
  i32 a[N];
} Blk; // a: mask, NTT form, canonical
static double T_h, T_c, T_u;
static int BB = 12;
#define DEL ((double)(Q / 256))
static Pub *pub(const u32 *seed, size_t rows) {
  Pub *p = al(sizeof(Pub));
  memcpy(p->seed, seed, 32);
  p->rows = rows;
  p->a = al(4 * rows + 4 * N * VL);
  memset(p->a + rows, 0, 4 * N * VL);
  i32 t[N];
  for (size_t j = 0; j < rows / N; j++) uni(p->a + j * N, seed, 1, j);
  for (int k = 0; k < TK; k++) {
    uni(t, seed, 2, k);
    for (int i = 0; i < N; i++) p->k1[k][i][0] = t[i], p->k1[k][i][1] = t[i] / (double)Q;
  }
  p->A = al(16 * rows);
  for (size_t j = 0; j < rows / N; j++)
    for (int v = 0; v < N; v++) {
      double x = p->a[j * N + PS[2 * N - EX[v]]];
      p->A[j * N + v][0] = x;
      p->A[j * N + v][1] = x / Q;
    }
  return p;
}
#define HS (N + 16)
static void hint(const Pub *p, const u8 *D, i32 *H) {
  static __thread vd *a, *s;
  if (!a) a = al(N * sizeof(vd)), s = al(N * sizeof(vd));
  for (int c = 0; c < N; c += VL) {
    memset(s, 0, N * sizeof(vd));
    for (size_t j = 0; j < p->rows / N; j++) {
      for (int i = 0; i < N / 4; i++) {
        vi w = *(const vi *)(D + dof(j * N + 4 * i, c)) ^ (i32)0x80808080;
        a[4 * i] = I2D(w << 24 >> 24);
        a[4 * i + 1] = I2D(w << 16 >> 24);
        a[4 * i + 2] = I2D(w << 8 >> 24);
        a[4 * i + 3] = I2D(w >> 24);
      }
      ntt(a);
      double(*A)[2] = p->A + j * N;
      for (int v = 0; v < N; v++) s[v] += mw(a[v], A[v][0], A[v][1]);
    }
    for (int v = 0; v < N; v++) *(viu *)(H + (size_t)v * HS + c) = D2I(mw(s[v], NI[0], NI[1]));
  }
}
IL vu can(vi h, i64 C) {
  vi m = h >= (i32)(Q - C);
  return (vu)h + (u32)C - ((vu)m & (u32)Q);
} // (h + C) mod q in [0,q)
#define HF (1 << (ZB - 1))
#define XS (N + 32)
IL void rot(i16 *restrict o, const i16 *restrict t, int r) {
  int s = r >> 11 & 1;
  r &= N - 1;
  if (s) {
    for (int i = 0; i < N - r; i++) o[r + i] = -t[i];
    memcpy(o, t + N - r, 2 * r);
  } else {
    memcpy(o + r, t, 2 * (N - r));
    for (int i = 0; i < r; i++) o[i] = -t[N - r + i];
  }
}
static void dif(i16 *P, int n, i16 *restrict t) {
  if (n < 2) return;
  int h = n / 2, st = 2 * N / n;
  for (int j = 0; j < h; j++) {
    i16 *restrict a = P + (size_t)j * XS, *restrict b = a + (size_t)h * XS;
    for (int i = 0; i < N; i++) {
      i16 x = a[i], y = b[i];
      t[i] = x - y;
      a[i] = x + y;
    }
    rot(b, t, st * j);
  }
  dif(P, h, t);
  dif(P + (size_t)h * XS, h, t);
}
static void compile(const u32 *X, u32 *U) {
  static __thread i16 *P;
  if (!P) P = alz(2 * N * XS);
  i16 t[3][N] __attribute__((aligned(64)));
  for (int k = 0; k < TD; k++) {
    for (int j = 0; j < N; j++)
      for (int i = 0; i < N; i++) P[(size_t)j * XS + i] = (i32)(X[(size_t)j * XS + i] >> (ZB * k) & ((1 << ZB) - 1)) - HF;
    dif(P, N, t[2]);
    for (int i = 0; i < N; i += 2) {
      for (int e = 0; e < 2; e++) rot(t[e], P + (size_t)PS[2 * (i + e) + 1] * XS, i + e);
      for (int b = 0; b < 32; b++) {
        u32 *o = U + uof(k * N + i, 64 * b);
        for (int c = 0; c < 64; c++) {
          i16 x = t[0][64 * b + c], y = t[1][64 * b + c];
          o[c] = (u16)x | (u32)(u16)y << 16;
        }
      }
    }
  }
}
#define GS (N + 2)
static vi *AG, *bf;
static vd *ca, *cd, *ca0;
static u32 *CX[VL];
static i32 *CH[VL];
static void wsfree() {
  free(AG);
  free(bf);
  AG = 0;
  for (int l = 0; l < VL; l++) free(CX[l]), free(CH[l]), CX[l] = 0, CH[l] = 0;
}
static void chain(const Pub *p, i32 **H, Blk **B, int nb) {
  if (!AG) AG = alz(sizeof(vi) * N * GS), bf = alz(sizeof(vi) * 8 * N);
  if (!ca) ca = al(N * sizeof(vd)), ca0 = al(N * sizeof(vd)), cd = al(TD * N * sizeof(vd));
  vd *a = ca, *d = cd, *a0 = ca0;
  for (int l = 0; l < nb; l++)
    if (!CX[l]) {
      CX[l] = al(4 * N * XS);
      for (size_t i = 0; i < (size_t)N * XS; i++) CX[l][i] = C1;
    }
  double t0 = now();
  for (int u = 0; u < N; u += 8) {
    for (int t = 0; t < 8; t++) {
      int e = P5[u + t & 1023], v = PS[u & 1024 ? e : 2 * N - e];
      for (int c = 0; c < N; c++) {
        vi x = {0};
        for (int l = 0; l < nb; l++) x[l] = H[l][(size_t)v * HS + c];
        a[c] = I2D(x);
      }
      ntt(a);
      for (int w = 0; w < N; w++) bf[w * 8 + t] = D2I(rd(a[w]));
    }
    for (int w = 0; w < N; w++) memcpy(AG + (size_t)w * GS + u, bf + w * 8, 8 * sizeof(vi));
  }
  for (int s = 0; s < 2; s++) {
    for (int l = 1023; l >= 0; l--) {
      if ((l & 7) == 7)
        for (int w = 0; w < N; w++) {
          int g = LG[w];
          const vi *r = AG + (size_t)w * GS + ((g ^ s << 10) & 1024);
          for (int t = 0; t < 8; t++) bf[t * N + w] = r[g + l - 7 + t & 1023];
        }
      const vi *ag = bf + (l & 7) * N;
      if (l == 1023) {
        for (int w = 0; w < N; w++) a[w] = I2D(ag[w]);
        continue;
      }
      intt(a);
      int g = s ? 2 * N - P5[l] : P5[l];
      for (int i = 0; i < N; i++) {
        vu h = can(D2I(a[i]), C1);
        for (int z = 0; z < nb; z++) CX[z][(size_t)(g / 2) * XS + i] = h[z];
        for (int k = 0; k < TD; k++) d[k * N + i] = I2D((vi)(h >> (ZB * k) & ((1 << ZB) - 1)) - HF);
      }
      for (int k = 0; k < TD; k++) ntt(d + k * N);
      for (int w = 0; w < N; w++) {
        int z = PS[EX[w] * g & 2 * N - 1];
        vd x = I2D(ag[w]);
        for (int k = 0; k < TD; k++) x += mw(d[k * N + w], p->k1[k][z][0], p->k1[k][z][1]);
        a[w] = x;
      }
    }
    if (!s) memcpy(a0, a, N * sizeof(vd));
  }
  intt(a);
  for (int i = 0; i < N; i++) {
    vu h = can(D2I(a[i]), C2);
    for (int k = 0; k < 4; k++) {
      vi y = (vi)(h >> (8 * k) & 255) - 128;
      d[k * N + i] = I2D(y);
    }
  }
  for (int k = 0; k < 4; k++) ntt(d + k * N);
  for (int w = 0; w < N; w++) {
    for (int k = 0; k < 4; k++) {
      vd x = rd(d[k * N + w]);
      vi y = D2I(x);
      for (int l = 0; l < nb; l++) B[l]->d2[k][w] = y[l];
      a0[w] += mw(x, p->k1[TD + k][w][0], p->k1[TD + k][w][1]);
    }
    vi y = D2I(rd(a0[w]));
    for (int l = 0; l < nb; l++) B[l]->a[w] = ce(y[l]);
  }
  double t1 = now();
  T_c += t1 - t0;
  for (int l = 0; l < nb; l++) compile(CX[l], B[l]->U);
  T_u += now() - t1;
}
static void prep(const Pub *p, Blk *B, int nb) {
  for (int b = 0; b < nb; b += VL) {
    int m = nb - b < VL ? nb - b : VL;
    Blk *q[VL];
    for (int l = 0; l < m; l++) {
      if (!CH[l]) CH[l] = alz(4 * N * HS);
      q[l] = B + b + l;
      if (!q[l]->U) q[l]->U = alz(2 * TD * N * N);
    }
    double t0 = now();
    for (int l = 0; l < m; l++) hint(p, q[l]->D, CH[l]);
    T_h += now() - t0;
    chain(p, CH, q, m);
  }
}
typedef struct {
  u64 c[200];
  int n;
} Cdt;
static Cdt GS_, GE_; // exact 63-bit table, full scan
static void cdt(Cdt *t, double sd) {
  long double z = 1, c = 0;
  for (int i = 1; i < 400; i++) z += 2 * expl(-i * (long double)i / (2 * sd * sd));
  t->n = 0;
  for (int i = 0; i < 200; i++) {
    c += (i ? 2 : 1) * expl(-i * (long double)i / (2 * sd * sd)) / z;
    if (1 - c < 0x1p-62L) break;
    t->c[t->n++] = (u64)(c * 0x1p63L);
  }
}
static void gs(i16 *o, const Cdt *t, const u32 *k, u32 t0, u32 t1) {
  i64 b[N], m[N];
  xof(b, sizeof b, k, t0, t1, 1);
  for (int h = 0; h < N; h += 256) {
    i64 *x = b + h, *y = m + h, w[256];
    for (int i = 0; i < 256; i++) w[i] = (u64)x[i] >> 1, y[i] = 0;
    for (int j = 0; j < t->n; j++) {
      i64 c = t->c[j];
      for (int i = 0; i < 256; i++) y[i] += w[i] >= c;
    }
  }
  for (int i = 0; i < N; i++) {
    int s = -(int)(b[i] & 1);
    o[i] = ((int)m[i] ^ s) - s;
  }
}
typedef struct {
  double S[N][2], corr[N], cs;
  u32 *q, y1[TD * N];
  i32 y2[4][N];
} Qry; // sent: q (top bits), y1, y2
IL u32 sw(double x, int bits) { return (u32)llrint(x * ((double)(1LL << bits) / Q)) << (32 - bits); }
static void tau(double *o, const double *x, int g, double f) {
  for (int i = 0; i < N; i++) {
    int e = i * g & (2 * N - 1);
    if (e < N) o[e] += f * x[i];
    else o[e - N] -= f * x[i];
  }
}
static void jmul(double *o, const double *w) {
  double t = 0, p = 0;
  for (int i = 0; i < N; i++) t += w[i];
  for (int i = 0; i < N; i++) {
    p += w[i];
    o[i] = p - .5 * t;
  }
} // (1+x+..+x^(n-1)) w / 2
static void enc(const Pub *p, Qry *o, const u32 *sd, u32 tag, const u32 *sel, int ns, int bits) {
  static __thread vd *a;
  static __thread u8 *u;
  static __thread size_t un;
  if (!a) a = al(N * sizeof(vd));
  if (un < p->rows) free(u), u = al(un = p->rows);
  memset(u, 0, p->rows);
  for (int i = 0; i < ns; i++) u[sel[i]] = 1;
  i16 e[N];
  double cs = 0, sc = (double)(1LL << bits) / Q;
  for (size_t j = 0; j < p->rows / N; j += VL) {
    for (int i = 0; i < N; i++) {
      vi x;
      for (int l = 0; l < VL; l++) x[l] = p->a[(j + l) * N + i];
      a[i] = mw(I2D(x), o->S[i][0], o->S[i][1]);
    }
    intt(a);
    for (int l = 0; l < VL && j + l < p->rows / N; l++) {
      gs(e, &GE_, sd, tag, j + l);
      for (int i = 0; i < N; i++) {
        double x = e[i] - a[i][l] + DEL * u[(j + l) * N + i];
        i64 r = llrint(x * sc);
        o->q[(j + l) * N + i] = (u32)r << (32 - bits);
        cs += e[i];
      }
    }
  }
  o->cs = cs / 2;
}
static void keys(const Pub *p, Qry *o, const u32 *sd, u32 tag) {
  static __thread vd *a;
  if (!a) a = al(N * sizeof(vd));
  i16 e[VL][N];
  double E[N] = {0}, w[N] = {0};
  gs(e[0], &GS_, sd, 0, 0);
  for (int i = 0; i < N; i++) a[i] = S1(e[0][i]);
  ntt(a);
  for (int i = 0; i < N; i++) {
    double x = rd(a[i])[0];
    o->S[i][0] = x;
    o->S[i][1] = x / Q;
  }
  for (int k0 = 0; k0 < TK; k0 += VL) {
    for (int l = 0; l < VL; l++)
      if (k0 + l < TK) {
        gs(e[l], &GE_, sd, tag, k0 + l);
        double *z = k0 + l < TD ? E : w;
        for (int i = 0; i < N; i++) z[i] += e[l][i];
      } else memset(e[l], 0, 2 * N);
    for (int i = 0; i < N; i++) {
      vd x;
      for (int l = 0; l < VL; l++) x[l] = e[l][i];
      a[i] = x;
    }
    ntt(a);
    vd z = {0};
    for (int l = 0; l < VL; l++) {
      int k = k0 + l;
      z[l] = k < TD ? 1LL << (ZB * k) : k < TK ? 1 << (8 * (k - TD)) : 0;
    }
    for (int i = 0; i < N; i++) {
      vd x = {0}, y = {0};
      for (int l = 0; l < VL && k0 + l < TK; l++) {
        int k = k0 + l;
        x[l] = p->k1[k][i][0];
        y[l] = o->S[PS[k < TD ? EX[i] * 5 & 2 * N - 1 : 2 * N - EX[i]]][0];
      }
      a[i] = rd(a[i] - mw(x, o->S[i][0], o->S[i][1]) + mv(y, z));
      for (int l = 0; l < VL && k0 + l < TK; l++)
        if (k0 + l >= TD) o->y2[k0 + l - TD][i] = a[i][l];
    }
    if (k0 < TD) {
      intt(a);
      for (int l = 0; l < VL && k0 + l < TD; l++)
        for (int i = 0; i < N; i++) {
          double x = a[i][l];
          i64 r = llrint(x * (0x1p32 / Q));
          o->y1[(k0 + l) * N + i] = r;
        }
    }
  }
  w[0] += N * E[0];
  tau(w, E, P5[1023], -1);
  tau(w, E, 2 * N - P5[1023], -1);
  jmul(o->corr, w);
}
static void answer(const Pub *p, const Blk *B, int nb, Qry **R, int C, int bits, u32 *raw, int K) {
  const u32 **v = malloc(8 * C), **qv = malloc(8 * C);
  u32 *sm = calloc(C, 4), *Y = al(4 * (size_t)N * (C + VL));
  int G = (C + VL - 1) / VL;
  vd *y = al(4 * G * N * sizeof(vd)), *a = al(N * sizeof(vd));
  for (int c = 0; c < C; c++) {
    u32 s = 0;
    qv[c] = R[c]->q;
    for (size_t i = 0; i < p->rows; i++) s += qv[c][i];
    sm[c] = s * 128;
    v[c] = R[c]->y1;
  }
  Co cq = cohort(qv, C, p->rows, 0, bits), ck = cohort(v, C, TD * N, 1, 32);
  for (int g = 0; g < G; g++)
    for (int k = 0; k < 4; k++)
      for (int i = 0; i < N; i++) {
        vd x = {0};
        for (int l = 0; l < VL && g * VL + l < C; l++) x[l] = R[g * VL + l]->y2[k][i];
        y[(g * 4 + k) * N + i] = x;
      }
  for (int b = 0; b < nb; b++) {
    memset(Y, 0, 4 * (size_t)N * C);
    scan(B[b].D, &cq, Y);
    packk((u8 *)B[b].U, &ck, Y);
    for (int g = 0; g < G; g++) {
      for (int i = 0; i < N; i++) {
        vd x = {0};
        for (int k = 0; k < 4; k++) x += mv(y[(g * 4 + k) * N + i], S1(B[b].d2[k][i]));
        a[i] = x;
      }
      intt(a);
      for (int l = 0; l < VL && g * VL + l < C; l++) {
        int c = g * VL + l;
        u32 *o = raw + ((size_t)c * K + b) * N;
        for (int i = 0; i < N; i++) o[i] = Y[(size_t)c * N + i] - sm[c] + sw(a[i][l], 32);
      }
    }
  }
  cofree(&cq);
  cofree(&ck);
  free(v);
  free(qv);
  free(sm);
  free(Y);
  free(y);
  free(a);
}
static void phase(const Qry *o, const Blk *B, int nb, double *as) {
  static __thread vd *a;
  if (!a) a = al(N * sizeof(vd));
  for (int b = 0; b < nb; b += VL) {
    for (int i = 0; i < N; i++) {
      vi x = {0};
      for (int l = 0; l < VL && b + l < nb; l++) x[l] = B[b + l].a[i];
      a[i] = mw(I2D(x), o->S[i][0], o->S[i][1]);
    }
    intt(a);
    for (int l = 0; l < VL && b + l < nb; l++)
      for (int i = 0; i < N; i++) as[(size_t)(b + l) * N + i] = a[i][l];
  }
}
static void smudge(double *f, int n, double sd, const u32 *k, u32 tag) {
  u64 b[N];
  for (int h = 0; h < n; h += N) {
    xof(b, sizeof b, k, tag, h, 2);
    for (int i = 0; i < N; i += 2) {
      double r = 2 * sd * sqrt(-2 * log(((b[i] >> 11) + 1) * 0x1p-53)), s, c;
      sincos((b[i + 1] >> 11) * (0x1p-53 * 2 * M_PI), &s, &c);
      f[h + i] = rint(r * s) / 2;
      f[h + i + 1] = rint(r * c) / 2;
    }
  }
} // rounded Box-Muller (not an exact discrete Gaussian)
