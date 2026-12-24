// coding and client of the pass; records and their test come from server.cpp
#include "checked_pass.h"
typedef struct {
  size_t R;
  int m, L;
  u32 salt[8];
  u8 *X;
} Tab;
static void gmul(u8 *o, const u8 *x, const u8 *c, int L) {
  u8 b[63 * 800] __attribute__((aligned(64)));
  int m = 32 * L, d = 31;
  while (d && !c[d]) d--;
  memset(b, 0, m + d * L);
  for (int k = 0; k <= d; k++) {
    u8 *restrict z = b + k * L, y = c[k];
    if (y == 1)
      for (int j = 0; j < m; j++) z[j] += x[j];
    else if (y)
      for (int j = 0; j < m; j++) z[j] += y * x[j];
  }
  for (int k = 31 + d; k >= 32; k--) {
    const u8 *s = b + k * L;
    static const int of[4] = {32, 30, 29, 25};
    for (int r = 0; r < 4; r++) {
      u8 *restrict z = b + (k - of[r]) * L;
      for (int j = 0; j < L; j++) z[j] -= s[j];
    }
  }
  memcpy(o, b, m);
}
IL void xi(u8 *c, u32 i) {
  for (int b = 0; b < 32; b++) c[b] = i >> b & 1;
}
IL u32 f2m(u32 a, u32 b) {
  u64 x = _mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0));
  for (int r = 0; r < 2; r++) {
    u64 h = x >> 32;
    x = (u32)x ^ h ^ h << 2 ^ h << 3 ^ h << 7;
  }
  return x;
}
static void ginv(u8 *w, u32 i, u32 j) {
  u8 d[32], t[32];
  for (int b = 0; b < 32; b++) d[b] = (i >> b & 1) - (j >> b & 1);
  u32 a = i ^ j, r = 1;
  for (int k = 1; k < 32; k++) {
    a = f2m(a, a);
    r = f2m(r, a);
  }
  xi(w, r);
  for (int k = 0; k < 3; k++) {
    gmul(t, d, w, 1);
    for (int b = 0; b < 32; b++) t[b] = -t[b];
    t[0] += 2;
    gmul(w, w, t, 1);
  }
} // 1/(xi_i - xi_j)
static void encrow(const Tab *t, u32 i, const u8 *x, u8 *o, int c0, int c1) {
  int m = t->m;
  u8 cur[m], w[m], c[32];
  memcpy(cur, x, m);
  xi(c, i);
  for (int k = 0; k * m < c1; k++) {
    if (k) gmul(cur, cur, c, t->L);
    if ((k + 1) * m <= c0) continue;
    int a = c0 > k * m ? c0 - k * m : 0, b = c1 < (k + 1) * m ? c1 - k * m : m;
    xof(w, m, t->salt, k, i, 3);
    u8 *z = o + k * m - c0;
    for (int j = a; j < b; j++) z[j] = cur[j] + w[j];
  }
}
static double T_code;
static void fill(const Tab *t, Blk *B, int b0, int nb) {
  u8 *r = al(4 * nb * N);
  for (int b = 0; b < nb; b++)
    if (!B[b].D) B[b].D = al(t->R * N), memset(B[b].D, 0, t->R * N);
  double t0 = now();
  size_t n = nb * N;
  for (size_t i = 0; i < t->R; i += 4) {
    for (int l = 0; l < 4; l++) seg_rec(i + l, t->X), encrow(t, i + l, t->X, r + l * n, b0 * N, (b0 + nb) * N);
    for (int b = 0; b < nb; b++)
      for (int g = 0; g < 32; g++) {
        u32 *o = (u32 *)(B[b].D + dof(i, 64 * g));
        const u8 *s = r + b * N + 64 * g;
        for (int c = 0; c < 64; c++) o[c] = (s[c] | s[n + c] << 8 | s[2 * n + c] << 16 | (u32)s[3 * n + c] << 24) ^ 0x80808080u;
      }
  }
  T_code += now() - t0;
  free(r);
}
static double TH; // threshold. All terms of the residual are multiples of 1/2 below 2^35: exact in doubles
static int finish(const Tab *t, const Qry *o, const u32 *sel, int u, int K, const double *as, const u16 *bp, const double *f, u8 *Xo) {
  static double *v;
  static u8 *Y, *row;
  static i32 *S;
  static int sz;
  int n = K * N, m = t->m, ok = 1;
  if (sz < n) sz = n, v = al(8 * n), Y = al(n), row = al(n), S = al(4 * n);
  double sc = Q / (double)(1 << BB), id = 256. / Q;
  for (int c = 0; c < n; c++) {
    double x = rint(bp[c] * sc) + as[c] + (o->cs + o->corr[c & (N - 1)]) + f[c];
    x -= Q * rint(x * (1. / Q));
    v[c] = x;
    Y[c] = (i32)rint(x * id);
    S[c] = 0;
  }
  u8 w[m], e[32];
  for (int k = 0; k < u; k++) {
    u8 *z = Xo + k * m;
    memcpy(z, Y + k * m, m);
    for (int j = 0; j < u; j++) {
      xof(w, m, t->salt, k, sel[j], 3);
      for (int c = 0; c < m; c++) z[c] -= w[c];
    }
  }
  for (int k = 0; k < u - 1; k++) {
    xi(e, sel[k]);
    for (int j = u - 1; j > k; j--) {
      gmul(w, Xo + (j - 1) * m, e, t->L);
      for (int c = 0; c < m; c++) Xo[j * m + c] -= w[c];
    }
  }
  for (int k = u - 2; k >= 0; k--) {
    for (int j = k + 1; j < u; j++) {
      ginv(e, sel[j], sel[j - k - 1]);
      gmul(Xo + j * m, Xo + j * m, e, t->L);
    }
    for (int j = k; j < u - 1; j++)
      for (int c = 0; c < m; c++) Xo[j * m + c] -= Xo[(j + 1) * m + c];
  }
  for (int j = 0; j < u; j++) {
    ok &= seg_chk(sel[j], (char *)Xo + j * m);
    encrow(t, sel[j], Xo + j * m, row, 0, n);
    for (int c = 0; c < n; c++) S[c] += (i8)row[c];
  }
  double mx = 0;
  for (int c = 0; c < n; c++) {
    double r = v[c] - DEL * S[c];
    r -= Q * rint(r * (1. / Q));
    r = fabs(r);
    mx = r > mx ? r : mx;
  }
  return ok && mx < TH;
}
IL void rnd12(u16 *o, const u32 *x, int n) {
  for (int i = 0; i < n; i++) o[i] = (x[i] + (1u << (31 - BB))) >> (32 - BB);
}
static double SG1, SGF; // widths from the norm bound (proved for tables of 2^15 entries or more; error 2^-126 over 2^40 headers and shapes, and 2^-63 once)
static void widths(size_t R, int K, double ss) {
  double G = 168, c = .6267, r = sqrt(K * 2048.), z = 1 << ZB, tf = TD, bD = c * 128 * (r + sqrt(R) + sqrt(1.39 * G)),
         bU = c * z / 2 * sqrt(2048) * (r + sqrt(2048 * tf) + sqrt(24. * K + 2.8 * G)),
         bV = c * 128 * sqrt(1024) * (2 * sqrt(K) + 7.8 + sqrt(2.8 * G)), rD2 = R * 5461.25,
         rU2 = 2048. * 2046 * tf * (z * z - 1) / 12, rV2 = 8192 * 5461.25, rho = sqrt(rD2 + rU2 + rV2);
  double beta = sqrt(bD * bD + bU * bU + bV * bV);
  SG1 = ss * sqrt(1 + beta / rho);
  SGF = ss * sqrt(beta * (rho + beta));
  cdt(&GS_, 3.2);
  cdt(&GE_, SG1);
}
