// lanes and the linear block of the Sig step. PA = the name column, PB = idle rows of Q. The challenge cap keeps its
// bits in rows 0-295 of Q, so ranges start at RO=320; without the cap RO=0. PA row 256i+k: bits 0-17 lo in [0,g2], 18
// s, 19 p, 20 n, 21-24 w1, 25-34 t1, 35-62 K. PB row 1024+256(j mod 4)+k: z_j in [-ZB,ZB] in bits 0-19 (j<4) or 20-39;
// bit 40 = single bits (rows 1024,1280,1536,1792: c=+1, c=-1, c=0 with sign 1, with sign 0; from row RO: ranges)
#pragma once
#include "mldsa.h"
#ifndef ID_SIG
#define ID_SIG 26
#endif
#ifdef NOCAP
namespace au {
enum { LX_, LW_, LT_, LH_, LB_, LZ_, NL_ = 7, CA_ = 4, BO = 1024, RO = 0, BB = 40 };
static inline int zl(int j) { return j > 3; }
static inline int zr(int j) { return 1024 + 256 * (j & 3); }
enum { oC = 0, oT = 256, oZ = 768, oM = 1280, oF = 1536, oK = 1792, oW = 1880, oH = 1920, oO, oS = oO + 4, nO };
enum { bQ = RO, bH = RO + 64, bI = RO + 72, bN = RO + 80, bL = RO + 84, bX = RO + 88 };
#else
namespace au {
enum { LX_, LW_, LT_, LH_, LB_, LZ_, NL_ = 7, CA_ = 4, BO = 1024, RO = 320, BB = 40 };
static inline int zl(int j) { return j > 3; }
static inline int zr(int j) { return 1024 + 256 * (j & 3); }
enum { oC = 0, oT = 256, oZ = 768, oM = 1280, oF = 1536, oK = 1792, oW = 1880, oH = 1920, oO, oS = oO + 4, nO };
enum { bQ = RO, bH = RO + 64, bI = RO + 72, bN = RO + 80, bL = RO + 84, bX = RO + 88 };
#endif
static int L0, M0, NQB;
static F AT[2][7][256], TH[256], J4, W8[2], RX[4], IP[256], P10[25], P16[64], P8[64], P2[256], CF, QT;
static mpz_class CZ, QZ, PZ;
static void nt(F* a) {
  F t[128];
  vscale(t, a + 128, J4, 128);
  for (int i = 0; i < 128; i++) {
    a[i + 128] = a[i] - t[i];
    a[i] += t[i];
  }
  for (int h = 0; h < 2; h++) {
    F* x = a + 128 * h;
    vscale(t, x + 64, W8[h], 64);
    for (int i = 0; i < 64; i++) {
      x[i + 64] = x[i] - t[i];
      x[i] += t[i];
    }
  }
  vmul(a, a, TH, 256);
  for (int q = 0; q < 4; q++) ntt64(a + 64 * q);
}  // values at the 256 roots of X^256+1
static void ntT(F* a) {
  for (int q = 0; q < 4; q++) ntt64T(a + 64 * q);
  vmul(a, a, TH, 256);
  for (int h = 0; h < 2; h++) {
    F* x = a + 128 * h;
    for (int i = 0; i < 64; i++) {
      F u = x[i];
      x[i] = u + x[i + 64];
      x[i + 64] = u - x[i + 64];
    }
    vscale(x + 64, x + 64, W8[h], 64);
  }
  for (int i = 0; i < 128; i++) {
    F u = a[i];
    a[i] = u + a[i + 128];
    a[i + 128] = u - a[i + 128];
  }
  vscale(a + 128, a + 128, J4, 128);
}
static void words(F* o, const F* x, const F* w, int m, int n, const F& k) {
  const F* a[64];
  F c[64];
  for (int s = 0; s < m; s++) a[s] = x + s, c[s] = w[s] * k;
  vlin(o, a, c, m, n, m, 0);
}
static void small(F* o, const F* m, const F* on, const F* sg) {
  F s = F0;
  for (int k = 0; k < 256; k++) {
    o[oM + k] = m[k];
    o[oF + k] = s += m[k];
  }
  vmul(o + oF, o + oF, IP, 256);
  for (int g = 0; g < 4; g++) o[oO + g] = vdot(on + 64 * g, P8, 64);
  o[oS] = vdot(sg, P2, 256);
}
static void fw(F* o, const F* x) {
  x += L0 * LS;
  const F* b = x + LB_ * LS + BO;
  F z[7][256], t[256], u[3][256];
  for (int k = 0; k < 256; k++) {
    o[oC + k] = b[k] - b[256 + k];
    u[0][k] = b[k] + b[256 + k];
    u[2][k] = b[256 + k] + b[512 + k];
    u[1][k] = u[0][k] + b[512 + k] + b[768 + k];
  }
  nt(o + oC);
  small(o, u[0], u[1], u[2]);
  for (int j = 0; j < 7; j++) {
    memcpy(z[j], x + (LZ_ + zl(j)) * LS + zr(j), 8192);
    nt(z[j]);
  }
  for (int I = 0; I < 2; I++) {
    const F* a[4];
    F c[4];
    for (int h = 0; h < 2; h++) {
      F* y = o + (h ? oZ : oT) + 256 * I;
      for (int i = 0; i < 4; i++)
        a[i] = x + (h ? LX_ : LT_) * LS + 1024 * I + 256 * i, c[i] = h ? -RX[i] : RX[i] * fu(8192);
      vlin(y, a, c, 4, 256, 1, 0);
      nt(y);
    }
    for (int j = 0; j < 7; j++) {
      vmul(t, z[j], AT[I][j], 256);
      for (int k = 0; k < 256; k++) o[oZ + 256 * I + k] += t[k];
    }
  }
  static F pad[2600];
  words(o + oK, x + LT_ * LS, P10, 25, 88, F1);
  memcpy(pad, x + LW_ * LS, 32 * NR);
  words(o + oW, pad, P16, 63, 40, F1);
  F s = F0;
  for (int i = 0; i < NR; i++) s += x[LH_ * LS + i];
  o[oH] = s;
}
static void ft(F* o, const F* er, const F* r, const F* k) {
  k += L0;
  F lo[256], N[256], hi[8] = {F1}, u[3][256], c[8], *hb = hi + 4;
  veq(lo, r, 8);
  for (int b = 0; b < 3; b++)
    for (int i = 0; i < 1 << b; i++) {
      hi[i + (1 << b)] = hi[i] * r[8 + b];
      hi[i] -= hi[i + (1 << b)];
    }
  memcpy(N, lo, 8192);
  nt(N);
  vscale(o + oC, N, k[LB_] * (hb[0] - hb[1]), 256);
  vscale(u[0], lo, k[LB_] * (hb[0] + hb[1]), 256);
  vscale(u[1], lo, k[LB_] * r[10], 256);
  vscale(u[2], lo, k[LB_] * (hb[1] + hb[2]), 256);
  small(o, u[0], u[1], u[2]);
  for (int j = 0; j < 7; j++) c[j] = hi[zr(j) >> 8] * k[LZ_ + zl(j)];
  for (int I = 0; I < 2; I++) {
    F s = F0, *y = o + oZ + 256 * I;
    for (int i = 0; i < 4; i++) s += RX[i] * hi[4 * I + i];
    vscale(o + oT + 256 * I, N, s * k[LT_] * fu(8192), 256);
    const F* a[7];
    for (int j = 0; j < 7; j++) a[j] = AT[I][j];
    vlin(y, a, c, 7, 256, 1, 0);
    s *= k[LX_];
    for (int i = 0; i < 256; i++) y[i] -= s;
    vmul(y, y, N, 256);
  }
  static F pad[2600];
  words(o + oK, er, P10, 25, 88, k[LT_]);
  memcpy(pad, er, 32 * NR);
  words(o + oW, pad, P16, 63, 40, k[LW_]);
  o[oH] = k[LH_];
}
static void bw(const F* g, F* y) {
  y += L0 * LS;
  F t[256], u[256], v[256], w[256], *b = y + LB_ * LS + BO;
  memcpy(t, g + oC, 8192);
  ntT(t);
  vmul(u, g + oF, IP, 256);
  vscale(v, P2, g[oS], 256);
  for (int q = 0; q < 4; q++) vscale(w + 64 * q, P8, g[oO + q], 64);
  F s = F0;
  for (int k = 255; k >= 0; k--) {
    s += u[k];
    F m = s + g[oM + k] + w[k];
    b[k] += m + t[k];
    b[256 + k] += m - t[k] + v[k];
    b[512 + k] += w[k] + v[k];
    b[768 + k] += w[k];
  }
  for (int j = 0; j < 7; j++) {
    vmul(t, g + oZ, AT[0][j], 256);
    vmul(u, g + oZ + 256, AT[1][j], 256);
    for (int k = 0; k < 256; k++) t[k] += u[k];
    ntT(t);
    F* z = y + (LZ_ + zl(j)) * LS + zr(j);
    for (int k = 0; k < 256; k++) z[k] += t[k];
  }
  for (int I = 0; I < 2; I++)
    for (int h = 0; h < 2; h++) {
      memcpy(t, g + (h ? oZ : oT) + 256 * I, 8192);
      ntT(t);
      for (int i = 0; i < 4; i++) {
        F* z = y + (h ? LX_ : LT_) * LS + 1024 * I + 256 * i;
        vaxpy(z, z, t, h ? -RX[i] : RX[i] * fu(8192), 256);
      }
    }
  for (int s = 0; s < 25; s++) {
    vscale(t, g + oK, P10[s], 88);
    for (int i = 0; 25 * i + s < NR; i++) y[LT_ * LS + 25 * i + s] += t[i];
  }
  for (int i = 0; i < 33; i++) {
    vscale(t, P16, g[oW + i], 64);
    for (int s = 0; s < 63 && 63 * i + s < NR; s++) y[LW_ * LS + 63 * i + s] += t[s];
  }
  for (int i = 0; i < NR; i++) y[LH_ * LS + i] += g[oH];
}
static F zf(const mpz_class& x) {
  F a = F0;
  mpz_export(a.l, 0, -1, 8, 0, 0, x.get_mpz_t());
  return a * R2;
}
static mpz_class fz(const F& x) {
  F a = x * raw(1);
  mpz_class r;
  mpz_import(r.get_mpz_t(), 4, -1, 8, 0, 0, a.l);
  return r;
}
static void consts() {
  if (NQB) return;
  ml::init();
  u64 e[4] = {P0 >> 9 | P1 << 55, P1 >> 9, 0, P3 >> 9};
  F ps = fpow(fu(5), e, 4);
  J4 = fpow(ps, 128);
  W8[0] = fpow(ps, 64);
  W8[1] = fpow(ps, 192);
  const int ex[4] = {5, 1, 7, 3};
  for (int q = 0; q < 4; q++) {
    F x = fpow(ps, ex[q]), s = F1;
    for (int i = 0; i < 64; i++, s *= x) TH[64 * q + i] = s;
  }
  for (int i = 0; i < 4; i++) RX[i] = fpow(fu(1ULL << 54), i);
  for (int i = 0; i < 256; i++) {
    IP[i] = inv(fu(i + 1));
    P2[i] = i < 254 ? fpow(fu(2), i) : F0;
    if (i < 25) P10[i] = fpow(fu(1024), i);
    if (i < 63) P16[i] = fpow(fu(16), i);
    if (i < 64) P8[i] = fpow(fu(8), i);
  }
  for (int I = 0; I < 2; I++)
    for (int j = 0; j < 7; j++) {
      for (int k = 0; k < 256; k++) {
        F s = F0;
        for (int i = 0; i < 4; i++) s += RX[i] * fi(ml::AC[4 * I + i][j][k]);
        AT[I][j][k] = s;
      }
      nt(AT[I][j]);
    }
  mpz_bin_uiui(CZ.get_mpz_t(), 256, ml::TAU);
  PZ = fz(-F1) + 1;
  QZ = PZ / (4 * CZ);
  NQB = mpz_sizeinbase(QZ.get_mpz_t(), 2) - 1;
  CF = zf(CZ);
  QT = zf(QZ - (mpz_class(1) << NQB));
}
static void table(i64 w[7][64]) {
  using namespace ml;
  memset(w, 0, 7 * 512);
  for (int u = 0; u < 17; u++) w[LX_][u] = 1 << u;
  w[LX_][17] = G2 - 131071;
  w[LX_][18] = 1 - G2;
  w[LX_][19] = G2 - 2;
  w[LX_][20] = 2 - G2;
  for (int u = 0; u < 4; u++) w[LX_][21 + u] = 2 * G2 << u, w[LW_][21 + u] = 1 << u;
  for (int u = 0; u < 10; u++) w[LT_][25 + u] = 1 << u;
  for (int u = 0; u < 28; u++) w[LX_][35 + u] = (u < 27 ? 1 : -1) * ((i64)Q << u);
  w[LH_][19] = w[LH_][20] = 1;
  for (int h = 0; h < 2; h++) {
    i64* z = w[LZ_ + h] + 20 * h;
    for (int u = 0; u < 18; u++) z[u] = 1 << u;
    z[18] = ZB - 262143;
    z[19] = -ZB;
  }
  w[LB_][BB] = 1;
}
}
static void lanes_auth() {
  using namespace au;
  consts();
  i64 w[7][64];
  table(w);
  for (int l = 0; l < NL_; l++) {
    F x[64];
    for (int u = 0; u < 64; u++) x[u] = fi(w[l][u]);
    int i = deflane(ID_SIG, CA_ + (l > 3), x);
    if (!l) L0 = i;
  }
  M0 = defmac(Mac{ID_SIG, nO, 0, fw, ft, bw});
}
