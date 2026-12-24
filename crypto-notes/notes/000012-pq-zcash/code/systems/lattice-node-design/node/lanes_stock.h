// lanes and blocks of Kec (id KID) and the extra block of SigAlg (id ID_SIG)
#pragma once
#include "keccak_cells.h"
#include "lanes_authority.h"
namespace sk {
enum { lS, lX_, lE_, lR, lQ_, lB, lO, lI, lW, lT, lG, nL };
struct Pk {
  int l, r, n, s;
};
static std::vector<Pk> PK[2];
static int ME, MP[2], RA[1600], RB[1600], RD[1600];
enum {
  pIn = 0,
  pOut = 7,
  pTr = 14,
  pCt = 17,
  pMs,
  pTl,
  pCp,
  pZ,
  pW = 23,
  pD = 42,
  pN = 170,
  pJ = 426,
  pY = 546,
  pLc = 152
};  // offsets in PK[0]; PK[1]
static inline F sh(F a, int s) {
  while (s--) a += a;
  return a;
}
template <int h>
void pfw(F* o, const F* x) {
  for (auto& p : PK[h]) {
    F a = F0;
    const F* y = x + p.l * LS + p.r;
    for (int i = p.n - 1; i >= 0; i--) a = sh(a, p.s) + y[i];
    *o++ = a;
  }
}
template <int h>
void pft(F* o, const F* er, const F*, const F* k) {
  for (auto& p : PK[h]) {
    F a = F0;
    const F* y = er + p.r;
    for (int i = p.n - 1; i >= 0; i--) a = sh(a, p.s) + y[i];
    *o++ = a * k[p.l];
  }
}
template <int h>
void pbw(const F* g, F* x) {
  for (auto& p : PK[h]) {
    F a = *g++, *y = x + p.l * LS + p.r;
    for (int i = 0; i < p.n; i++, a = sh(a, p.s)) y[i] += a;
  }
}
static void tch(F* t, const F* x, int i0) {
  for (int i = i0; i < 1600; i++) t[i] = x[RA[i]] + x[RA[i]] + x[RD[i]] - x[RB[i]];
}
static void tco(F* t, const F* x) {
  for (int j = 0; j < 7; j++) t[(1 << j) - 1] += sh(x[rC + j], 1);
  for (int i = 0; i < 6; i++) t[i < 5 ? i : 1087] += sh(x[rC + 7], 1), t[i < 5 ? 512 + i : 1087] += sh(x[rC + 8], 1);
}
static void tth(F* t, const F* x) {
  F c[320];
  for (int i = 0; i < 320; i++) c[i] = x[i] + x[i + 320] + x[i + 640] + x[i + 960] + x[i + 1280] + x[i + 1600];
  for (int i = 0; i < 320; i++) {
    t[1600 + i] = c[(i + 256) % 320] + c[(i / 64 + 1) % 5 * 64 + ((i + 63) & 63)];
    for (int y = 0; y < 5; y++) t[i + 320 * y] = x[1600 + i];
  }
}
static void tq(F* t, const F* x) {
  memset(t, 0, 2048);
  for (int j = 0; j < 7; j++) t[(1 << j) - 1] = x[qI + j];
  for (int i = 0; i < 320; i++) t[1600 + i] = x[qT + i] + sh(x[qT + 320 + i], 1);
}
static F T_[4][1920];
// row i<1600: Sigma - eX(c-b+2a+2const) + [i>=512] R(c-b+2a) - 2 X(D) + 8Q; theta row: Sigma - 2 X(12 cells) + 8Q + 16Q
static void efw(F* o, const F* x) {
  x += K0 * LS;
  tch(T_[0], x + lE_ * LS, 0);
  tco(T_[0], x + lE_ * LS);
  tch(T_[1], x + lR * LS, 512);
  tth(T_[2], x + lX_ * LS);
  tq(T_[3], x + lQ_ * LS);
  for (int i = 0; i < 1920; i++) {
    o[i] = x[i] - sh(T_[2][i], 1);
    if (i < 1600) o[i] -= T_[0][i];
    if (i >= 512 && i < 1600) o[i] += T_[1][i];
    if (i < 64 || i >= 1600) o[i] += sh(T_[3][i], 3);
  }
}
static void eft(F* o, const F* er, const F*, const F* k) {
  k += K0;
  tch(T_[0], er, 0);
  tth(T_[2], er);
  tq(T_[3], er);
  const F* a[3];
  F c[3] = {k[lS], -sh(k[lX_], 1)};
  int b[4] = {0, 512, 1600, 1920};
  for (int s = 0; s < 3; s++) {
    a[0] = er + b[s];
    a[1] = T_[2] + b[s];
    a[2] = T_[s / 2 * 3] + b[s];
    c[2] = s > 1 ? sh(k[lQ_], 3) : s ? k[lR] - k[lE_] : -k[lE_];
    vlin(o + b[s], a, c, 3, b[s + 1] - b[s], 1, 0);
  }
  F y[9];
  for (int j = 0; j < 9; j++) y[j] = -er[rC + j] * k[lE_];
  tco(o, y - rC);
  for (int j = 0; j < 7; j++) o[(1 << j) - 1] += c[2] * er[qI + j];
}
static void ebw(const F* g, F* x) {
  x += K0 * LS;
  F *e = x + lE_ * LS, *r = x + lR * LS, *X = x + lX_ * LS, *q = x + lQ_ * LS, c[320];
  for (int i = 0; i < 1920; i++) x[i] += g[i];
  for (int i = 0; i < 1600; i++) {
    F d = g[i] + g[i], *y = i < 512 ? e : r;
    if (i < 512) y[RA[i]] -= d, y[RD[i]] -= g[i], y[RB[i]] += g[i];
    else T_[0][RA[i]] += d, T_[0][RD[i]] += g[i], T_[0][RB[i]] -= g[i];
    X[1600 + i % 320] -= d;
    if (i == 511) memset(T_[0], 0, 32 * 1600);
  }
  for (int i = 0; i < 1600; i++) e[i] -= T_[0][i], r[i] += T_[0][i];
  for (int j = 0; j < 7; j++) e[rC + j] -= sh(g[(1 << j) - 1], 1), q[qI + j] += sh(g[(1 << j) - 1], 3);
  for (int i = 0; i < 6; i++) e[rC + 7] -= sh(g[i < 5 ? i : 1087], 1), e[rC + 8] -= sh(g[i < 5 ? 512 + i : 1087], 1);
  for (int i = 0; i < 320; i++) {
    c[i] = sh(g[1600 + (i + 64) % 320] + g[1600 + (i / 64 + 4) % 5 * 64 + ((i + 1) & 63)], 1);
    F u = sh(g[1600 + i], 3);
    q[qT + i] += u;
    q[qT + 320 + i] += u + u;
  }
  for (int i = 0; i < 1920; i++) X[i] -= c[i % 320];
}
static void kbin() {
  for (int i = rC; i < rC + 9; i++) {
    F a = {{PF[0][i], PF[2][i], PF[4][i] & 65535, 0}};
    LV[(K0 + lB) * LS + i] = a * R2;
  }
}
}
static void lanes_stock() {
  using namespace sk;
  kinit();
  KID = 27;
  KBIN = kbin;
  for (int i = 0; i < 1600; i++) {
    int w = i >> 6, z = i & 63;
    RA[i] = SRC_[i];
    RB[i] = SRC_[64 * (w / 5 * 5 + (w + 1) % 5) + z];
    RD[i] = SRC_[64 * (w / 5 * 5 + (w + 2) % 5) + z];
  }
  const int cl[nL] = {0, 1, 2, 3, 5, 0, 4, 4, 4, 4, 5};
  for (int l = 0; l < nL; l++) {
    F w[64] = {};
    if (l == lO) w[16] = F1;
    if (l == lI) w[nI] = F1;
    if (l == lT) w[nB] = F1;
    if (l == lW)
      for (int j = 0; j < 4; j++) w[nW + j] = fpow(fu(2), 60 * j);
    if (l == lG)
      for (int u = 0; u < 63; u++) w[u] = fu(1ULL << u);
    int i = deflane(KID, cl[l], w);
    if (!l) K0 = i;
  }
  auto P = [&](int l, int r, int n, int s = 1) { PK[0].push_back({K0 + l, r, n, s}); };
  for (int h = 0; h < 2; h++)
    for (int i = 0; i < 7; i++) P(h ? lO : lI, 240 * i, i < 6 ? 240 : 160);
  for (int i = 0; i < 3; i++) P(lI, 192 * i, i < 2 ? 192 : 128);
  P(lI, 512, 144);
  P(lI, 656, 254);
  P(lI, 910, 178);
  P(lI, 1088, 512, 0);
  P(lI, 1600, 320, 0);
  P(lW, 1088, 832, 0);
  for (int g = 0; g < 19; g++) P(lW, 60 * g, g < 18 ? 60 : 8);
  for (int k = 0; k < 128; k++) P(lT, bD + 8 * k, 8);
  for (int k = 0; k < 256; k++) P(lO, 64 + 4 * k, 4);
  for (int k = 0; k < 120; k++) P(lT, bJ + 4 * k, 4);
  for (int k = 0; k < 60; k++) P(lT, bY + 2 * k, 2);
  for (int b = 0; b < 8; b++)
    for (int g = 0; g < 19; g++) {
      int a = 272 * b + 15 * g - 128, n = g < 18 ? 15 : 2, c = std::max(-a, 0);
      PK[1].push_back({au::L0 + au::LW_, std::max(a, 0), std::max(n - c, 0), 4});
    }
  for (int q = 0; q < 8; q++) PK[1].push_back({au::L0 + au::LB_, au::BO + 64 * q, 64, 2});
  ME = defmac(Mac{KID, 1920, 0, efw, eft, ebw});
  MP[0] = defmac(Mac{KID, (int)PK[0].size(), 0, pfw<0>, pft<0>, pbw<0>});
  MP[1] = defmac(Mac{ID_SIG, (int)PK[1].size(), 0, pfw<1>, pft<1>, pbw<1>});
}
