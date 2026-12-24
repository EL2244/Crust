// The program: sites, own values and gates, written once for several interpreters.
#pragma once
#include "hash_lanes.h"
#include "leaf_check.h"

enum Shape { LL, NL, NN };  // kinds of the two slots
static inline bool node_slot(int shape, int z) { return z < shape; }
enum { Z0, Z1, MA, MB, MC, M2, M3, TC, B0, B1, U0, U1 };  // columns of a node slot
enum { Z2 = 2, ZX = 3, PG = 4 };                          // and of a leaf slot
enum Page { PA, P2, P3, PT, PU };  // PA has the 32 lanes of M_a and M_b; PU the quotient lanes
static inline int page_column(int pg, int lane) {
  return pg == PA ? MA + lane / 16 : pg == P2 ? M2 : pg == P3 ? M3 : pg == PT ? TC : U0;
}
const int NX = 27, SLOT_SHIFT = 8192, E_WIRE = 140, E_HASH = 16385, NONCE_ROW = M - 1;
enum Base {
  bXI,
  bXI128,
  bXINV,
  bXINV128,
  bSG,
  bSG8,
  bSG3,
  bXINX,
  bR,
  bRM,
  bNU,
  bNU324,
  bR16,
  bA,
  bAM,
  bA128M,
  bU,
  bXI16,
  bLNU,
  NBASE
};
const int COPIED[4] = {bXI, bXI16, bAM, bA128M};  // bases 19 + 4z + k come from the node's own X
static inline int x_lane(int z, int n = 0) { return 28 + 2 * z + n / 2; }
static inline int x_off(int n, int block) { return 640 * (n % 2) + D * block; }
static inline int g_off(int g) { return 1024 + D * (g % 2); }
static inline int row_psi2(int u) { return 16 * u; }
static inline int row_psi1(int a) { return 16 * a + 2; }
static inline int row_c(int j) { return 16 * j + 4; }

// geometric types: base, its n-th power, n, stride, over K or not, and a second factor in sigma
struct GeoType {
  int b, e, n, stride;
  bool ext;
  int e2, n2;
};
enum { gT8, gT3, gXI, gXINV, gXNX, gXIK, gXINVK, gLANE16, gSYM = 9, gR = 11, NGEO };
const GeoType GEO[NGEO] = {
    {bXI, bXI128, 128, 1, 0, bSG8, 8},   {bXI, bXI128, 128, 1, 0, bSG3, 3}, {bXI, bXI128, 128, 1, 0, -1, 1},
    {bXINV, bXINV128, 128, 1, 0, -1, 1}, {bXI, bXINX, NX, 3, 1, -1, 1},     {bXI, bXI128, 128, 3, 1, -1, 1},
    {bXINV, bXINV128, 128, 3, 1, -1, 1}, {19, 20, 16, 3, 1, -1, 1},         {23, 24, 16, 3, 1, -1, 1},
    {21, 22, 128, 3, 1, -1, 1},          {25, 26, 128, 3, 1, -1, 1},        {bR, bRM, M, 1, 0, -1, 1}};

enum SiteKind { sGEO, sFIX, sRING, sC81, sMB, sXS, sXB, sQH, sQB, sHL };
enum FixForm { fONE, fEXT, fLANE, fBITS };  // one value; one element of K; 8 digits; 27 bits
struct Site {
  int kind, page, lane, off, type;
  bool operator<(const Site& o) const {
    return std::tie(kind, page, lane, off, type) < std::tie(o.kind, o.page, o.lane, o.off, o.type);
  }
};
static vector<std::pair<int, K>> fix_weights(const Site& s) {
  if (s.type == fONE) return {{s.off, K(1)}};
  vector<std::pair<int, K>> w;
  int n = s.type == fEXT ? 1 : s.type == fLANE ? 8 : 27;
  for (int i = 0; i < n; i++)
    for (int c = 0; c < 3; c++)
      w.push_back({s.off + 3 * i + c, TT[c].s(1ULL << (s.type == fLANE ? 6 * i : i))});
  return w;
}
// Own values. oROW and oCOEF are polynomials in Y given by values on H or by reading weights.
enum OwnKind {
  oBASE,
  oONE,
  oSYM,
  oDIG,
  oTAU,
  oXI,
  oSG,
  oRINV,
  oRHO,
  oL16,
  oL36,
  oLROW,
  oTHETA,
  oFP,
  oCONST,
  oROW,
  oCOEF,
  oSITE,
  oBITS,
  oHASHB,
  oHASHC
};
typedef array<int, 5> Own;  // kind, slot (2 for a leaf slot, -1 if shared), three indices
enum NodeRow {
  rA0,
  rA1,
  rS2,
  rS3,
  rSL,
  rLO,
  rHI = rLO + 2,
  rWa = rHI + 2,
  rWb = rWa + 2,
  rWc = rWb + 2,
  rI = rWc + 2,
  rGATE,
  NROW_N = rGATE + 2
};
enum LeafRow {
  lZ,
  lTA,
  lXS,
  lV = lXS + 4,
  lSIGN,
  lSX = lSIGN + 4,
  lERR = lSX + 4,
  lACX,
  lAC2,
  lW,
  lH = lW + 5,
  lWIN = lH + 10,
  lL4 = lWIN + 4,
  lA = lL4 + 5,
  lS2 = lA + 2,
  lS3 = lS2 + 2,
  lPRE = lS3 + 2,
  NROW_L
};
enum { cFT = -2, cFY0 = -3, cFY1 = -4 };  // weights on the t_j, and on the y_j and v_j
typedef array<int, 3> Group;              // page, lane, geometric type (-1: none)
static std::map<Group, int> GROUPS;

template <class B> struct Describe {
  typedef typename B::V V;
  B& b;
  int shape;
  V tot, cs, T[NTAB], TA, TAp, TAx, Tall;
  Describe(B& b_, int s) : b(b_), shape(s) {}
  V own(int k, int z = -1, int i = 0, int j = 0, int l = 0) { return b.own({k, z, i, j, l}); }
  V by(const V& x, int k, int z = -1, int i = 0, int j = 0, int l = 0) {
    return b.mul(x, own(k, z, i, j, l));
  }
  V tau(const V& x, int e, int over_m = 0) { return by(x, oTAU, -1, e, over_m); }
  V geo_site(int pg, int lane, int off, int ty) { return b.site({sGEO, pg, lane, off, ty}); }
  V fix(int pg, int lane, int off, int form) { return b.site({sFIX, pg, lane, off, form}); }
  V mc(int kind, int lane, int off = 0) { return b.site({kind, 0, lane, off, 0}); }
  V Y(int j, int ty, int l0 = 0) { return geo_site(P3, j / 2, j % 2 * 512 + 3 * l0, ty); }
  V YF(int j, int a) { return fix(P3, j / 2, j % 2 * 512 + 24 * a, fLANE); }
  V YK(int j, int a) { return YF(j, a) + YF(j, a + 1) * TT[1] + YF(j, a + 2) * TT[2]; }
  V Ycell(int j, int l) { return fix(P3, j / 2, j % 2 * 512 + 3 * l, fEXT); }
  V acorr(int g) {
    return geo_site(PA, g / 2, g_off(g), gXI) + geo_site(PA, g / 2, g_off(g), gXINV) -
           fix(PA, g / 2, g_off(g), fONE);
  }
  V horner(const V* x, int n, const V& p) {  // sum_i p^i x_i
    V s = x[n - 1];
    for (int i = n - 2; i >= 0; i--) s = b.mul(s, p) + x[i];
    return s;
  }
  void tables() {
    for (int n = 0; n < NTAB; n++) T[n] = geo_site(PT, n / 3, 384 * (n % 3), gXIK);
    V sg = own(oBASE, -1, bSG);
    if (!b.sealed) {
      TA = horner(T, 11, sg), TAp = horner(T + T_AX, 3, sg);
      TAx = TAp + by(horner(T + T_AX + 3, 8, sg), oBASE, -1, bSG3);
    }
    if (shape == LL) return;
    if (b.sealed) {
      Tall = horner(T, NTAB, sg);
      return;
    }
    V rest[2] = {TAx, by(horner(T + T_U, 6, sg), oSG, -1, 11)};
    Tall = TA + by(rest[0] + rest[1], oSG, -1, 11);
  }
  void node(int z);
  void leaf(int z);
  void run() {
    tables();
    for (int z = 0; z < 2; z++) node_slot(shape, z) ? node(z) : leaf(z);
    if (!B::scalar) return;
    tot = tot + by(mc(sQH, 0), oBITS, -1, 0) + by(mc(sQB, 0), oBITS, -1, 1) + mc(sHL, 0);
    cs = cs + own(oHASHC);
    V f[3], sum;
    for (int h = 0; h < 3; h++)
      for (int c = 0; c < 3; c++) {
        f[h] = f[h] + geo_site(P2, 3 * h + c, 0, gR) * TT[c];
        sum = sum + fix(P2, 3 * h + c, 0, fONE) * TT[c].s(M);
      }
    b.zero(horner(f, 3, own(oBASE, -1, bRM)) - tot, 4);
    b.zero(sum - cs, 3);
  }
  void finish(int z, V t, V c) {
    tot = tot + (z ? tau(t, SLOT_SHIFT) : t);
    if (B::scalar) cs = cs + (z ? tau(c, SLOT_SHIFT) : c);
  }
};
#include "slots.h"
