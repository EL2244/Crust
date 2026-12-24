// Checking a leaf's body, and the quotients that a parent needs for it.
#pragma once
#include "leaf.h"

// What is left of each equation of (L3) before reduction: a multiple of X^128 + 1 and,
// under a trace, an element y = -y^* with free cells at X^k + X^{128-k} and X^64.
struct LeafQuotients {
  u64 t[LER][D], u[24][D], a[3][D];  // u[e]: 64 free cells, then 64 quotient cells
  K f[448];                          // 64 free cells, then the quotient from X^{-127} to X^{253}
};
struct LeafDigests {
  Col pre[2] = {Col(144 * D), Col(144 * D)}, o[2] = {Col(16 * D), Col(16 * D)};
  u64 p[2][KA * D];
  Digest g[2];
};
enum {
  BAD_FORM = 1,
  BAD_NORM = 2,
  BAD_DIGEST = 4,
  BAD_T = 8,
  BAD_U = 16,
  BAD_F = 32,
  BAD_L4 = 64,
  BAD_WINDOW = 128
};

// round 0: A' M_{<384}, with its quotient; round 1: A' M
template <class T = Float>
static bool leaf_digest(const i16* page, int round, LeafDigests& g, u64 (*quot)[D] = 0) {
  if (round == 0) {
    static typename T::Spec x[48];
    u64 o[3][256];
    for (int b = 0; b < 48; b++) T::cells(page, 8 * b, 384, x[b]);
    matrix_times<T>(Keys<T>::get().Ap, 3, x, 48, o);
    for (int r = 0; r < 3; r++)
      for (int k = 0; k < D; k++) {
        g.p[0][r * D + k] = sb(o[r][k], o[r][k + D]);
        if (quot) quot[r][k] = o[r][k + D];
      }
  } else if (std::is_same<T, Float>::value) {
    Hat h;
    hats({page}, h);
    names(h, g.p[1], 3);
  } else exact_commit(page, 3, g.p[1]);
  prehash_rows(g.p[round], g.pre[round].data());
  digest_round<T>(g.pre[round].data(), 1, round ? g.o[0].data() : 0, g.o[round].data(), g.g[round]);
  return g.g[round].ok && word_test_p(g.p[round]);
}
static void trace(const i64* y, i64* out) {  // y has 256 coefficients; 64 coordinates of Tr(y)
  out[0] = y[0] - y[D];
  for (int k = 1; k < 64; k++) out[k] = y[k] - y[k + D] - y[D - k] + y[2 * D - k];
}
// Splits a Laurent polynomial into remainder (128 values) and quotient (381 values).
static void reduce_laurent(const K* y, K* rem, K* quot) {
  K* Q = quot + LO;
  for (int k = 253; k >= 0; k--) Q[k] = y[LO + k + D] - (k + D <= 253 ? Q[k + D] : K());
  for (int k = -LO; k < 0; k++) Q[k] = y[LO + k];
  for (int k = 0; k < D; k++) rem[k] = y[LO + k] - Q[k] - (k ? Q[k - D] : K());
}
// The left sides of (L3) minus the right sides; for a valid body t is zero in R, and u and f have zero trace.
struct LeafResidues {
  u64 t[LER][256], u[24][256];
  K f[LW];
};
template <class T = Float>
static void leaf_residues(const LeafRecord& r, const K* X, const LeafBody& b, LeafResidues& R) {
  static LeafColumn<T> Z;
  static XSpectra<T> xs;
  static LinearParts lin;
  static K k[LI], tmp[LW];
  Z.load(b.z.data());
  Z.commit(R.t);
  for (int j = 0; j < 5; j++)
    for (int rho = 0; rho < LER; rho++) {
      u64 t[D];
      for (int l = 0; l < D; l++) t[l] = j ? mu(b.at(row_t(j, rho))[l], 1024) : b.at(row_t(0, rho))[l];
      add_times_c(r.c[j], t, D, 1, R.t[rho], -1);
    }
  static i64 u[24][256];
  xs.load(r.xs);
  Z.combinations(xs, u);
  for (int e = 0; e < 24; e++) {
    for (int l = 0; l < 256; l++) R.u[e][l] = fq(u[e][l]);
    for (int j = 0; j < 5; j++) add_times_c(r.c[j], b.at(row_u(j, e)), 64, 1, R.u[e], -1);
  }
  row_weights(X, k);
  lin.compute(Z, X, k);
  memset((void*)R.f, 0, sizeof R.f);
  weighted_correlation(Z, Z, k, R.f);
  lin.add_ell(0, X, R.f);
  for (int i = 0; i < 5; i++) {
    memset((void*)tmp, 0, sizeof tmp);
    if (i) lin.add_ell(i, X, tmp);
    for (int c = 0; c < 3; c++)
      for (int j = i; j < 5; j++) {  // row 0 goes with c_j alone
        u64 h[64 * 3];
        for (int l = 0; l < 64; l++) h[3 * l] = b.at(row_h(i, j, c))[l];
        add_times_c(r.c[j], h, 64, 3, &tmp[LO].a[c], -1);
      }
    for (int c = 0; c < 3; c++) add_times_c(r.c[i], &tmp[0].a[c], i ? LO + 255 : LW - D, 3, &R.f[0].a[c], 1);
  }
}
static int split_residues(const LeafResidues& R, const K* X, const LeafBody& b, LeafQuotients& Q) {
  int bad = 0;
  for (int rho = 0; rho < LER; rho++)
    for (int k = 0; k < D; k++) {
      Q.t[rho][k] = R.t[rho][k + D];
      if (R.t[rho][k] != Q.t[rho][k]) bad |= BAD_T;
    }
  for (int e = 0; e < 24; e++) {
    u64 rem[D];
    for (int k = 0; k < D; k++) rem[k] = sb(R.u[e][k], R.u[e][k + D]);
    for (int k = 0; k < 64; k++) {
      Q.u[e][k] = rem[k + 1], Q.u[e][64 + k] = R.u[e][D + k];
      if (k ? rem[k] != rem[D - k] : rem[0] != 0) bad |= BAD_U;
    }
  }
  K rem[D];
  memset((void*)Q.f, 0, sizeof Q.f);
  reduce_laurent(R.f, rem, Q.f + 64);
  for (int k = 0; k < 64; k++) {
    Q.f[k] = rem[k + 1];
    if (k ? !(rem[k] == rem[D - k]) : !rem[0].z()) bad |= BAD_F;
  }
  auto ext = [&](int row, int step) { return K(*b.at(row), *b.at(row + step), *b.at(row + 2 * step)); };
  K s = neg(ext(PG_G + 12, 1)) - X[X_L4];
  for (int j = 1; j <= 4; j++) s += X[X_NU + j - 1] * (ext(row_h(j, j, 0), 4) - ext(PG_G + 3 * (j - 1), 1));
  if (!s.z()) bad |= BAD_L4;
  return bad;
}
template <class T = Float>
static int leaf_equations(const LeafRecord& r, const K* X, const LeafBody& b, LeafQuotients& Q) {
  static LeafResidues R;
  leaf_residues<T>(r, X, b, R);
  return split_residues(R, X, b, Q);
}
static void window_values(const LeafBody& b, int a, i64* v) {
  for (int k = 0; k < 64; k++) {
    u64 s = 0;
    for (int j = 1; j <= 4; j++) s = ad(s, b.at(row_u(j, a + j - 1))[k]);
    v[k] = ce(s);
  }
}
static bool in_window(const LeafBody& b) {
  for (int a = 0; a < 21; a++) {
    i64 v[64];
    window_values(b, a, v);
    for (i64 x : v)
      if (x < -(1 << 20) || x >= 1 << 20) return false;
  }
  return true;
}
static inline void split32(int z, i16& a, i16& b, i16& c) {
  a = ((z + 16) & 31) - 16, z = (z - a) >> 5;
  b = ((z + 16) & 31) - 16, c = (z - b) >> 5;
}
// bounds of the twelve autocorrelations of a leaf slot
const i64 LEAF_BOUND[12] = {14600000, 14600000, 3500000, 3040000, S0,      S0,
                            S0,       S0,       1740000, 1740000, 1740000, 1740000};
// Each plane within its share of the slot's bound, so that any four leaves fit in a slot.
static bool leaf_planes_fit(const vector<int>& z, i64* out = 0) {
  i64 s[5] = {0};
  for (int i = 0; i < LROWS * D; i++) {
    if (abs(z[i]) > 128 * 1024 || (z[i] && i >= 316 * D && i < 323 * D)) return false;
    i16 a, b, c;
    split32(z[i], a, b, c);
    if (i < LI * D) s[0] += a * a, s[1] += b * b, s[4] += c * c;
    else s[2] += a * a + b * b, s[3] += c * c;
  }
  if (out) memcpy(out, s, sizeof s);
  for (int k = 0; k < 4; k++)
    if (4 * s[k] > LEAF_BOUND[k]) return false;
  return s[4] <= LEAF_BOUND[8];
}
static bool page_is_canonical(const LeafBody& b) {
  for (int i = 0; i < M; i++)
    for (int a = 0; a < 16; a++) {
      bool used = i < PG_G || (i >= PG_T0 && i < PG_H + 180) ||
                  (a == 0 && (i < PG_G + 15 || i == PG_N1 || i == PG_N2));
      if (b.page[16 * i + a] >= (used ? q : 1)) return false;
    }
  return true;
}
// The decider for a leaf at a top, in exact arithmetic; 0 means accepted.
// It refuses a kappa at which row_weights would divide by zero.
static int decide_leaf(const LeafRecord& r, const LeafBody& b) {
  if (!page_is_canonical(b) || kpw(r.kappa, LI) == K(1)) return BAD_FORM;
  if (!leaf_planes_fit(b.z)) return BAD_NORM;
  static Col page(N);
  static LeafDigests g;
  static LeafQuotients Q;
  int bad = 0;
  digits16(b.page.data(), page.data());
  if (norm2(page.data()) > S0) return BAD_NORM;
  for (int n = 0; n < 2; n++)
    if (!leaf_digest<Wide>(page.data(), n, g) || memcmp(g.g[n].d, r.d[n], DG)) bad |= BAD_DIGEST;
  if (!in_window(b)) bad |= BAD_WINDOW;
  K X[27];
  leaf_scalars(r, X);
  return bad | leaf_equations<Wide>(r, X, b, Q);
}
