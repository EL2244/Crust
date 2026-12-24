// The leaf of Section B: relation, record, entry and the equations (L3) before reduction.
#pragma once
#include "matrices.h"

const int LANES = 114, NXI = 1284, XBYTES = 4 * LANES;
// widths of the discrete Gaussians
const double SG_DATA0 = 5300, SG_MASK0 = 10500, SG_BLIND0 = 11000, SG_ERR0 = 11000;  // W_0
const double SG_MASK = 110, SG_BLIND = 100, SG_ERR = 100;                            // W_1..W_4
// caps of the two public filters
const double CAP_X = 420000, CAP_C = 2000;
// rows of the page
const int PG_G = 352, PG_N1 = 383, PG_T0 = 384, PG_U = 472, PG_H = 952, PG_N2 = 1295;
static inline int row_t(int j, int r) { return j ? 88 * (j - 1) + 8 * r : PG_T0 + 8 * r; }
static inline int row_u(int j, int e) { return PG_U + 96 * j + 4 * e; }
static inline int row_h(int i, int j, int c) { return PG_H + 12 * (5 * i - i * (i - 1) / 2 + j - i) + 4 * c; }
// places in the vector X of the entry
enum {
  X_TAU,
  X_KAPPA,
  X_KAPPA36,
  X_XI,
  X_XI115,
  X_XI128,
  X_SIGMA,
  X_NU = 7,
  X_NUINV = 11,
  X_S = 15,
  X_L4 = 19,
  X_A = 20,
  X_U = 23,
  X_DIG = 24
};

static u8 ID_LEAF[32];
// bit rows at the data indices below 315
struct Witness {
  i16 w[4][LI][D];
};

struct LeafRecord {
  u8 x[XBYTES], d[2][DG], chain[2][32], tag[TG];
  K tau, xi, kappa, nu, sigma, u;
  i16 xs[NXI][16];  // the x_I, as 16 lanes of M_c
  i16 c[5][D];      // c[0] = 1
  bool degenerate() const { return nu.z(); }
};
struct LeafBody {
  FV page = FV(16 * M);  // values of the field lanes, page[row * 16 + lane]
  vector<int> z = vector<int>(LROWS * D);
  std::shared_ptr<struct LeafQuotients> solved;  // set by the parser, which solves (L3) and (L4)
  u64* at(int row) { return &page[16 * row]; }
  const u64* at(int row) const { return &page[16 * row]; }
};

static void setup_leaf() {
  double par[] = {SG_DATA0, SG_MASK0, SG_BLIND0, SG_ERR0, SG_MASK, SG_BLIND, SG_ERR, CAP_X, CAP_C};
  int lay[] = {LANES, NXI, PG_G, PG_N1, PG_T0, PG_U, PG_H, PG_N2};
  Oracle(D_SETUP)
      .add("leaf", 4)
      .add(MX.digest, 32)
      .add(par, sizeof par)
      .add(lay, sizeof lay)
      .get(ID_LEAF, 32);
}
static void expand_x(const u8* seed, i16 (*xs)[16]) {
  Oracle g(D_X);
  g.add(seed, 32);
  static u32 r[NXI];
  g.get(r, sizeof r);
  static i16 b[NXI], b2[NXI];
  const u32 top = 45 * 5776 << 14;  // 18 bits give two values below 76
  for (int i = 0; i < NXI; i += 12)
    for (int m = _mm512_mask_cmpge_epu32_mask(0xfff, _mm512_maskz_loadu_epi32(0xfff, r + i),
                                              _mm512_set1_epi32(top));
         m; m &= m - 1)
      for (u32& v = r[i + __builtin_ctz(m)]; v >= top;) g.get(&v, 4);
  for (int I = 0; I < NXI; I++) {
    u32 pair = (r[I] >> 14) % 5776;
    b[I] = pair % 76 - 38, b2[I] = pair / 76 - 38;
  }
  for (int I = 0; I < NXI; I++) {
    __m256i row = _mm256_maskz_set1_epi16(r[I] & 0x3ffe, 1 - 2 * (int)(r[I] & 1));
    row = _mm256_mask_set1_epi16(_mm256_mask_set1_epi16(row, 1, b[I]), 1 << 14, b2[I]);
    _mm256_storeu_si256((__m256i*)xs[I], row);
  }
}
static void expand_c_leaf(const u8* seed, i16 (*c)[D]) {
  memset(c, 0, 5 * D * 2);
  c[0][0] = 1;
  static u8 rest[64][256];  // b mod (k + 1), or 255 if b is refused
  for (int k = 0; k < 64 && !rest[63][1]; k++)
    for (int b = 0; b < 256; b++) rest[k][b] = b < 256 / (k + 1) * (k + 1) ? b % (k + 1) : 255;
  for (u8 j = 1; j <= 4; j++) {
    Oracle g(D_C_LEAF);
    g.add(seed, 32).add(&j, 1);
    u64 signs;
    g.get(&signs, 8);
    i16 v[64];
    for (int k = 0; k < 64; k++) {  // inside-out shuffle of 16 zeros, 28 ones and 20 twos
      u8 s;
      do s = rest[k][g.byte()];
      while (s == 255);
      v[k] = v[s];
      v[s] = k < 16 ? 0 : k < 44 ? 1 : 2;
    }
    for (int k = 0; k < 64; k++) {
      c[j][k] = signs >> k & 1 ? -v[k] : v[k];
      if (k) c[j][D - k] = -c[j][k];
    }
  }
}
static void leaf_query1(LeafRecord& r) {
  Oracle g(D_LEAF1);
  g.add(ID_LEAF, 32).add(r.x, XBYTES).add(r.d[0], DG).get(r.chain[0], 32);
  r.tau = g.ext(), r.xi = g.ext(), r.kappa = g.ext(), r.nu = g.ext(), r.sigma = g.ext();
  expand_x(r.chain[0], r.xs);
}
static void leaf_query2(LeafRecord& r) {
  Oracle(D_LEAF2).add(r.chain[0], 32).add(r.d[1], DG).get(r.chain[1], 32);
  expand_c_leaf(r.chain[1], r.c);
}
static void leaf_link(LeafRecord& r) {
  Oracle g(D_LEAF_LINK);
  g.add(r.chain[1], 32).get(r.tag, TG);
  r.u = g.ext();
}

// ---- The toy relation.
static i64 EJ[8][D];                                          // E_l(J), reduced
static u64 EJ_OFFSET[8][D];                                   // E_l(J) + 64256 J on lanes 1 to 114
static void step_value(const i16 (*w)[D], int l, i64* out) {  // sum_t B^(t) W_{l,t} in R
  i64 s[2 * D] = {0};
  for (int t = 0; t < 26; t++)
    for (int k = 0; k < D; k++)
      if (int b = w[9 * t + l][k])
        for (int e = 0; e < D; e++) s[k + e] += b * MX.B[t][e];
  for (int k = 0; k < D; k++) out[k] = s[k] - s[k + D];
}
static void chain_value(const i16 (*w)[D], int l, i64* out) {  // E_l(W)
  step_value(w, l, out);
  for (int k = 0; k < D; k++) {
    for (int b = 0; b < 9; b++) out[k] -= (251LL << b) * w[9 * (26 + b) + l][k];
    for (int b = 0; b < 8 && l < 7; b++) out[k] -= (1LL << b) * w[9 * b + l + 1][k];
  }
}
static void setup_relation() {
  static i16 w[LI][D];
  for (auto& row : w)
    for (int k = 1; k <= LANES; k++) row[k] = 1;
  for (int l = 0; l < 8; l++) {
    chain_value(w, l, EJ[l]);
    for (int k = 1; k <= LANES; k++) EJ_OFFSET[l][k] = fq(EJ[l][k] + 64256);
  }
}
// Fills in the results and quotients from the free bits, writes the statement to x, and returns false if a sum is out of range.
static bool complete_witness(Witness& W, u8* x) {
  for (int j = 0; j < 4; j++)
    for (int l = 0; l < 8; l++) {
      i64 v[D];
      step_value(W.w[j], l, v);
      for (int k = 1; k <= LANES; k++) {
        i64 s = v[k] + 64256;
        if (s < 0 || s >= 251 * 512) return false;
        for (int b = 0; b < 9; b++) W.w[j][9 * (26 + b) + l][k] = s / 251 >> b & 1;
        if (l == 7) x[j * LANES + k - 1] = s % 251;
        else
          for (int b = 0; b < 8; b++) W.w[j][9 * b + l + 1][k] = s % 251 >> b & 1;
      }
    }
  return true;
}
static bool is_witness(const i16 (*w)[D], const u8* xj) {
  for (int i = 0; i < SIGN_ROW; i++)
    for (int k = 0; k < D && is_data(i); k++)
      if (w[i][k] < 0 || w[i][k] > (k >= 1 && k <= LANES)) return false;
  for (int l = 0; l < 8; l++) {
    i64 v[D];
    chain_value(w, l, v);
    for (int k = 1; k <= LANES; k++)
      if (v[k] != (l == 7 ? xj[k - 1] : 0) - 64256) return false;
  }
  return true;
}

// ---- The entry: 27 elements of K as the first 81 of 128 cells.
static void leaf_scalars(const LeafRecord& r, K* X) {
  KV px = pows(r.xi, D + 1), pt = pows(r.tau, 38);
  X[X_TAU] = r.tau, X[X_KAPPA] = r.kappa, X[X_KAPPA36] = kpw(r.kappa, 36);
  X[X_XI] = r.xi, X[X_XI115] = px[115], X[X_XI128] = px[128], X[X_SIGMA] = r.sigma;
  K ej[8], J, ni = kinv(r.nu), up(1), down(1), rhs;
  for (int k = 1; k <= LANES; k++) J += px[k];
  Planes pl(px.data(), D);
  for (int l = 0; l < 8; l++) ej[l] = pl.dot(EJ_OFFSET[l], D);
  for (int j = 1; j <= 4; j++) {
    up *= r.nu, down *= ni;
    K xj, s;
    u64 xw[D] = {0};
    for (int k = 1; k <= LANES; k++) xw[k] = r.x[(j - 1) * LANES + k - 1];
    xj = pl.dot(xw, D);
    for (int l = 0; l < 8; l++) {
      K one = l == 7 ? ej[l] - xj : ej[l];             // <E_l(J) - x~>
      K two = one + J.s(64256) - (l == 7 ? xj : K());  // <E_l(J) - 2 x~>
      s += pt[8 * j - 7 + l] * two, rhs += pt[8 * j - 7 + l] * one;
    }
    if (j < 4) s += pt[33 + j];
    if (j > 1) s -= pt[32 + j];
    X[X_NU + j - 1] = up, X[X_NUINV + j - 1] = down, X[X_S + j - 1] = down * s;
    if (j > 1) X[X_A + j - 2] = down * pt[8 * (j - 1)];
  }
  X[X_L4] = rhs, X[X_U] = r.u;
  u8 bytes[45] = {0};
  memcpy(bytes, r.d, 2 * DG);
  for (int w = 0; w < 9; w++) {
    u64 v = 0;
    memcpy(&v, bytes + 5 * w, 5);
    X[X_DIG + w / 3].a[w % 3] = v;
  }
}
static inline K leaf_a(const K* X, int j) { return j == 1 ? X[X_NUINV] : X[X_A + j - 2]; }
// the weights k_i of the data rows
static void row_weights(const K* X, K* k) {
  static KV den(LI), pre(LI);
  K acc(1);
  for (int i = 0; i < LI; i++) {
    den[i] = X[X_KAPPA].s(om[4 * i]) - K(1);
    pre[i] = acc, acc *= den[i];
  }
  acc = kinv(acc);
  KV pt = pows(X[X_TAU], 9);
  K top[9];
  for (int l = 0; l < 8; l++) top[l] = pt[l + 1] * (X[X_KAPPA36].s(om[144 * l]) - K(1));
  for (int i = LI - 1; i >= 0; i--) {
    k[i] = acc * pre[i] * top[i % 9];
    acc *= den[i];
  }
}

// ---- A leaf column in the transformed domain, and the pieces of (L3) that are linear in it.
const int LO = 127, LW = 512;  // a Laurent polynomial has its coefficient of X^k at index k + LO
template <class T> struct alignas(64) XSpectra {
  typename T::Word v[4][256][344];  // v[I mod 4][point][I / 4]
  void load(const i16 (*xs)[16]) {
    alignas(64) static i16 rows[8 * D];
    static typename T::Spec s;
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 43; b++) {
        for (int t = 0; t < 8; t++) {
          static const i16 none[16] = {0};
          const i16* x = 4 * (8 * b + t) + a < NXI ? xs[4 * (8 * b + t) + a] : none;
          memcpy(rows + t * D, x, 28);
          rows[t * D + 64] = x[14];
        }
        T::cells(rows, 0, 8, s);
        for (int f = 0; f < 256; f++) memcpy(&v[a][f][8 * b], &s.v[f], 64);
      }
  }
};
template <class T> struct LeafColumn {
  const int* w;
  typename T::Spec s[LBLOCKS];
  void load(const int* rows) {
    w = rows;
    __m512i x[128];
    for (int b = 0; b < LBLOCKS; b++) {
      for (int l = 0; l < D; l += 8) {
        for (int t = 0; t < 8; t++) {
          int i = block_row(8 * b + t);
          x[l + t] = i < 0 ? _mm512_setzero_si512()
                           : _mm512_cvtepi32_epi64(_mm256_loadu_si256((__m256i*)(w + i * D + l)));
        }
        t88(x + l);
      }
      T::forward(x, s[b]);
    }
  }
  void commit(u64 (*t)[256]) const {  // A_L W
    matrix_times<T>(Keys<T>::get().AL, LER, s, LBLOCKS, t);
    for (int r = 0; r < LER; r++)
      for (int k = 0; k < D; k++) t[r][k] = ad(t[r][k], fq(w[(LI + LBL + r) * D + k]));
  }
  void blinders(u64 (*out)[256]) const { matrix_times<T>(Keys<T>::get().BU, 9, s + B_BLIND, 4, out); }
  void combinations(const XSpectra<T>& X, i64 (*u)[256], bool masks = true) const {  // u_e, before the trace
    static typename T::Acc acc[8];
    for (int e0 = 0; e0 < 24; e0 += 8) {
      const typename T::Word* x[8];
      for (int t = 0; t < 8; t++) x[t] = &X.v[(e0 + t) % 4][0][(e0 + t) / 4];
      T::shifted(acc, x, 344, s, B_MASK);
      lane_sums<T>(acc, 8, u + e0);
    }
    for (int s_ = 0; s_ < 72 && masks; s_++) {
      int digit[3] = {1, 28, 784};
      const int* row = w + (9 * (s_ / 2) + 8) * D;
      for (int k = 0; k < D; k++) u[s_ / 3][k + 64 * (s_ % 2)] += (i64)digit[s_ % 3] * row[k];
    }
  }
};
// out[k + LO] += sum_i k_i (U_i V_i^*)_k over the data rows
template <class T>
static void weighted_correlation(const LeafColumn<T>& a, const LeafColumn<T>& b, const K* k, K* out) {
  static __m512i lo[256][3], hi[256][3];
  memset((void*)lo, 0, sizeof lo), memset((void*)hi, 0, sizeof hi);
  static typename T::Acc s;
  __m512i o[256];
  for (int t = 0; t < B_MASK; t++) {
    T::times_conjugate(s, a.s[t], b.s[t]), T::inverse(s, o);
    __m512i w[3];
    for (int c = 0; c < 3; c++)
      for (int l = 0; l < 8; l++) w[c][l] = k[9 * t + l].a[c];
    for (int n = 0; n < 256; n++) {
      __m512i v = posq(o[n]);
      for (int c = 0; c < 3; c++) mac(lo[n][c], hi[n][c], v, w[c]);
    }
  }
  for (int n = 0; n < 256; n++) {
    if (n == D) continue;
    K v;
    for (int c = 0; c < 3; c++) v.a[c] = red(_mm512_reduce_add_epi64(rdq(lo[n][c], hi[n][c])));
    if (n < D) out[LO + n] += v;
    else out[LO + n - 256] -= v;  // X^256 = -1
  }
}
// The parts of ell_j(W) before the trace, which do not depend on j.
struct LinearParts {
  K chains[LW], rows[LW], sign[LW], U[5][LW];
  template <class T> void compute(const LeafColumn<T>& W, const K* X, const K* k) {
    memset((void*)this, 0, sizeof *this);
    static typename T::Acc acc;
    __m512i o[256];
    clear(acc);
    for (int t = 0; t < 26; t++) T::mac(acc, W.s[t], Keys<T>::get().B.s[t]);
    T::inverse(acc, o);
    KV pt = pows(X[X_TAU], 9), px = pows(X[X_XI], D + 1);
    static K E[LW + D], R[LW + D];
    memset((void*)E, 0, sizeof E), memset((void*)R, 0, sizeof R);
    for (int n = 0; n < 255; n++) {
      u64 v[8];
      for (int l = 0; l < 8; l++) {
        i64 e = (i64)o[n][l];
        for (int b = 0; b < 9 && n < D; b++) e -= (251LL << b) * W.w[(9 * (26 + b) + l) * D + n];
        for (int b = 0; b < 8 && n < D && l < 7; b++) e -= (1LL << b) * W.w[(9 * b + l + 1) * D + n];
        v[l] = fq(e);
      }
      E[LO + n] = dot_field(&pt[1], v, 8);
    }
    for (int n = 0; n < D; n += 8) {  // sum_i k_i W_i
      __m512i lo[3], hi[3];
      for (int c = 0; c < 3; c++) lo[c] = hi[c] = _mm512_setzero_si512();
      for (int i = 0; i <= SIGN_ROW; i++) {
        __m512i v = posq(_mm512_cvtepi32_epi64(_mm256_loadu_si256((__m256i*)(W.w + i * D + n))));
        for (int c = 0; c < 3; c++) mac(lo[c], hi[c], v, _mm512_set1_epi64(k[i].a[c]));
      }
      for (int c = 0; c < 3; c++) {
        __m512i r = rdq(lo[c], hi[c]);
        for (int t = 0; t < 8; t++) R[LO + n + t].a[c] = r[t];
      }
    }
    for (int n = 0; n < D; n++) sign[LO + n - 1] = K(fq(W.w[SIGN_ROW * D + n]));
    // lambda^* E, and (sigma lambda' - J)^* R, by running sums from the top
    K lam, all, part, ones;
    for (int n = LW - 1; n >= 0; n--) {
      lam = X[X_XI] * (E[n + 1] + lam) - px[115] * E[n + 115];
      chains[n] = lam;
      part = X[X_XI] * (R[n + 1] + part) - px[115] * R[n + 115];
      all = R[n] + X[X_XI] * all - px[128] * R[n + 128];
      ones = ones + R[n + 1] - R[n + 115];
      rows[n] = X[X_SIGMA] * (all - part) - ones;
    }
    static u64 b[9][256];
    W.blinders(b);
    for (int j = 0; j < 5; j++)
      for (int n = 0; n < 255; n++) {
        K v(b[j / 2 * 3][n], b[j / 2 * 3 + 1][n], b[j / 2 * 3 + 2][n]);
        if (j % 2) U[j][LO + n - 64] = neg(v);  // X^64 = -X^{-64}
        else U[j][LO + n] = v;
      }
  }
  void add_ell(int j, const K* X, K* out) const {
    if (!j) {
      for (int n = 0; n < LW; n++) out[n] += U[0][n];
      return;
    }
    K a = leaf_a(X, j), s = X[X_S + j - 1], v = X[X_NUINV + j - 1];
    for (int n = 0; n < LO + 255; n++)
      out[n] += a * chains[n] + s * sign[n] + rows[n] + U[j][n] + v * U[0][n];
  }
};
// out += sign * c * a over the integers modulo q; a has n values at the given stride
static void add_times_c(const i16* c, const u64* a, int n, int stride, u64* out, int sign) {
  static i64 x[LW], t[LW + D];
  for (int k = 0; k < n; k++) x[k] = a[k * stride];
  memset(t, 0, 8 * (n + D));
  for (int e = 0; e < D; e++)
    if (i64 s = sign * c[e])
      for (int k = 0; k < n; k++) t[e + k] += s * x[k];
  for (int k = 0; k < n + D - 1; k++) out[k * stride] = ad(out[k * stride], fq(t[k]));
}
