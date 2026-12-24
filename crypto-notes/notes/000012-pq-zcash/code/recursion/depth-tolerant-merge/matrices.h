// The public matrices, the 28 tables and the digest chain of Section A.
#pragma once
#include "base.h"
#include <malloc.h>

// Leaf columns: indices below 324 are data rows (9t+l, l<8) and mask rows (9t+8);
// 316 to 322 are empty. Then come 26 blinder rows and 11 error rows.
const int LI = 324, LBL = 26, LER = 11, LROWS = LI + LBL + LER, SIGN_ROW = 315;
static inline bool is_mask(int i) { return i % 9 == 8; }
static inline bool is_data(int i) { return i <= SIGN_ROW && i % 9 != 8; }
// Blocks of eight rows for the transforms: 36 of data rows 9t..9t+7, 5 of masks, 4 of blinders.
const int LBLOCKS = 45, B_MASK = 36, B_BLIND = 41;
static inline int block_row(int k) {
  if (k < 8 * B_MASK) return k / 8 * 9 + k % 8;
  if (k < 8 * B_BLIND) return k - 8 * B_MASK < 36 ? 9 * (k - 8 * B_MASK) + 8 : -1;
  return k - 8 * B_BLIND < LBL ? LI + k - 8 * B_BLIND : -1;
}
const int ZX_ERR = 852, ZX_BL = 984;  // first error row and first blinder row of Z_x
const int R_PRE = 432, R_O = 1008;    // bit rows: blocks of 144 prehash rows, blocks of 16 for o
enum { T_A = 0, T_AX = 11, T_U = 22, T_B2 = 25, T_B3 = 26, T_B = 27 };

struct Matrices {
  FV A;                // A[(rho * M + i) * D + l]
  FV AL;               // A''[(rho * 350 + i) * D + l], i < 324 + 26
  FV BU;               // B_U[(row * 26 + b) * D + l], 9 rows
  vector<i64> a2, a3;  // a (448 rows) and a' (16 rows), centered modulo q'
  i16 B[26][D];        // the toy relation
  // A table is up to three planes, with weights 1, t, t^2, on a range of rows.
  struct Table {
    vector<FV> plane;
    vector<std::pair<int, int>> ranges;
  } tab[NTAB];
  u8 digest[32];
};
static Matrices MX;

static void setup_matrices() {
  mallopt(M_TRIM_THRESHOLD, 1 << 30), mallopt(M_MMAP_THRESHOLD, 1 << 30);  // keep freed memory
  init0();
  finit();
  Oracle g(D_SETUP);
  int par[] = {M, D, KA, WT, P, NTAB, DG, TG, LI, LBL, LER};
  g.add(par, sizeof par).add(&q, 8).add(&q2, 8).add(&S0, 8).add(&S1, 8);
  g.get(MX.digest, 32);
  auto fill = [&](FV& v, size_t n) {
    v.resize(n);
    for (auto& x : v) x = g.field();
  };
  fill(MX.A, (size_t)KA * N);
  setkey(MX.A.data());
  fill(MX.AL, (size_t)LER * 350 * D);
  for (int r = 0; r < LER; r++)
    for (int i = 316; i < 323; i++) memset(&MX.AL[(r * 350 + i) * D], 0, 8 * D);
  fill(MX.BU, 9 * LBL * D);
  auto fill2 = [&](vector<i64>& v, int rows) {
    v.resize(rows * D);
    for (auto& x : v) {
      x = g.below(q2, 4);
      if (x > (i64)q2 / 2) x -= q2;
    }
  };
  fill2(MX.a2, 448);
  fill2(MX.a3, 16);
  for (auto& row : MX.B)
    for (auto& x : row) x = (int)g.below(501, 2) - 250;

  auto table = [&](int n, int planes) {
    if (MX.tab[n].plane.empty()) MX.tab[n].plane.assign(planes, FV(N, 0));
    return &MX.tab[n];
  };
  auto blinder_rows = [&](u64* dst, const u64* src) {
    for (int k = 0; k < 12; k++) memcpy(dst + (ZX_BL + 26 * k) * D, src, 8 * LBL * D);
  };
  for (int r = 0; r < LER; r++) {
    auto t = table(T_A + r, 1);
    for (int i = 0; i < M; i++) memcpy(&t->plane[0][i * D], &MX.AL[(r * 350 + i / 4) * D], 8 * D);
    t->ranges = {{0, M}};
    t = table(T_AX + r, 1);
    blinder_rows(t->plane[0].data(), &MX.AL[(r * 350 + LI) * D]);
    if (r < 3) {
      memcpy(t->plane[0].data(), &MX.A[(size_t)r * N], 8 * 384 * D);
      t->ranges.push_back({0, 384});
    }
    t->ranges.push_back({ZX_BL, M});
  }
  for (int r = 0; r < 9; r++) {
    auto t = table(T_U + r / 3, 3);
    blinder_rows(t->plane[r % 3].data(), &MX.BU[r * LBL * D]);
    t->ranges = {{ZX_BL, M}};
  }
  auto t2 = table(T_B2, 1), t3 = table(T_B3, 1), tb = table(T_B, 1);
  for (int i = 0; i < R_O + 64; i++) {
    int src = i < R_PRE ? i : i < R_O ? (i - R_PRE) % 144 : 432 + (i - R_O) % 16;
    for (int l = 0; l < D; l++) {
      t2->plane[0][i * D + l] = fq(MX.a2[src * D + l]);
      if (i >= R_O) t3->plane[0][i * D + l] = fq(MX.a3[(i - R_O) % 16 * D + l]);
    }
  }
  t2->ranges = {{0, R_O + 64}};
  t3->ranges = {{R_O, R_O + 64}};
  for (int i = 0; i < SIGN_ROW; i++)
    for (int n = 0; n < 4 && i % 9 < 8; n++) {
      u64* row = &tb->plane[0][(4 * i + n) * D];
      if (i / 9 < 26)
        for (int l = 0; l < D; l++) row[l] = fq(MX.B[i / 9][l]);
      else row[0] = fq(-251LL << (i / 9 - 26));
    }
  tb->ranges = {{0, 4 * SIGN_ROW}};
}

// Transforms of the matrices, made on first use.
template <class T> struct Keys {
  RowSpectra<T> a2, a3, AL[LER], BU[9], Ap[3], B;
  Keys() {
    a2.init(MX.a2.data(), 448, false), a3.init(MX.a3.data(), 16, false);
    for (int r = 0; r < LER; r++) {
      FV a(8 * LBLOCKS * D, 0);
      for (int k = 0; k < 8 * LBLOCKS; k++)
        if (block_row(k) >= 0) memcpy(&a[k * D], &MX.AL[(r * 350 + block_row(k)) * D], 8 * D);
      AL[r].init_field(a.data(), 8 * LBLOCKS);
    }
    for (int r = 0; r < 9; r++) BU[r].init_field(&MX.BU[r * LBL * D], LBL);
    for (int r = 0; r < 3; r++) Ap[r].init_field(&MX.A[(size_t)r * N], 384);
    vector<i64> b8(26 * 8 * D);  // block t repeats B^(t) eight times
    for (int k = 0; k < 26 * 8 * D; k++) b8[k] = MX.B[k / (8 * D)][k % D];
    B.init(b8.data(), 26 * 8, false);
  }
  static const Keys& get() {
    static Keys k;
    return k;
  }
};
typedef Exact<256> Wide;
typedef Exact<128> Narrow;
// the first rows of A W, by exact arithmetic
static void exact_commit(const i16* w, int rows, u64* t) {
  static RowSpectra<Narrow> A[KA];
  static Narrow::Spec* s = alc<Narrow::Spec>(M / 8);
  if (!A[0].s)
    for (int r = 0; r < KA; r++) A[r].init_field(&MX.A[(size_t)r * N], M);
  for (int b = 0; b < M / 8; b++) Narrow::cells(w, 8 * b, M, s[b]);
  matrix_times<Narrow>(A, rows, s, M / 8, (u64(*)[D])t);
}

// T<b>: out[i] = sum_l pb[l] * T[i][l]
static void table_form(int n, const K* pb, K* out) {
  auto& t = MX.tab[n];
  memset((void*)out, 0, sizeof(K) * M);
  for (size_t c = 0; c < t.plane.size(); c++) {
    alignas(64) u64 w[3][D];
    for (int l = 0; l < D; l++) {
      K x = pb[l] * TT[c];
      for (int e = 0; e < 3; e++) w[e][l] = x.a[e];
    }
    int period = n < T_AX || n == T_B ? 4 : 1;  // four equal rows in turn
    for (auto r : t.ranges)
      for (int i = r.first; i < r.second; i += period) {
        if (n >= T_AX && n < T_B2 && i >= ZX_BL + LBL) {
          out[i] = out[i - LBL];
          continue;
        }
        const u64* x = &t.plane[c][i * D];
        __m512i lo[3], hi[3];
        for (int e = 0; e < 3; e++) lo[e] = hi[e] = _mm512_setzero_si512();
        for (int l = 0; l < D; l += 8) {
          __m512i v = _mm512_loadu_si512(x + l);
          for (int e = 0; e < 3; e++) mac(lo[e], hi[e], v, _mm512_load_si512(w[e] + l));
        }
        K s;
        for (int e = 0; e < 3; e++) s.a[e] = red(_mm512_reduce_add_epi64(rdq(lo[e], hi[e])));
        s += out[i];
        for (int k = 0; k < period; k++) out[i + k] = s;
      }
  }
}
// T(r): out[l] = sum_i L[i] * T[i][l]
static void table_value(int n, const K* L, K* out) {
  auto& t = MX.tab[n];
  for (int l = 0; l < D; l++) out[l] = K();
  bool blinder = n >= T_AX && n < T_B2;
  int period = n < T_AX || n == T_B ? 4 : 1;
  vector<int> rows;
  KV w;
  for (auto r : t.ranges)
    for (int i = r.first; i < r.second; i += period) {
      if (blinder && i >= ZX_BL + LBL) break;
      K s = L[i];
      for (int k = 1; k < period; k++) s += L[i + k];
      if (blinder && i >= ZX_BL)
        for (int k = 1; k < 12; k++) s += L[i + LBL * k];
      rows.push_back(i), w.push_back(s);
    }
  for (size_t c = 0; c < t.plane.size(); c++)
    for (int l = 0; l < D; l += 32) {
      __m512i tot[4][3];
      for (int v = 0; v < 12; v++) tot[v / 3][v % 3] = _mm512_setzero_si512();
      for (size_t j0 = 0; j0 < rows.size(); j0 += 256) {
        __m512i lo[4][3], hi[4][3];
        for (int v = 0; v < 12; v++) lo[v / 3][v % 3] = hi[v / 3][v % 3] = _mm512_setzero_si512();
        for (size_t j = j0; j < std::min(rows.size(), j0 + 256); j++) {
          const u64* x = &t.plane[c][rows[j] * D + l];
          for (int v = 0; v < 4; v++) {
            __m512i y = _mm512_loadu_si512(x + 8 * v);
            for (int e = 0; e < 3; e++) mac(lo[v][e], hi[v][e], y, _mm512_set1_epi64(w[j].a[e]));
          }
        }
        for (int v = 0; v < 12; v++)
          tot[v / 3][v % 3] = _mm512_add_epi64(tot[v / 3][v % 3], rdq(lo[v / 3][v % 3], hi[v / 3][v % 3]));
      }
      for (int k = 0; k < 32; k++)
        out[l + k] +=
            K(red(tot[k / 8][0][k % 8]), red(tot[k / 8][1][k % 8]), red(tot[k / 8][2][k % 8])) * TT[c];
    }
}

// ---- One round of the digest chain, with all that a parent writes into its bit columns.
struct Digest {
  u32 o[64], e[32];
  u8 d[DG];
  i64 s2[256], s3[256];  // the unreduced sums of products of B_2 and B_3
  i64 k2[64], k3[32];    // the quotients by q'
  bool ok;               // the word test passes and the quotients are in range
};
const int K2_BITS = 10, K3_BITS = 8;
static void o_rows(const u32* o, i16* rows) {  // 16 rows, two bits of each word in a row
  for (int r = 0; r < 16; r++)
    for (int l = 0; l < D; l++) rows[r * D + l] = o[l / 2] >> (2 * r + l % 2) & 1;
}
static void prehash_rows(const u64* p, i16* rows) {  // p[rho * D + l]; 144 rows
  for (int r = 0; r < 3; r++)
    for (int b = 0; b < 48; b++)
      for (int l = 0; l < D; l++) rows[(48 * r + b) * D + l] = p[r * D + l] >> b & 1;
}
static bool word_test_p(const u64* p) {
  for (int i = 0; i < 3 * D; i++)
    if (p[i] >> 32 == 0xffff) return false;
  return true;
}
// pre: the bit rows of the round's npages prehashes; prev: the bit rows of o_{n-1}, or null;
// orows receives the bit rows of o_n.
template <class T = Float>
static void digest_round(const i16* pre, int npages, const i16* prev, i16* orows, Digest& g) {
  static typename T::Acc acc;
  static typename T::Spec x;
  auto& key = Keys<T>::get();
  clear(acc);
  for (int b = 0; b < 18 * npages; b++) {
    T::cells(pre, 8 * b, 144 * npages, x);
    T::mac(acc, x, key.a2.s[b]);
  }
  for (int b = 0; prev && b < 2; b++) {
    T::cells(prev, 8 * b, 16, x);
    T::mac(acc, x, key.a2.s[54 + b]);
  }
  lane_sums<T>(&acc, 1, &g.s2);
  g.ok = true;
  auto split = [&](i64 v, u32& word, i64& quot, int bits) {
    i64 r = v % (i64)q2;
    if (r < 0) r += q2;
    word = r, quot = (v - r) / (i64)q2;
    if (quot < -(1 << (bits - 1)) || quot >= 1 << (bits - 1)) g.ok = false;
  };
  for (int w = 0; w < 64; w++) {
    split(g.s2[2 * w + 1] - g.s2[2 * w + 1 + D], g.o[w], g.k2[w], K2_BITS);
    if ((g.o[w] & 0x55555500) == 0x55555500 || (g.o[w] & 0xaaaaaa00) == 0xaaaaaa00) g.ok = false;
  }
  o_rows(g.o, orows);
  clear(acc);
  for (int b = 0; b < 2; b++) {
    T::cells(orows, 8 * b, 16, x);
    T::mac(acc, x, key.a3.s[b]);
  }
  lane_sums<T>(&acc, 1, &g.s3);
  for (int w = 0; w < 32; w++) {
    split(g.s3[4 * w + 3] - g.s3[4 * w + 3 + D], g.e[w], g.k3[w], K3_BITS);
    if (g.e[w] >> 16 == 0xffff) g.ok = false;
  }
  hash_h(g.e, g.d);
}
