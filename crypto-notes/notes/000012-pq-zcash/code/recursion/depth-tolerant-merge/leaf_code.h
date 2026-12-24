// The encoded body of a leaf. It omits t_0, the u_{0,e}, h_00 and G', which (L3) and (L4) determine.
#pragma once
#include "coder.h"
#include "leaf_check.h"
const size_t LEAF_CAP = 140800;

// Solves (L3) and (L4) for the omitted messages. Verify does so in exact arithmetic.
template <class T = Float> static void solve_leaf(const LeafRecord& r, LeafBody& b) {
  K X[27];
  leaf_scalars(r, X);
  for (int i = PG_T0; i < row_u(1, 0); i++) memset(b.at(i), 0, 128);
  memset(b.at(PG_H), 0, 12 * 128);
  static LeafResidues R;
  leaf_residues<T>(r, X, b, R);
  for (int rho = 0; rho < LER; rho++)
    for (int k = 0; k < D; k++) b.at(row_t(0, rho))[k] = sb(R.t[rho][k], R.t[rho][k + D]);
  for (int e = 0; e < 24; e++)
    for (int k = 0; k < 64; k++) {
      auto red_ = [&](int n) { return sb(R.u[e][n], R.u[e][n + D]); };
      b.at(row_u(0, e))[k] = k ? sb(red_(k), red_(D - k)) : red_(0);
    }
  K rem[D], quot[384], s = neg(X[X_L4]);
  reduce_laurent(R.f, rem, quot);
  for (int k = 0; k < 64; k++)
    for (int c = 0; c < 3; c++) b.at(row_h(0, 0, c))[k] = (k ? rem[k] - rem[D - k] : rem[0]).a[c];
  auto ext = [&](int row, int step) { return K(*b.at(row), *b.at(row + step), *b.at(row + 2 * step)); };
  for (int j = 1; j <= 4; j++) s += X[X_NU + j - 1] * (ext(row_h(j, j, 0), 4) - ext(PG_G + 3 * (j - 1), 1));
  for (int c = 0; c < 3; c++) *b.at(PG_G + 12 + c) = s.a[c];
  for (int k = 0; k < D; k++) {  // the residues with the new messages, for a parent's quotients
    for (int rho = 0; rho < LER; rho++) R.t[rho][k] = R.t[rho][k + D];
    for (int e = 0; e < 24 && k < 64; e++) R.u[e][k] = sb(R.u[e][k], b.at(row_u(0, e))[k]);
    for (int c = 0; c < 3 && k < 64; c++) R.f[LO + k].a[c] = sb(R.f[LO + k].a[c], b.at(row_h(0, 0, c))[k]);
  }
  b.solved = std::make_shared<LeafQuotients>();
  split_residues(R, X, b, *b.solved);
}
static void gather_z(const vector<int>& z, vector<int> (&part)[4]) {
  for (int i = 0; i < LROWS; i++) {
    if (i > SIGN_ROW && i < 323) continue;
    auto& v = part[i >= LI + LBL ? 3 : i >= LI ? 2 : is_mask(i)];
    v.insert(v.end(), &z[i * D], &z[i * D] + D);
  }
}
static bool encode_leaf(const LeafBody& b, Bytes& out) {
  Writer w;
  if (*b.at(PG_N1) >> 16 || *b.at(PG_N2) >> 16) return false;
  w.bits(*b.at(PG_N1), 16), w.bits(*b.at(PG_N2), 16);
  for (int i = 0; i < 16 * PG_G; i++) {
    if (b.page[i] >> 38) return false;
    w.bits(b.page[i], 38);
  }
  for (int i = 0; i < 12; i++) w.field(*b.at(PG_G + i));
  for (int i = 16 * (PG_H + 12); i < 16 * (PG_H + 180); i++) w.field(b.page[i]);
  vector<i64> u(96 * 64);
  for (int i = 0; i < 96 * 64; i++) u[i] = ce(b.at(row_u(1, 0))[i]);
  vector<int> part[4];
  gather_z(b.z, part);
  bool ok = put_gauss(w, u.data(), u.size());
  for (auto& v : part) ok = ok && put_gauss(w, v.data(), v.size());
  out = w.b;
  return ok && out.size() <= LEAF_CAP;
}
template <class T = Float> static bool parse_leaf(const LeafRecord& rec, const u8* p, size_t n, LeafBody& b) {
  if (n > LEAF_CAP) return false;
  Reader r(p, n);
  std::fill(b.page.begin(), b.page.end(), 0);
  std::fill(b.z.begin(), b.z.end(), 0);
  *b.at(PG_N1) = r.bits(16), *b.at(PG_N2) = r.bits(16);
  for (int i = 0; i < 16 * PG_G; i++) b.page[i] = r.bits(38);
  for (int i = 0; i < 12; i++) *b.at(PG_G + i) = r.field();
  for (int i = 16 * (PG_H + 12); i < 16 * (PG_H + 180); i++) b.page[i] = r.field();
  vector<i64> u(96 * 64), part[4];
  get_gauss(r, u.data(), u.size());
  int rows[4] = {281, 36, LBL, LER}, at[4] = {0};
  for (int k = 0; k < 4; k++) part[k].resize(rows[k] * D), get_gauss(r, part[k].data(), part[k].size());
  if (!r.done()) return false;
  for (int i = 0; i < 96 * 64; i++) b.at(row_u(1, 0))[i] = fq(u[i]);
  for (int i = 0; i < LROWS; i++) {
    if (i > SIGN_ROW && i < 323) continue;
    int k = i >= LI + LBL ? 3 : i >= LI ? 2 : is_mask(i);
    for (int l = 0; l < D; l++) {
      i64 v = part[k][at[k]++];
      if (std::abs(v) > 128 * 1024) return false;
      b.z[i * D + l] = v;
    }
  }
  solve_leaf<T>(rec, b);
  return true;
}
