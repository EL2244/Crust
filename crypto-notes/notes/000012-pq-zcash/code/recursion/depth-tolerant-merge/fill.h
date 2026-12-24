// Filling the columns of a slot from the bodies of its children.
#pragma once
#include "decide.h"

struct Columns {
  i16* col[P];
  u64* vals[P];
  Columns() {
    for (int j = 0; j < P; j++) col[j] = alc<i16>(N + 64), vals[j] = alc<u64>(16 * M);
  }
};
static K symbol(i16* const* Q, const K& a) {  // P_o(a), from Z_0, Z_1 and the five pages
  K am = kpw(a, M), sc[7];
  KV ty = pows(am, D + 1), L = lagrange(a, M);
  sc[0] = K(1), sc[1] = K(64), sc[2] = TT[1], sc[3] = TT[2];
  for (int c = 0; c < 3; c++) sc[4 + c] = ty[D] * TT[c];
  K s, y[D];
  for (int n = 0; n < 7; n++) yeval(Q[n], L.data(), y), s += sc[n] * dot_ext(y, ty.data(), D);
  return s;
}
static void commit(i16* const* col, const vector<int>& which, u64 (*t)[KA * D]) {
  vector<const i16*> w;
  for (int j : which) w.push_back(col[j]);
  Hat h;
  hats(w, h);
  static u64 o[P][KA * D];
  names(h, o[0]);
  for (size_t i = 0; i < which.size(); i++) memcpy(t[which[i]], o[i], sizeof o[0]);
}
struct NodeFill {
  Native nat;
  Digest g[3];
  FV cfT = FV(16 * M);
};
// first the gated columns and T
static void node_slot_body(Columns& C, int j0, const NodeRecord& n, const NodeBody& b, NodeFill& f) {
  split64(b.z, C.col[j0], C.col[j0 + Z1]);
  NodePages pg;
  for (int k = 0; k < 5; k++) pg.col[k] = C.col[j0 + MA + k], pg.vals[k] = C.vals[j0 + MA + k], pg.fill(b, k);
  table_page(lagrange(n.r, M), f.cfT.data());
  coefs_to_values(f.cfT.data(), C.vals[j0 + TC]);
  digits16(C.vals[j0 + TC], C.col[j0 + TC]);
}
// then the bit columns, given the prehashes p[k] of the five pages; returns the failed checks
static int node_slot_bits(Columns& C, int j0, const NodeRecord& n, const NodeBody& b, const u64 (*p)[KA * D],
                          NodeFill& f) {
  i16 *b0 = C.col[j0 + B0], *b1 = C.col[j0 + B1];
  memset(b0, 0, 2 * N), memset(b1, 0, 2 * N);
  static NodePages pg;
  memcpy(pg.p, p, sizeof pg.p);
  int bad = 0;
  for (int k = 0; k < 3; k++) {
    if (!pg.digest(k, b0) || memcmp(pg.g[k].d, n.d[k], DG)) bad |= N_DIGEST;
    int k0 = k ? k + 2 : 0;
    const u64* pp[3] = {p[k0], p[1], p[2]};
    write_digest_bits(b0, f.g[k] = pg.g[k], pp, k ? 1 : 3, nPS + 12 * k0, R_O + 16 * k, nOS + 4 * k,
                      nK2 + 5 * k, nK3 + 2 * k);
  }
  if (!range_bits(n.id.shape, b, b0, b1)) bad |= N_RANGE;
  return bad;
}
// and the wires; quot holds the coefficients of the three quotient lanes, or is null
static void node_slot_wires(Columns& C, int j0, const KV& I, const Native& nat, const u64* quot) {
  static FV qv(16 * M);
  if (quot) coefs_to_values(quot, qv.data());
  for (int k = 0; k < 2; k++) {
    u64* x = C.vals[j0 + U0 + k];
    for (int i = 0; i < M; i++) {
      for (int a = 0; a < 9; a++) x[16 * i + a] = nat.w[a / 3][k * M + i].a[a % 3];
      for (int a = 9; a < 16; a++) x[16 * i + a] = k ? 0 : a < 12 ? I[i].a[a - 9] : quot ? qv[16 * i + a] : 0;
    }
    digits16(x, C.col[j0 + U0 + k]);
  }
}
// the quotients of claims 2 and 3, which the final proof needs too
static void fold_quotients(const NodeRecord& n, const NodeBody& b, u64* qy, u64* qv) {
  u64 o[256];
  for (int e = 0; e < 3; e++) {
    fold_messages(n.cj, [&](int j, int l) { return b.m3(j, 3 * l + e); }, o);
    for (int l = 0; l < D; l++) qy[3 * l + e] = o[l + D];
  }
  static Col z(N + 64);
  for (int i = 0; i < N; i++) z[i] = b.z[i];
  i64 full[384];
  pinfull(z.data(), n.psi[0], n.psi[16], full);
  fold_messages(n.cj, [&](int j, int l) { return b.m3(j, 384 + l); }, o);
  for (int l = 0; l < D; l++)
    qv[l] = sb(fq(full[l + D] - full[l + 2 * D]), o[l + D]), qv[D + l] = fq(full[l + 2 * D]);
}
static void node_slot_quotients(const NodeRecord& n, const NodeBody& b, const NodeFill& f, u64* cf) {
  memset(cf, 0, 8 * 16 * M);
  auto put = [&](int lane, int o, const u64* v, int cnt) {
    for (int k = 0; k < cnt; k++) cf[16 * (o + k) + lane] = v[k];
  };
  u64 o[256], qy[384], qv[256], f2[192], f3[224];
  for (int r = 0; r < KA; r++) {
    fold_messages(n.cj, [&](int j, int l) { return b.a(j, r * D + l); }, o);
    put(12, r * D, o + D, D);
  }
  fold_quotients(n, b, qy, qv);
  put(13, 0, qy, 384), put(12, 1024, qv, 256);
  for (int k = 0; k < 3; k++)
    digest_quotients(f.g[k], f2, f3), put(13, 384 + 192 * k, f2, 192), put(14, 224 * k, f3, 224);
}

static void leaf_slot_body(Columns& C, int j0, const LeafBody* const* leaf) {
  for (int k = 0; k < 4; k++) memset(C.col[j0 + k], 0, 2 * N);
  for (int n = 0; n < 4; n++) {
    for (int i = 0; i < LROWS; i++) {
      i16* d[3];
      for (int s = 0; s < 3; s++)
        d[s] = i < LI ? C.col[j0 + s] + (4 * i + n) * D
                      : C.col[j0 + ZX] + (i < LI + LBL ? ZX_BL + 78 * n + 26 * s + i - LI
                                                       : ZX_ERR + 33 * n + 11 * s + i - LI - LBL) *
                                             D;
      for (int l = 0; l < D; l++) split32(leaf[n]->z[i * D + l], d[0][l], d[1][l], d[2][l]);
    }
    memcpy(C.vals[j0 + PG + n], leaf[n]->page.data(), 8 * 16 * M);
    digits16(C.vals[j0 + PG + n], C.col[j0 + PG + n]);
  }
}
// bits, quotients and hash calls of leaf n; p2 is the prehash A' M
static int leaf_slot_rest(Columns& C, int z, int n, const LeafRecord& r, const K* X, const LeafBody& b,
                          const u64* p2, u64* cf) {
  int j0 = 12 * z, bad = 0;
  static LeafQuotients Q;
  static LeafDigests g;
  i16* bits = C.col[j0 + B0 + n / 2];
  auto put = [&](int lane, int o, const u64* v, int cnt, int st = 1) {
    for (int k = 0; k < cnt; k++) cf[16 * (o + k) + 8 * (n % 2) + lane] = v[k * st];
  };
  if (b.solved) Q = *b.solved;
  else bad |= leaf_equations(r, X, b, Q);
  for (int k = 0; k < 2; k++) {
    int h = 2 * (n % 2) + k;
    if (k == 0) leaf_digest(C.col[j0 + PG + n], 0, g, Q.a);
    else {
      memcpy(g.p[1], p2, 8 * 3 * D);
      prehash_rows(p2, g.pre[1].data());
      digest_round(g.pre[1].data(), 1, g.o[0].data(), g.o[1].data(), g.g[1]);
    }
    if (!g.g[k].ok || !word_test_p(g.p[k]) || memcmp(g.g[k].d, r.d[k], DG)) bad |= BAD_DIGEST;
    memcpy(bits + (R_PRE + 144 * h) * D, g.pre[k].data(), 2 * 144 * D),
        memcpy(bits + (R_O + 16 * h) * D, g.o[k].data(), 2 * 16 * D);
    const u64* pp[1] = {g.p[k]};
    write_digest_bits(bits, g.g[k], pp, 1, lPS + 12 * h, R_O + 16 * h, lOS + 4 * h, lK2 + 5 * h, lK3 + 2 * h);
    write_e_slack(bits, lES + 4 * (n % 2), k, g.g[k].e);
    hash_pair(C.col + 24, 16 * z + 4 * n + 2 * k, g.g[k].e);
    u64 f2[192], f3[224];
    digest_quotients(g.g[k], f2, f3), put(1, 512 + 192 * k, f2, 192), put(4, 512 + 224 * k, f3, 224);
  }
  for (int a = 0; a < 21; a++) {
    i64 v[64];
    window_values(b, a, v);
    if (!put_planes(bits, win_row(a), 21, v, 1 << 20, 64 * (n % 2), 64)) bad |= BAD_WINDOW;
  }
  for (int rho = 0; rho < LER; rho++) put(rho / 10, D * (rho % 10), Q.t[rho], D);
  for (int rho = 0; rho < 3; rho++) put(1, D + D * rho, Q.a[rho], D);
  for (int e = 0; e < 24; e++) put(2 + e / 10, D * (e % 10), Q.u[e], D);
  for (int c = 0; c < 3; c++) put(5 + c, 0, &Q.f[0].a[c], 445, 3);
  return bad;
}
