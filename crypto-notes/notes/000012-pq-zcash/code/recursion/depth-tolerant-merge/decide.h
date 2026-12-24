// The pages and digests of a node, and the decider.
#pragma once
#include "poly.h"

struct NodePages {  // columns M_a, M_b, M_c, M_2, M_3 with their field lanes and prehashes
  i16* col[5];
  u64* vals[5];
  u64 p[5][KA * D];
  Digest g[3];
  void fill(const NodeBody& b, int k) {
    if (k == 2) {
      memcpy(col[2], b.mc.data(), 2 * N);
      return;
    }
    coefs_to_values(b.cf[k < 2 ? k : k - 1].data(), vals[k]);
    digits16(vals[k], col[k]);
  }
  void prehash(int k0, int n) {
    Hat h;
    hats(vector<const i16*>(col + k0, col + k0 + n), h);
    names(h, p[k0], 3);
  }
  // round k from the prehashes, with the bit rows in b0
  template <class T = Float> bool digest(int k, i16* b0) {
    int k0 = k ? k + 2 : 0, n = k ? 1 : 3;
    bool ok = true;
    for (int j = k0; j < k0 + n; j++) prehash_rows(p[j], b0 + 144 * j * D), ok &= word_test_p(p[j]);
    i16* o = b0 + (R_O + 16 * k) * D;
    digest_round<T>(b0 + 144 * k0 * D, n, k ? o - 16 * D : 0, o, g[k]);
    return ok && g[k].ok;
  }
};
static NodePages& scratch_pages() {
  static NodePages s;
  if (!s.col[0])
    for (int k = 0; k < 5; k++) s.col[k] = alc<i16>(N + 64), s.vals[k] = alc<u64>(16 * M);
  return s;
}
const i64 TOP_SUM = 300000000;  // cap on the squared norms of Z_0 and the five pages together
static bool z_fits(const vector<int>& z, i16* a, i16* b, i64 pages) {
  for (int v : z)
    if (abs(v) >= 8000) return false;
  split64(z, a, b);
  i64 s = norm2(a);
  return s <= S0 && norm2(b) <= S1 && s + pages <= TOP_SUM;
}
// which coefficients of the pages hold messages or nonces
static bool used_coef(int shape, int page, int lane, int k) {
  if (page == 2) return lane < 9 || (lane == 9 && k == 0);
  if (page == 3) return lane < 14 ? k < 1024 : lane == 14 && k == 0;
  lane += 16 * page;
  if (lane < P && k < 1024) return true;
  if (lane < 12) {
    int g = 2 * lane + (k - 1024) / D;
    return k < 1280 && (!node_slot(shape, g / 12) || g % 12 < 7);
  }
  if (lane < P) return (lane == 12 || lane == 16) && k == 1024;
  if (node_slot(shape, (lane - P) / 2)) return lane % 2 == 0 && k < 3 * NX;
  return k < 1280 && (k % 640 < 81 || k % 640 >= D);
}
// psi W: block b of rows meets psi^(2) at 8b to 8b+7 modulo 81, and half b mod 2 of psi^(1)
static void exact_psi(const i16* w, const i16 (*psi)[D], i64 (*v)[D]) {
  static Narrow::Acc acc[2], top;
  static Narrow::Spec x, y;
  static i16 rows[8 * D];
  clear(acc), clear(top);
  for (int k = 0; k < 81; k++) {
    for (int t = 0; t < 8; t++) memcpy(rows + t * D, psi[16 + (8 * k + t) % 81], 2 * D);
    Narrow::cells(rows, 0, 8, y);
    for (int b : {k, k + 81}) Narrow::cells(w, 8 * b, M, x), Narrow::mac(acc[b % 2], x, y);
  }
  for (int h = 0; h < 2; h++)
    Narrow::reduce(acc[h], x), Narrow::cells(psi[0], 8 * h, 16, y), Narrow::mac(top, x, y);
  lane_sums<Narrow>(&top, 1, v);
}
enum { N_FORM = 32, N_DIGEST = 64, N_RANGE = 128, N_NORM = 256, N_T = 512, N_Y = 1024, N_V = 2048 };
// The decider works in exact arithmetic. 0 means accepted; bits 0 to 4 are those of Native::bad
static int decide_node(const NodeRecord& n, const NodeBody& b) {
  for (int g = 0; g < 4; g++)
    for (int i = 0; i < 16 * M; i++)
      if (b.cf[g][i] >= q || (b.cf[g][i] && !used_coef(n.id.shape, g, i % 16, i / 16))) return N_FORM;
  for (i16 v : b.mc)
    if (v < -64 || v > 63) return N_FORM;
  NodePages& pg = scratch_pages();
  static Col b0(N), b1(N), z0(N), z1(N);
  static FV cfT(16 * M);
  int bad = 0;
  i64 sum = 0;
  for (int k = 0; k < 5; k++) {
    pg.fill(b, k);
    i64 s = norm2(pg.col[k]);
    sum += s;
    if (s > S0) bad |= N_NORM;
  }
  if (bad) return bad;
  for (int k = 0; k < 5; k++) exact_commit(pg.col[k], 3, pg.p[k]);
  for (int k = 0; k < 3; k++)
    if (!pg.digest<Wide>(k, b0.data()) || memcmp(pg.g[k].d, n.d[k], DG)) bad |= N_DIGEST;
  if (!range_bits(n.id.shape, b, b0.data(), b1.data())) bad |= N_RANGE;
  if (!z_fits(b.z, z0.data(), z1.data(), sum)) return bad | N_NORM;
  KV L = lagrange(n.r, M);
  table_page(L, cfT.data());
  static Native nat;
  nat.run(n, b, cfT.data());
  bad |= nat.bad;
  static Col z(N);
  static u64 t[KA][D];
  u64 o[256];
  for (int i = 0; i < N; i++) z[i] = b.z[i];
  exact_commit(z.data(), KA, t[0]);
  for (int r = 0; r < KA; r++) {
    fold_messages(n.cj, [&](int j, int l) { return b.a(j, r * D + l); }, o);
    for (int l = 0; l < D; l++)
      if (sb(o[l], o[l + D]) != t[r][l]) bad |= N_T;
  }
  K y[2][D];
  yeval(z0.data(), L.data(), y[0]), yeval(z1.data(), L.data(), y[1]);
  for (int e = 0; e < 3; e++) {
    fold_messages(n.cj, [&](int j, int l) { return b.m3(j, 3 * l + e); }, o);
    for (int l = 0; l < D; l++)
      if (sb(o[l], o[l + D]) != ad(y[0][l].a[e], mu(64, y[1][l].a[e]))) bad |= N_Y;
  }
  i64 v[1][D];
  exact_psi(z.data(), n.psi, v);
  fold_messages(n.cj, [&](int j, int l) { return b.m3(j, 384 + l); }, o);
  for (int l = 0; l < D; l++)
    if (sb(o[l], o[l + D]) != fq(v[0][l])) bad |= N_V;
  return bad;
}
static void setup_node_id() {  // the identifier covers the parameters, the program and the samplers
  Oracle g(D_SETUP);
  int par[] = {NX, SLOT_SHIFT, E_WIRE, E_HASH, WORK_BITS, K2_BITS, K3_BITS};
  g.add("node", 4).add(MX.digest, 32).add(ID_LEAF, 32).add(par, sizeof par).add(PSI_CDT, sizeof PSI_CDT);
  g.add(LEAF_BOUND, sizeof LEAF_BOUND).add(&TOP_SUM, 8);
  for (auto& p : PROG) {
    for (auto& e : p.wiring) {
      u32 n = e.size();
      g.add(&n, 4);
      for (auto& x : e) g.add(&x.first, 4).add(x.second);
    }
    g.add(p.sites.data(), p.sites.size() * sizeof(Site)).add(p.owns.data(), p.owns.size() * sizeof(Own));
  }
  // the claims with own weights enter through their values at one fixed point
  static NodeRecord n;
  Oracle f(D_SETUP);
  f.add("point", 5);
  n.c = {f.ext(), f.ext(), f.ext(), f.ext(), f.ext()}, n.r = f.ext(), n.a = f.ext();
  for (int s = 0; s < 9; s++) {
    n.id.shape = s < 1 ? LL : s < 4 ? NL : NN, n.id.child[0] = s % 3, n.id.child[1] = (s + 1) % 3;
    Powers p(n.c, tau_count(n.id));
    Point x(p, n.r);
    own_values(n, p, x);
    for (auto& v : n.I) g.add(v);
  }
  g.get(ID_NODE, 32);
}
static void setup_all() {
  setup_matrices(), setup_leaf(), setup_relation(), setup_hash_lanes(), setup_psi();
  close_programs(), setup_node_id();
}
