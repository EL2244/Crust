// The encoded body of a node. The copies of psi, c and the x_I are sent as the seeds they expand from.
#pragma once
#include "coder.h"
#include "decide.h"
const size_t NODE_CAP = 577591;

static void put_small(Writer& w, const i64* v, int n) {  // a width, then n values of that width
  int bits = 1;
  for (int i = 0; i < n; i++)
    while (v[i] < -(1LL << (bits - 1)) || v[i] >= 1LL << (bits - 1)) bits++;
  w.bits(bits, 6);
  for (int i = 0; i < n; i++) w.bits(v[i] + (1LL << (bits - 1)), bits);
}
static void get_small(Reader& r, i64* v, int n) {
  int bits = r.bits(6);
  if (bits < 1 || bits > 48) r.ok = false, bits = 1;
  for (int i = 0; i < n; i++) v[i] = r.bits(bits) - (1LL << (bits - 1));
}
static inline bool used_g(int shape, int g) { return !node_slot(shape, g / 12) || g % 12 < 7; }
static bool encode_node(int shape, const NodeBody& b, Bytes& out) {
  Writer w;
  w.b.reserve(NODE_CAP);
  i64 v[D];
  u64 nonce[5] = {b.a(12, 1024), b.a(16, 1024), field_lane(b.mc.data(), NONCE_ROW, 0), b.cf[2][9],
                  b.cf[3][14]};
  for (u64 x : nonce) {
    if (x >> 8) return false;
    w.bits(x, 8);
  }
  for (int pos = 0; pos < 8; pos++) {
    if (!used_position(shape, pos)) continue;
    w.bytes(b.seed[pos], 64);
    for (int k = 0; k < 81; k++) w.field(b.a(x_lane(pos / 4, pos % 4), x_off(pos % 4, 0) + k));
  }
  for (int j = 0; j < P; j++) {
    for (int k = 0; k < 1024; k++) w.field(b.a(j, k));
    for (int k = 0; k < 384; k++) w.field(b.m3(j, k));
  }
  for (int k = 0; k < M; k++)
    for (int a = 0; a < 9; a++) w.field(b.cf[2][16 * k + a]);
  for (int j = 0; j < P; j++) {
    for (int l = 0; l < D; l++) v[l] = ce(b.m3(j, 384 + l));
    put_small(w, v, D);
    if (j >= 24 || !used_g(shape, j)) continue;
    for (int l = 0; l < D; l++) v[l] = ce(b.a(j / 2, g_off(j) + l));
    put_small(w, v, 1), put_small(w, v + 1, D - 1);
  }
  bool ok = put_gauss(w, b.z.data(), N);
  out = std::move(w.b);
  return ok && out.size() <= NODE_CAP;
}
static bool parse_node(int shape, const u8* p, size_t n, NodeBody& b) {
  if (n > NODE_CAP) return false;
  Reader r(p, n);
  for (auto& v : b.cf) std::fill(v.begin(), v.end(), 0);
  std::fill(b.mc.begin(), b.mc.end(), 0);
  b.a(12, 1024) = r.bits(8), b.a(16, 1024) = r.bits(8);
  put_digits(r.bits(8), &b.mc[NONCE_ROW * D]);
  b.cf[2][9] = r.bits(8), b.cf[3][14] = r.bits(8);
  for (int pos = 0; pos < 8; pos++) {
    if (!used_position(shape, pos)) continue;
    int z = pos / 4, k = pos % 4;
    r.bytes(b.seed[pos], 64);
    for (int i = 0; i < 81; i++) b.a(x_lane(z, k), x_off(k, 0) + i) = r.field();
    if (node_slot(shape, z)) {
      static i16 psi[97][D], c[P][D];
      Ch ch[P];
      expand_psi(b.seed[pos][0], psi[0]), expand_c_node(b.seed[pos][1], c, ch);
      write_node_copy(b.mc.data(), z, psi, c);
    } else {
      static i16 xs[NXI][16], c[5][D];
      expand_x(b.seed[pos][0], xs), expand_c_leaf(b.seed[pos][1], c);
      write_leaf_copy(b.mc.data(), pos, xs);
      for (int l = 0; l < 4 * D; l++) b.a(x_lane(z, k), x_off(k, 1) + l) = fq(c[1][l]);
    }
  }
  for (int j = 0; j < P; j++) {
    for (int k = 0; k < 1024; k++) b.a(j, k) = r.field();
    for (int k = 0; k < 384; k++) b.m3(j, k) = r.field();
  }
  for (int k = 0; k < M; k++)
    for (int a = 0; a < 9; a++) b.cf[2][16 * k + a] = r.field();
  i64 v[D];
  for (int j = 0; j < P; j++) {
    get_small(r, v, D);
    for (int l = 0; l < D; l++) b.m3(j, 384 + l) = fq(v[l]);
    if (j >= 24 || !used_g(shape, j)) continue;
    get_small(r, v, 1), get_small(r, v + 1, D - 1);
    for (int l = 0; l < D; l++) b.a(j / 2, g_off(j) + l) = fq(v[l]);
  }
  static vector<i64> z(N);
  get_gauss(r, z.data(), N);
  for (int i = 0; i < N; i++) {
    if (std::abs(z[i]) >= 8000) return false;
    b.z[i] = z[i];
  }
  return r.done();
}
