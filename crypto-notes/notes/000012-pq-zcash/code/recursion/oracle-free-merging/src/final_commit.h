// final_commit.h: the commitment of the final proof: rows over B in lanes of 64, columns at all points of B, and their tree.
#pragma once
#include "final_layers.h"

struct FinalSet { int J, k, mu, r, t, b_zeta;
  int l() const { return 32 - __builtin_clz(J - 1); }
  int kp() const { return k / 64; }
  int bands() const { return (J / 16 + kp() - 1) / kp(); }      // the values of R
  int rows() const { return 25 * bands(); }
  int blocks() const { return (rows() + 63) / 64; }
  int lg_mu() const { return __builtin_ctz(mu); }
  int H() const { return k / mu; }
  int span() const { return 32 - __builtin_clz(k + std::max(r, 7 * mu) - 1); }      // log of a number of points that fixes g_0, g_1, g_2
  int height(int i) const { int node = t + i; return 16 - (31 - __builtin_clz(node)); }      // subtree i is heap node t + i
};
static const FinalSet FINAL_SETS[] = {{896, 448, 16, 197, 16, 0}, {1536, 768, 32, 290, 18, 1}, {1792, 896, 32, 298, 19, 1}, {3120, 960, 32, 337, 19, 1}, {6240, 1664, 32, 481, 22, 2}, {10240, 1984, 64, 561, 23, 2}};
constexpr int LABEL = 31, POINTS = 1 << 16;
typedef std::array<u8, 32> TreeLabel;      // 31 bytes and a zero

// A column is sent as the low bytes and then the high bytes of each block of up to 64 rows
inline void column_bytes(const FinalSet& S, const V* pairs, long stride, u8* o) {
  for (int b = 0; b < S.blocks(); b++) { int n = std::min(64, S.rows() - 64 * b); u64 m = ~0ULL >> (64 - n); _mm512_mask_storeu_epi8(o, m, pairs[b * stride]); _mm512_mask_storeu_epi8(o + n, m, pairs[b * stride + 1]); o += 2 * n; }
}
inline void column_pairs(const FinalSet& S, const u8* c, V* pairs) {
  for (int b = 0; b < S.blocks(); b++) { int n = std::min(64, S.rows() - 64 * b); u64 m = ~0ULL >> (64 - n); pairs[2 * b] = _mm512_maskz_loadu_epi8(m, c); pairs[2 * b + 1] = _mm512_maskz_loadu_epi8(m, c + n); c += 2 * n; }
}
inline TreeLabel cut(Head h) { TreeLabel o; memcpy(o.data(), h.b, 32); o[LABEL] = 0; return o; }
inline TreeLabel column_label(const FinalSet& S, int x, const u8* c) { return cut(G_COLUMN.head(Query().put(c, 2 * S.rows()).num(x, 2).b.data(), 2 * S.rows() + 2)); }
inline TreeLabel inner_label(int node, const u8* l, const u8* r) { return cut(G_INNER.head(Query().put(l, LABEL).put(r, LABEL).num(node, 2).b.data(), 64)); }
// Keyed BLAKE3 of sixteen inputs of n bytes (n <= 2048, zero filled to a block) that lie stride bytes apart
inline void hash16(const Blake& G, const u8* s, size_t stride, int n, TreeLabel* out) {
  V key[8], cv[16], m[16], t[16] = {}; for (int i = 0; i < 8; i++) key[i] = _mm512_set1_epi32(G.key[i]);
  for (int c = 0; 1024 * c < n; c++) { V* h = cv + 8 * c; memcpy(h, key, sizeof key); int len = std::min(1024, n - 1024 * c);
    for (int o = 0; o < len; o += 64) { bool last = o + 64 >= len; b3t16(s + 1024 * c + o, stride, m);
      b3c16(h, m, _mm512_set1_epi32(c), last ? len - o : 64, B3K | (o ? 0 : B3S) | (last ? B3E | (n <= 1024 ? B3R : 0) : 0), h, 0); } }
  if (n > 1024) b3c16(key, cv, ZV, 64, B3K | B3P | B3R, cv, 0);
  cv[7] = _mm512_and_si512(cv[7], _mm512_set1_epi32(0xffffff)); b3t16((u8*)cv, 64, t);
  for (int i = 0; i < 16; i++) _mm256_storeu_si256((__m256i*)(out + i), _mm512_castsi512_si256(t[i]));
}
// The values at x of polynomials with n coefficients (pairs, stride apart)
inline void value_at(const V* c, int n, const BM* X, V* o) { V l = ZV, h = ZV; for (int i = 0; i < n; i++) bma(c[2 * i], c[2 * i + 1], X[i], l, h); o[0] = l; o[1] = h; }
inline void basis_at(int x, int n, BM* X) { static thread_local u16 t[4096]; x_basis_b(x, n, t); for (int i = 0; i < n; i++) X[i] = bm(t[i]); }
// The sum over all rows of the products of two columns
inline u16 column_dot(const V* a, const V* b, int blocks) { V s[16] = {};
  for (int i = 0; i < 2 * blocks; i += 2) { V hh = gm(a[i + 1], b[i + 1]); s[0] = vx3(s[0], gm(a[i], b[i]), hh); s[1] = vx3(s[1], vx(gm(a[i], b[i + 1]), gm(a[i + 1], b[i])), gm(hh, VB0)); }
  alignas(64) u64 t[2][8]; VS(t[0], s[0]); VS(t[1], s[1]); u16 o = 0;
  for (int h = 0; h < 2; h++) { u64 x = 0; for (u64 y : t[h]) x ^= y; x ^= x >> 32; x ^= x >> 16; x ^= x >> 8; o |= (x & 255) << 8 * h; }
  return o; }

struct Commitment {
  const FinalSet* S; V *rows = alloc<V>(9 * 4096), *head = alloc<V>(9 * 8192), *work = alloc<V>(9 * 4096); TreeLabel* tree = alloc<TreeLabel>(2 * POINTS);
  // rows[4096 b + 2 i]: coefficient i of block b; head[8192 b + 2 x]: the values at the first 2^span points
  Head commit(const FinalSet& set) {
    S = &set; int m = 31 - __builtin_clz(S->k), n = 1 << m, bytes = 2 * S->rows() + 2, stride = (bytes + 63) & ~63; u8* stage = alloc<u8>(16 * stride + 64);
    for (int base = 0; base < POINTS; base += n) {
      for (int b = 0; b < S->blocks(); b++) { V* w = work + 4096 * b; gnt(rows + 4096 * b, S->k, m, w, base);
        if (base >> S->span() == 0) memcpy(head + 8192 * b + 2 * base, w, 128 * n); }
      for (int x = 0; x < n; x += 16) { for (int i = 0; i < 16; i++) { u16 p = base + x + i; column_bytes(*S, work + 2 * (x + i), 4096, stage + i * stride); memcpy(stage + i * stride + bytes - 2, &p, 2); }
        hash16(G_COLUMN, stage, stride, bytes, tree + POINTS + base + x); } }
    free(stage);
    for (int node = POINTS - 16; node >= 16; node -= 16) { alignas(64) u8 s[16][64];
      for (int i = 0; i < 16; i++) { u16 q = node + i; memcpy(s[i], &tree[2 * q], 32); memcpy(s[i] + LABEL, &tree[2 * q + 1], 32); memcpy(s[i] + 62, &q, 2); }
      hash16(G_INNER, s[0], 64, 64, tree + node); }
    return cap(*S, tree + S->t);
  }
  static Head cap(const FinalSet& S, const TreeLabel* l) { Query w; for (int i = 0; i < S.t; i++) w.put(&l[i], LABEL); return G_CAP.head(w.b.data(), w.b.size()); }
  // The coefficients of sum_F z_F F, where z holds nz coefficients for each block, at z + stride b
  void combine(const V* z, long stride, int nz, u16* g) {
    int m = S->span(), n = 1 << m; static thread_local V* t = alloc<V>(9 * 8192);
    for (int b = 0; b < S->blocks(); b++) { V* w = t + 8192 * b; memcpy(w, z + stride * b, 128 * nz); memset(w + 2 * nz, 0, 128 * (n - nz)); transform_any(w, m, 0, false); }
    for (int x = 0; x < n; x++) { V a[18], c[18]; for (int b = 0; b < S->blocks(); b++) for (int h = 0; h < 2; h++) a[2 * b + h] = t[8192 * b + 2 * x + h], c[2 * b + h] = head[8192 * b + 2 * x + h];
      g[x] = column_dot(a, c, S->blocks()); }
    bi(g, m);
  }
  void open(int x, Bytes& out) { static thread_local BM X[2048]; basis_at(x, S->k, X); V c[18]; u8 s[1152];
    for (int b = 0; b < S->blocks(); b++) value_at(rows + 4096 * b, S->k, X, c + 2 * b);
    column_bytes(*S, c, 2, s); out.insert(out.end(), s, s + 2 * S->rows());
    for (int node = POINTS + x; node >= 2 * S->t; node >>= 1) out.insert(out.end(), tree[node ^ 1].data(), tree[node ^ 1].data() + LABEL);
  }
};
