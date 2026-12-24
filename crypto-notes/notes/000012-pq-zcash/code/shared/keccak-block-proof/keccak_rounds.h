// keccak_rounds.h: step 5 on sliced states.
// A block holds 256 sites: 5 rows of 32 sets of 5 lanes. Set number s has bit 3 of the slot and bits 0 to 3 of the call.
// The eq rounds of one Keccak round take three passes over the blocks. The first gives five rounds from products of bits,
// the second gives three more, and the third folds each block into one node and steps the states back.
#pragma once
#include "rounds.h"
namespace block {
constexpr size_t ROW = 160, BLOCK = 800;
struct States { Big<V> v; std::vector<u64> id; std::vector<u32> sets; V* block(size_t i) const { return &v[BLOCK * i]; } };   // sets: how many are live

namespace first {
constexpr int NB = 12;   // blocks side by side
struct Pass {
  V (*acc)[5][16]; ByteMap m[NB][16]; V buffer[2][32][NB][5]; const V* next[NB];
  /// Lane x of four sets at a point of {0, 1, infinity}^2.
  template <int p, int q> static V value(const V (*a)[NB][5], int n, int x) {
    if (p < 2 && q < 2) return a[p + 2 * q][n][x];
    if (q < 2) return xor2(a[2 * q][n][x], a[2 * q + 1][n][x]);
    if (p < 2) return xor2(a[p][n][x], a[p + 2][n][x]);
    return xor2(xor3(a[0][n][x], a[1][n][x], a[2][n][x]), a[3][n][x]);
  }
  /// Adds lane x of chi at that point, or of its products alone off the cube.
  template <bool cube, int p, int q> void add(const V (*a)[NB][5], int x, V* o) {
    int y = (x + 1) % 5, z = (x + 2) % 5;
    auto at = [&](int n) { V b = value<p, q>(a, n, y), c = value<p, q>(a, n, z); return cube && p < 2 && q < 2 ? chi(value<p, q>(a, n, x), b, c) : _mm512_and_si512(b, c); };
#ifdef BLOCK_PORTABLE
    return weighAll<NB>(o, at, m[0]);
#endif
    V s[16]; UNROLL for (int c = 0; c < 16; c++) s[c] = o[c];
    UNROLL for (int n = 0; n < NB; n += 2) weigh(s, at(n), m[n], at(n + 1), m[n + 1]);
    UNROLL for (int c = 0; c < 16; c++) o[c] = s[c];
  }
  template <bool cube, int point = 0> void leaves(const V (*a)[NB][5], int g) {
    for (int n = 0; n < NB; n++) _mm_prefetch(next[n]++, _MM_HINT_T1);
    for (int x = 0; x < 5; x++) add<cube, point % 3, point / 3>(a, x, acc[g + point][x]);
    if constexpr (point < 8) leaves<cube, point + 1>(a, g);
  }
  /// a holds 2^k sets, and spare has room below it.
  template <int k, bool cube> void walk(const V (*a)[NB][5], V (*spare)[NB][5], int g) {
    if constexpr (k == 2) leaves<cube>(a, g);
    else {
      constexpr int h = 1 << (k - 1), step = k == 5 ? 81 : k == 4 ? 27 : k == 3 ? 9 : k == 2 ? 3 : 1;
      walk<k - 1, cube>(a, spare, g); walk<k - 1, cube>(a + h, spare, g + step);
      const V *lo = (const V*)a, *hi = (const V*)(a + h); V* to = (V*)spare;
      for (int i = 0; i < h * NB * 5; i++) to[i] = xor2(lo[i], hi[i]);
      walk<k - 1, false>(spare, spare + h, g + 2 * step);
    }
  }
};
}
/// The values on {0, 1, infinity}^5 of the sum over the other bits of eq times <u, chi>. weight is eq on the bits above the block.
inline Vec firstPass(const States& st, const Vec& u, const F* rho, const Vec& weight) {
  using namespace first; size_t n = st.id.size(); Big<ByteMap> m(16 * (n + NB)); Vec e = eqt(rho + 5, 1, 3), S(243);
  for (size_t i = 0; i < n; i++) { F w[8]; scale(w, e.data(), weight[st.id[i]], 8); matrices(w, &m[16 * i]); }
  Big<Pass> pass(1); Pass& P = pass[0]; Big<V> acc(243 * 80); P.acc = (V(*)[5][16])acc.p;
  for (int y = 0; y < 5; y++) {   // one row at a time, so that the sums stay in cache
    memset((void*)acc.p, 0, 243 * 80 * 64);
    for (size_t i = 0; i < n; i += NB) {
      memcpy(P.m, &m[16 * i], sizeof P.m);
      for (int b = 0; b < NB; b++) {
        const V* p = st.block(std::min(i + b, n - 1)) + ROW * y; P.next[b] = st.block(std::min(i + b + NB, n - 1)) + ROW * y;
        for (int s = 0; s < 32; s++) UNROLL for (int x = 0; x < 5; x++) P.buffer[0][s][b][x] = p[5 * s + x];
      }
      P.walk<5, true>(P.buffer[0], P.buffer[1], 0);
    }
    for (int g = 0; g < 243; g++) for (int x = 0; x < 5; x++) { F t[64]; unslice(P.acc[g][x], t); S[g] += dot(t, &u[Chi::at(x, y, 0)], 64); }
  }
  return S;
}
/// The weights of a row's terms: b1 = u0 t2 + u4 t0 + l1, b3 = u1 t2 + u2 t4 + l3, b4 = u3 t0 + l4, c = l0 t0 + l2 t2, where l_x = u_x + u_(x+3).
struct RowWeights { F4 u[5], l[5]; };
inline void others(const RowWeights& w, F4 t0, F4 t2, F4 t4, F4& b1, F4& b3, F4& b4, Sum4& c) {
  Sum4 s, t; s.add(w.u[0], t2); s.add(w.u[4], t0); t.add(w.u[1], t2); t.add(w.u[2], t4);
  b1 = add4(s.lanes(), w.l[1]); b3 = add4(t.lanes(), w.l[3]); b4 = add4(mul4(w.u[3], t0), w.l[4]); c.add(w.l[0], t0); c.add(w.l[2], t2);
}
template <class Fn> std::vector<RowWeights> rowWeights(const Vec& u, Fn z) {   // z(k, i): the bit in lane i of register k
  std::vector<RowWeights> w(80);
  for (int y = 0; y < 5; y++) for (int k = 0; k < 16; k++) for (int x = 0; x < 5; x++) {
    F a[4], b[4]; for (int i = 0; i < 4; i++) a[i] = u[Chi::at(x, y, z(k, i))], b[i] = a[i] + u[Chi::at(x + 3, y, z(k, i))];
    w[16 * y + k].u[x] = load4(a); w[16 * y + k].l[x] = load4(b);
  }
  return w;
}
#ifdef BLOCK_PORTABLE
#include "second_pass_portable.h"
#else
/// With the first five bits folded at y, the values on {0, 1, infinity}^3 for the next three.
/// The bits of eight sets are turned so that a group of eight bytes belongs to one bit of the lane. The weights u then go into the folding matrices.
namespace second {
constexpr int NB = 8;
struct Halves { V lo, hi, mid; };   // the low and high words of eight elements, and their sums
inline Halves operator+(const Halves& a, const Halves& b) { return {xor2(a.lo, b.lo), xor2(a.hi, b.hi), xor2(a.mid, b.mid)}; }
inline V both(V s, V a, V b) { return xor3(s, _mm512_clmulepi64_epi128(a, b, 0), _mm512_clmulepi64_epi128(a, b, 0x11)); }
inline void product(Halves& s, const Halves& a, const Halves& b) { s = {both(s.lo, a.lo, b.lo), both(s.hi, a.hi, b.hi), both(s.mid, a.mid, b.mid)}; }
/// From bytes of elements to out[t], plus a constant.
inline void split(V* a, Halves* out, V lo, V hi) {
  V b[16]; unsliceThree(a, b);
  UNROLL for (int i = 0; i < 4; i++) {
    V l0 = xor2(lo, _mm512_unpacklo_epi64(b[2 * i], b[8 + 2 * i])), h0 = xor2(hi, _mm512_unpacklo_epi64(b[2 * i + 1], b[9 + 2 * i]));
    V l1 = xor2(lo, _mm512_unpackhi_epi64(b[2 * i], b[8 + 2 * i])), h1 = xor2(hi, _mm512_unpackhi_epi64(b[2 * i + 1], b[9 + 2 * i]));
    out[2 * i] = {l0, h0, xor2(l0, h0)}; out[2 * i + 1] = {l1, h1, xor2(l1, h1)};
  }
}
inline void weighBy(V* s, const V* x, const V (*m)[16]) {
  UNROLL for (int n = 0; n < 4; n += 2) UNROLL for (int c = 0; c < 16; c++)
    s[c] = xor3(s[c], _mm512_gf2p8affine_epi64_epi8(x[n], m[n][c], 0), _mm512_gf2p8affine_epi64_epi8(x[n + 1], m[n + 1][c], 0));
}
inline void nine(const Halves* a, const Halves* b, Halves* s) {
  UNROLL for (int g = 0; g < 3; g++) {
    Halves a0 = g < 2 ? a[2 * g] : a[0] + a[2], a1 = g < 2 ? a[2 * g + 1] : a[1] + a[3], b0 = g < 2 ? b[2 * g] : b[0] + b[2], b1 = g < 2 ? b[2 * g + 1] : b[1] + b[3];
    product(s[3 * g], a0, b0); product(s[3 * g + 1], a1, b1); product(s[3 * g + 2], a0 + a1, b0 + b1);
  }
}
struct Piece { V m[7][4][16], lo[3], hi[3]; };   // for one row and eight bits
}
inline Vec secondPass(const States& st, const Vec& u, const F* y, const Vec& weight) {
  using namespace second; ByteMap m[4][16]; Vec e = eqt(y, 1, 5), S(27); for (int n = 0; n < 4; n++) matrices(&e[8 * n], m[n]);
  Big<Piece> piece(40); static const int lane[7] = {2, 0, 2, 4, 0, 0, 2}, shift[3] = {1, 3, 4};
  for (int row = 0; row < 5; row++) for (int z = 0; z < 64; z++) {
    Piece& p = piece[8 * row + z % 16 / 2]; int at = z / 16 * 2 + z % 2; auto U = [&](int x) { return u[Chi::at(x, row, z)]; };
    F c[7] = {U(0), U(4), U(1), U(2), U(3), U(0) + U(3), U(2) + U(0)};
    for (int k = 0; k < 7; k++) for (int n = 0; n < 4; n++) { F w[8]; u64 t[16]; scale(w, &e[8 * n], c[k], 8); matrices(w, t); for (int i = 0; i < 16; i++) p.m[k][n][i][at] = t[i]; }
    for (int q = 0; q < 3; q++) { F l = U(shift[q]) + U(shift[q] + 3); p.lo[q][at] = l.lo(); p.hi[q][at] = l.hi(); }
  }
  struct Work { V X[NB][8][5][4], linear[NB][16]; Halves sum[NB][27]; }; Big<Work> work(1); Work& W = work[0]; size_t count = st.id.size(); const V zero = _mm512_setzero_si512();
  for (size_t i = 0; i < count; i += NB) {
    int nb = std::min<size_t>(NB, count - i); memset((void*)W.linear, 0, sizeof W.linear + sizeof W.sum);
    for (int row = 0; row < 5; row++) {
      // X[j]: in group 2 L + h of eight bytes, byte t holds bit 16 L + 2 j + h of slot t, for eight sets
      for (int k = 0; k < nb; k++) for (int x = 0; x < 5; x++) for (int n = 0; n < 4; n++) {
        const V* p = st.block(i + k) + ROW * row + 40 * n + x; V a[8], b[8];
        UNROLL for (int s = 0; s < 4; s++) a[s] = _mm512_unpacklo_epi8(p[5 * (7 - 2 * s)], p[5 * (6 - 2 * s)]), a[4 + s] = _mm512_unpackhi_epi8(p[5 * (7 - 2 * s)], p[5 * (6 - 2 * s)]);
        UNROLL for (int s = 0; s < 4; s++) { int h = s / 2 * 4, j = s % 2; b[h + j] = _mm512_unpacklo_epi16(a[2 * s], a[2 * s + 1]), b[h + 2 + j] = _mm512_unpackhi_epi16(a[2 * s], a[2 * s + 1]); }
        UNROLL for (int s = 0; s < 4; s++)
          W.X[k][2 * s][x][n] = transposeBits(_mm512_unpacklo_epi32(b[2 * s], b[2 * s + 1])), W.X[k][2 * s + 1][x][n] = transposeBits(_mm512_unpackhi_epi32(b[2 * s], b[2 * s + 1]));
      }
      for (int j = 0; j < 8; j++) for (int k = 0; k < nb; k++) {
        const Piece& p = piece[8 * row + j]; const V (*X)[4] = W.X[k][j];
        const V* next = st.block(std::min(i + k + (row == 4 ? NB : 0), count - 1)) + ROW * ((row + 1) % 5) + 20 * j; UNROLL for (int c = 0; c < 20; c++) _mm_prefetch(next + c, _MM_HINT_T1);
        for (int q = 0; q < 3; q++) {
          Halves a[12], b[12]; V s[16]; UNROLL for (int c = 0; c < 16; c++) s[c] = zero;
          weigh(s, X[shift[q]][0], m[0], X[shift[q]][1], m[1]); weigh(s, X[shift[q]][2], m[2], X[shift[q]][3], m[3]); split(s, a, zero, zero);
          UNROLL for (int c = 0; c < 16; c++) s[c] = zero;
          weighBy(s, X[lane[2 * q]], p.m[2 * q]); if (q < 2) weighBy(s, X[lane[2 * q + 1]], p.m[2 * q + 1]);
          split(s, b, p.lo[q], p.hi[q]);
          UNROLL for (int t = 0; t < 4; t++) a[8 + t] = a[t] + a[4 + t], b[8 + t] = b[t] + b[4 + t];
          for (int g = 0; g < 3; g++) nine(a + 4 * g, b + 4 * g, W.sum[k] + 9 * g);
        }
        V s[16]; UNROLL for (int c = 0; c < 16; c++) s[c] = W.linear[k][c];
        weighBy(s, X[0], p.m[5]); weighBy(s, X[2], p.m[6]); UNROLL for (int c = 0; c < 16; c++) W.linear[k][c] = s[c];
      }
    }
    for (int k = 0; k < nb; k++) {
      F t[64], s[27]; unslice(W.linear[k], t); for (int j = 0; j < 64; j++) s[(j & 1) + 3 * (j >> 1 & 1) + 9 * (j >> 2 & 1)] += t[j];
      for (int g = 0; g < 27; g++) { Halves& h = W.sum[k][g]; S[g] += weight[st.id[i + k]] * (s[g] + Sum4{h.lo, xor3(h.lo, h.hi, h.mid), h.hi}.total()); }
    }
  }
  return S;
}
#endif
/// Folds each block at y into a node, and steps the states back from round r, if r > 0.
inline void thirdPass(States& st, const Vec& u, const F* y, Nodes& nodes, int r) {
  ByteMap m[32][16]; Vec e = eqt(y, 1, 5), f = eqt(y + 5, 1, 3);
  for (int s = 0; s < 32; s++) { F w[8]; scale(w, f.data(), e[s], 8); matrices(w, m[s]); }
  auto w = rowWeights(u, [](int k, int i) { return 4 * k + i; });
  for (int row = 0; row < 5; row++) for (int k = 0; k < 16; k++) for (int q = 0; q < 3; q++) store4(&nodes.idle[320 * q + 64 * row + 4 * k], w[16 * row + k].l[q ? q + 2 : 1]);
  for (size_t i = 0; i < st.id.size(); i++) {
    Sum4 c; F *a = nodes.a + 960 * i, *b = nodes.b + 960 * i; V* p = st.block(i); const V* next = st.block(std::min(i + 1, st.id.size() - 1));
    for (int row = 0; row < 5; row++) {
      F t[2][64], *to[5] = {t[0], a + 64 * row, t[1], a + 320 + 64 * row, a + 640 + 64 * row};
      for (int x = 0; x < 5; x++) {
        V s[16]; UNROLL for (int k = 0; k < 16; k++) s[k] = _mm512_setzero_si512();
#ifdef BLOCK_PORTABLE
        weighAll<32>(s, [&](int n) { return p[ROW * row + 5 * n + x]; }, m[0]);
#endif
        for (int n = 0; n < 32; n += 2) {
#ifndef BLOCK_PORTABLE
          weigh(s, p[ROW * row + 5 * n + x], m[n], p[ROW * row + 5 * n + 5 + x], m[n + 1]);
#endif
          _mm_prefetch(next + ROW * row + 32 * x + n, _MM_HINT_T1); _mm_prefetch(next + ROW * row + 32 * x + n + 1, _MM_HINT_T1);
        }
        unslice(s, to[x]);
      }
      for (int k = 0; k < 16; k++) {
        F4 b1, b3, b4; int j = 64 * row + 4 * k; others(w[16 * row + k], load4(t[0] + 4 * k), load4(t[1] + 4 * k), load4(a + 640 + j), b1, b3, b4, c);
        store4(b + j, b1); store4(b + 320 + j, b3); store4(b + 640 + j, b4);
      }
    }
    nodes.c[i] = c.total(); nodes.ready(i + 1);
    if (r) for (u32 s = 0; s < st.sets[i]; s++) undoRound(p + 5 * s, ROW, r);
  }
}
}
