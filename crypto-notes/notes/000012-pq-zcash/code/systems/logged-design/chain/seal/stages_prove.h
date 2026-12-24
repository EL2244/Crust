// stages_prove.h: the prover of the eight stages (stageP and towerP in CloserSwitch.lean).
// A stage is a sum over sites of a quadratic form in bits. A group is 128 sites, site 16 h + u in lane h of vector u.
//  Rounds 0-3 (over u): the form is evaluated on bits at the 81 points of {0, 1, infinity}^4, where infinity reads the difference.
//  Rounds 4-6 (over h): the rows folded so far are made in F from the bits, and multiplied at the 19 points of {0, 1, infinity}^3 off the cube.
//  Later rounds: one pair of rows a group is made from the bits, kept and folded. Each row's value is carried along, so only differences are multiplied.
#pragma once
#include "levels_prove.h"
#include "stages.h"
namespace seal {
/// Eight elements of F, low and high halves apart; sums of products, lane by lane and over all lanes.
struct E8 { V l, h; };
inline E8 operator+(E8 a, E8 b) { return {xor2(a.l, b.l), xor2(a.h, b.h)}; }
inline E8 split(const F* p) {
  V a = load4(p), b = load4(p + 4);
  return {_mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), b), _mm512_permutex2var_epi64(a, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), b)};
}
inline void join(E8 a, F* p) {
  store4(p, _mm512_permutex2var_epi64(a.l, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), a.h));
  store4(p + 4, _mm512_permutex2var_epi64(a.l, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), a.h));
}
inline E8 spread8(F a) { return {_mm512_set1_epi64(a.lo()), _mm512_set1_epi64(a.hi())}; }
#define SEAL_CL _mm512_clmulepi64_epi128
struct Sum8 {
  V l0 = _mm512_setzero_si512(), l1 = l0, h0 = l0, h1 = l0, m0 = l0, m1 = l0;
  void add(E8 a, E8 b) {
    V x = xor2(a.l, a.h), y = xor2(b.l, b.h);
    l0 = xor2(l0, SEAL_CL(a.l, b.l, 0)); l1 = xor2(l1, SEAL_CL(a.l, b.l, 0x11)); h0 = xor2(h0, SEAL_CL(a.h, b.h, 0)); h1 = xor2(h1, SEAL_CL(a.h, b.h, 0x11));
    m0 = xor2(m0, SEAL_CL(x, y, 0)); m1 = xor2(m1, SEAL_CL(x, y, 0x11));
  }
  E8 lanes() const {
    V a = xor3(m0, l0, h0), b = xor3(m1, l1, h1), w3 = _mm512_unpackhi_epi64(h0, h1);
    V w2 = xor3(xor3(_mm512_unpacklo_epi64(h0, h1), _mm512_unpackhi_epi64(a, b), _mm512_srli_epi64(w3, 63)), _mm512_srli_epi64(w3, 62), _mm512_srli_epi64(w3, 57));
    return {xor3(xor3(_mm512_unpacklo_epi64(l0, l1), w2, _mm512_slli_epi64(w2, 1)), _mm512_slli_epi64(w2, 2), _mm512_slli_epi64(w2, 7)),
      xor3(xor3(_mm512_unpackhi_epi64(l0, l1), _mm512_unpacklo_epi64(a, b), w3), xor2(_mm512_shldi_epi64(w3, w2, 1), _mm512_shldi_epi64(w3, w2, 2)), _mm512_shldi_epi64(w3, w2, 7))};
  }
};
inline E8 operator*(E8 a, E8 b) { Sum8 s; s.add(a, b); return s.lanes(); }
struct Dot8 {
  V l = _mm512_setzero_si512(), h = l, m = l;
  void add(E8 a, E8 b) {
    V x = xor2(a.l, a.h), y = xor2(b.l, b.h);
    l = xor3(l, SEAL_CL(a.l, b.l, 0), SEAL_CL(a.l, b.l, 0x11)); h = xor3(h, SEAL_CL(a.h, b.h, 0), SEAL_CL(a.h, b.h, 0x11)); m = xor3(m, SEAL_CL(x, y, 0), SEAL_CL(x, y, 0x11));
  }
  F total() const {
    auto all = [](V a) { F t[4]; store4(t, a); return t[0] + t[1] + t[2] + t[3]; };
    F a = all(l), b = all(h), c = all(m) + a + b;
    return reduce(_mm_xor_si128(a.v, _mm_slli_si128(c.v, 8)), _mm_xor_si128(b.v, _mm_srli_si128(c.v, 8)));
  }
};
/// Byte i of word j goes to byte j of word i.
inline V swapBytes(V a) { return _mm512_permutexvar_epi8(_mm512_setr_epi64(0x3830282018100800, 0x3931292119110901, 0x3a322a221a120a02, 0x3b332b231b130b03, 0x3c342c241c140c04,
  0x3d352d251d150d05, 0x3e362e261e160e06, 0x3f372f271f170f07), a); }
#ifndef __AVX512VBMI2__
// exchanges the bits under mask with those s places higher
inline Lanes exchange(Lanes word, uint64_t mask, int s) { Lanes d = (word >> s ^ word) & mask; return word ^ d ^ d << s; }
inline V sliceBits(V a) {
  return (V)exchange(exchange(exchange((Lanes)swapBytes(a), 0x00aa00aa00aa00aa, 7), 0x0000cccc0000cccc, 14), 0xf0f0f0f0, 28);
}
#else
inline V sliceBits(V a) { return affine(_mm512_set1_epi64(0x8040201008040201), _mm512_permutexvar_epi8(_mm512_setr_epi64(0x0008101820283038, 0x0109111921293139, 0x020a121a222a323a,
  0x030b131b232b333b, 0x040c141c242c343c, 0x050d151d252d353d, 0x060e161e262e363e, 0x070f171f272f373f), a)); }
#endif
/// The 16 matrices that send a byte to the sum of c_k over its bits k, one for each byte of the sum.
inline void sumMatrices(const F* c, u64* m) {
  E8 x = split(c); V id = _mm512_set1_epi64(0x0102040810204080);   // word o holds byte o of the eight elements; its transpose, rows reversed, is the matrix
  auto make = [&](V a) { return affine(id, _mm512_permutexvar_epi8(_mm512_setr_epi64(0x0008101820283038, 0x0109111921293139, 0x020a121a222a323a, 0x030b131b232b333b,
    0x040c141c242c343c, 0x050d151d252d353d, 0x060e161e262e363e, 0x070f171f272f373f), a)); };
  _mm512_storeu_si512(m, make(x.l)); _mm512_storeu_si512(m + 8, make(x.h));
}
inline void lin8(const V* a, V* b) {
  V c[5], d[5];
  #pragma GCC unroll 5
  for (int x = 0; x < 5; x++) c[x] = xor3(xor3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
  #pragma GCC unroll 5
  for (int x = 0; x < 5; x++) d[x] = _mm512_rol_epi64(c[x], 1);
  #pragma GCC unroll 25
  for (int j = 0; j < 25; j++) { int x = (j % 5 + 3 * (j / 5)) % 5, i = x + 5 * (j % 5); b[j] = _mm512_rolv_epi64(xor3(a[i], c[(x + 4) % 5], d[(x + 1) % 5]), _mm512_set1_epi64(RO[i])); }
}
inline void chi8(const V* b, V* a) {
  #pragma GCC unroll 25
  for (int j = 0; j < 25; j++) a[j] = _mm512_ternarylogic_epi64(b[j], b[j / 5 * 5 + (j + 1) % 5], b[j / 5 * 5 + (j + 2) % 5], 0xd2);
}
/// From the inputs: y, the state after chi of round ry, and x = L of the state before round rx > ry (if x is given).
inline void statesAt(const V* in, int ry, V* y, int rx, V* x) {
  V a[25], b[25]; std::copy(in, in + 25, a);
  for (int r = 0; r < (x ? rx : ry + 1); r++) { lin8(a, b); chi8(b, a); if (r == ry) std::copy(a, a + 25, y); a[0] = xor2(a[0], _mm512_set1_epi64(RC[r])); }
  if (x) lin8(a, x);
}
/// The calls, by group; the last group is idle.
struct Sites {
  int l; size_t groups; Big<V> in;
  Sites(const State* In, size_t J) : l(lg(J)), groups(count(In, J)), in(400 * (groups + 1)) {
    parallel(groups + 1, [&](size_t G) { for (size_t c = 0; c < 128; c++) {
      const State& s = G < groups && 128 * G + c < J ? In[128 * G + c] : IDLE;
      for (int i = 0; i < 25; i++) ((u64*)&in[400 * G + 25 * (c % 16) + i])[c / 16] = s[i]; } });
  }
  static size_t count(const State* In, size_t J) { while (J && In[J - 1] == IDLE) J--; return std::max<size_t>(1, (J + 127) / 128); }
};
/// A polynomial of degree 2 in each of n variables, by its values on {0, 1, infinity}^n; variable 0 is the lowest digit.
inline Vec gridRounds(Writer& w, Vec s, int n, const F* r, Vec& weights) {
  Vec xs; weights = {1};
  for (int i = 0; i < n; i++) {
    Vec e = eqt(r + i + 1, 1, n - 1 - i), m(2), u(3 * weights.size());
    for (size_t c = 0; c < e.size(); c++) { size_t g = 0; for (int b = n - 1 - i; b--;) g = 3 * g + (c >> b & 1); m[0] += e[c] * (s[3 * g] + s[3 * g + 1] + s[3 * g + 2]); m[1] += e[c] * s[3 * g + 2]; }
    w.send({iotaInv(m[0]), iotaInv(m[1])});
    F x = iota(w.round(6, 1)[0]), k[3] = {x + 1, x, x * x + x}; xs.push_back(x);
    for (size_t g = 0; 3 * g < s.size(); g++) s[g] = dot(k, &s[3 * g], 3);
    s.resize(s.size() / 3);
    for (int d = 0; d < 3; d++) for (size_t g = 0; g < weights.size(); g++) u[d * weights.size() + g] = weights[g] * k[d];
    weights = u;
  }
  return xs;
}
inline bool onCube(int g) { for (; g; g /= 3) if (g % 3 == 2) return false; return true; }
inline int cubeIndex(int g) { int c = 0; for (int b = 0; g; g /= 3, b++) c |= g % 3 << b; return c; }

class StageProver {
  struct Term { int slot, a, b; };   // term 5 y + i of each half has weight lane i of row y; lanes: x 0-24, y 25-49, n 50-74
  const Sites& S; const int d; const bool second; Term terms[50]; int left[30]; std::vector<int> used, bySlot[30];
  Big<V> mat; Big<E8> wts; Big<std::array<F, 256>> sums;   // the weights as matrices (lane, byte of the sum), as elements (lane, eighth), and summed over bytes
  void lanes(size_t G, int u, V* z) const {
    statesAt(&S.in[400 * G + 25 * u], 3 - d, z + 25, second ? 4 + 2 * d : 5 + 2 * d, z);
    if (second) return;
    chi8(z + 25, z + 50);
    for (int y = 0; y < 25; y += 5) z[54 + y] = _mm512_andnot_si512(z[28 + y], z[26 + y]);
  }
  /// On the cube the terms and the linear part join: lane i is what weight i multiplies.
  void whole(const V* z, V* o) const {
    chi8(z, o);
    for (int r = 0; r < 25; r += 5) {
      const V *y = z + 25 + r, *n = z + 50 + r; V* p = o + 25 + r; auto A = [](V a, V b) { return _mm512_and_si512(a, b); };
      if (!second) p[0] = xor3(xor2(A(y[4], n[4]), y[2]), n[0], n[2]), p[1] = xor3(A(y[2], n[3]), y[1], n[3]), p[2] = xor3(A(y[0], n[4]), n[2], n[4]),
        p[3] = xor3(A(y[4], n[0]), y[3], n[0]), p[4] = xor3(A(y[0], n[1]), y[4], n[1]);
      else { p[0] = xor3(A(y[1], y[2]), y[0], y[2]), p[1] = xor3(A(y[3], y[2]), y[1], y[3]), p[2] = xor3(A(y[3], y[4]), y[2], y[4]), p[3] = xor3(A(y[4], y[0]), y[0], y[3]),
        p[4] = _mm512_andnot_si512(y[3], y[1]); std::copy(y, y + 5, o + 50 + r); }
    }
  }
  static V gather(V* a) {   // word j of the result's lane h: the sum over words of a[j], byte h
    auto two = [](V x, V y) { return xor2(_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y)); };
    auto four = [](V x, V y) { return xor2(_mm512_shuffle_i64x2(x, y, 0x88), _mm512_shuffle_i64x2(x, y, 0xdd)); };
    return swapBytes(four(four(two(a[0], a[1]), two(a[2], a[3])), four(two(a[4], a[5]), two(a[6], a[7]))));
  }
  struct Scratch { V g[27][2][75], c[16][75]; u64 bits[75][16][8]; E8 a[27], b[27]; Dot8 s[27]; };
#ifdef __AVX512VBMI2__
  using Fold = V;
  static void folds(const Vec& e, V* m) { for (size_t i = 0; i < e.size() / 8; i++) sumMatrices(&e[8 * i], (u64*)(m + 2 * i)); }
  void grid(size_t G, Scratch& t, E8* out) const {
    V z[75], o[75]; int nw = second ? 75 : 50;
    for (int u = 0; u < 16; u++) {
      lanes(G, u, z); whole(z, o); int g = (u >> 1 & 1) + 3 * (u >> 2 & 1) + 9 * (u >> 3);
      for (int i : used) t.g[g][u & 1][i] = swapBytes(z[i]);
      for (int i = 0; i < nw; i++) t.c[u][i] = swapBytes(o[i]);
    }
    for (int g = 0; g < 27; g++) if (!onCube(g)) {
      int p = g / 9 == 2 ? 9 : g / 3 % 3 == 2 ? 3 : 1;
      for (int b = 0; b < 2; b++) for (int i : used) t.g[g][b][i] = xor2(t.g[g - p][b][i], t.g[g - 2 * p][b][i]);
    }
    for (int g = 0; g < 27; g++) for (int half = 0; half < 2; half++) {
      V a0[8] = {}, a1[8] = {}, a2[8] = {}; const V *p = t.g[g][0], *q = t.g[g][1], *c = onCube(g) ? t.c[2 * cubeIndex(g)] : nullptr;
      for (int i = 0; i < 50; i++) {
        V x0 = p[terms[i].a], x1 = q[terms[i].a], y0 = p[terms[i].b], y1 = q[terms[i].b];
        V p2 = _mm512_and_si512(xor2(x0, x1), xor2(y0, y1)), p0 = c ? c[i] : _mm512_and_si512(x0, y0), p1 = c ? c[75 + i] : _mm512_and_si512(x1, y1);
        #pragma GCC unroll 8
        for (int o = 0; o < 8; o++) { V m = mat[16 * i + 8 * half + o]; a0[o] = xor2(a0[o], affine(p0, m)); a1[o] = xor2(a1[o], affine(p1, m)); a2[o] = xor2(a2[o], affine(p2, m)); }
      }
      if (c) for (int i = 50; i < nw; i++) {
        #pragma GCC unroll 8
        for (int o = 0; o < 8; o++) { V m = mat[16 * i + 8 * half + o]; a0[o] = xor2(a0[o], affine(c[i], m)); a1[o] = xor2(a1[o], affine(c[75 + i], m)); }
      }
      (&out[3 * g].l)[half] = gather(a0); (&out[3 * g + 1].l)[half] = gather(a1); (&out[3 * g + 2].l)[half] = gather(a2);
    }
  }
  template <int n> static E8 folded(const u64 (*bits)[8], int j, const V* m) {
    V l = _mm512_setzero_si512(), h = l;
    #pragma GCC unroll 8
    for (int i = 0; i < n; i += 2) {
      V x = _mm512_set1_epi64(bits[i][j]), y = _mm512_set1_epi64(bits[i + 1][j]);
      l = xor3(l, affine(x, m[2 * i]), affine(y, m[2 * i + 2])); h = xor3(h, affine(x, m[2 * i + 1]), affine(y, m[2 * i + 3]));
    }
    return {swapBytes(l), swapBytes(h)};
  }
#else   // without GFNI the sums over bits are read from tables on bytes
  using Fold = std::array<F, 256>;
  static void folds(const Vec& e, Fold* m) { for (size_t i = 0; i < e.size() / 8; i++) for (int b = 0; b < 8; b++) for (int x = 0; x < 1 << b; x++) m[i][(1 << b) + x] = m[i][x] + e[8 * i + b]; }
  static E8 halves(const F* a) {
    E8 r; for (int i = 0; i < 2; i++) { __m256i x = _mm256_set_m128i(a[4 * i + 2].v, a[4 * i].v), y = _mm256_set_m128i(a[4 * i + 3].v, a[4 * i + 1].v);
      ((__m256i*)&r.l)[i] = _mm256_unpacklo_epi64(x, y); ((__m256i*)&r.h)[i] = _mm256_unpackhi_epi64(x, y); }
    return r;
  }
  void grid(size_t G, Scratch& t, E8* out) const {
    V z[75]; F s[81 * 8]; int nw = second ? 75 : 50;
    for (int u = 0; u < 16; u++) { lanes(G, u, z); whole(z, t.c[u]); for (int i : used) t.g[(u >> 1 & 1) + 3 * (u >> 2 & 1) + 9 * (u >> 3)][u & 1][i] = z[i]; }
    for (int g = 0; g < 27; g++) if (!onCube(g)) {
      int p = g / 9 == 2 ? 9 : g / 3 % 3 == 2 ? 3 : 1;
      for (int b = 0; b < 2; b++) for (int i : used) t.g[g][b][i] = xor2(t.g[g - p][b][i], t.g[g - 2 * p][b][i]);
    }
    for (int i = 0; i < nw; i++) for (int g = 0; g < 27; g++) {
      bool c = onCube(g); V p[3]; const Fold* m = &sums[8 * i];
      if (i < 50) { V x0 = t.g[g][0][terms[i].a], x1 = t.g[g][1][terms[i].a], y0 = t.g[g][0][terms[i].b], y1 = t.g[g][1][terms[i].b]; p[0] = x0 & y0; p[1] = x1 & y1; p[2] = (x0 ^ x1) & (y0 ^ y1); }
      if (c) p[0] = t.c[2 * cubeIndex(g)][i], p[1] = t.c[2 * cubeIndex(g) + 1][i];
      for (int k = 0; k < (i < 50 ? 24 : c ? 16 : 0); k++) { const u8* b = (const u8*)p + 8 * k; F a = s[24 * g + k]; for (int j = 0; j < 8; j++) a += m[j][b[j]]; s[24 * g + k] = a; }
    }
    for (int g = 0; g < 81; g++) out[g] = halves(s + 8 * g);
  }
  template <int n> static E8 folded(const u64 (*bits)[8], int j, const Fold* m) {
    F a[8]; for (int i = 0; i < n; i++) for (int k = 0; k < 8; k++) a[k] += m[i][((const u8*)&bits[i][j])[k]];
    return halves(a);
  }
#endif
  /// bits[lane][2 h + b][j]: byte i holds bit 8 j + i of the lane at the sites 16 h + 8 b .. 16 h + 8 b + 7
  void slice(size_t G, Scratch& t) const {
    for (int u = 0; u < 16; u++) lanes(G, u, t.c[u]);
    for (int i : used) for (int b = 0; b < 2; b++) {
      V a[8]; for (int u = 0; u < 8; u++) a[u] = t.c[8 * b + u][i];
      transpose8(a);
      for (int h = 0; h < 8; h++) _mm512_storeu_si512(t.bits[i][2 * h + b], sliceBits(a[h]));
    }
  }
  template <int n> E8 right(const Scratch& t, int s, int j, int o, const Fold* m) const { Sum8 b; for (int i : bySlot[s]) b.add(wts[8 * i + j], folded<n>(t.bits[terms[i].b] + o, j, m)); return b.lanes(); }
  void products(size_t G, Scratch& t, const Fold* m, F* out) const {
    slice(G, t);
    for (auto& s : t.s) s = Dot8();
    for (int s = 0; s < 30; s++) for (int j = 0; j < 8; j++) {
      #pragma GCC unroll 8
      for (int h = 0; h < 8; h++) { int g = (h & 1) + 3 * (h >> 1 & 1) + 9 * (h >> 2); t.a[g] = folded<2>(t.bits[left[s]] + 2 * h, j, m); t.b[g] = right<2>(t, s, j, 2 * h, m); }
      #pragma GCC unroll 27
      for (int g = 0; g < 27; g++) if (g / 9 == 2 || g / 3 % 3 == 2 || g % 3 == 2) {
        int p = g / 9 == 2 ? 9 : g / 3 % 3 == 2 ? 3 : 1;
        E8 a = t.a[g - p] + t.a[g - 2 * p], b = t.b[g - p] + t.b[g - 2 * p]; t.a[g] = a; t.b[g] = b; t.s[g].add(a, b);
      }
    }
    for (int g = 0; g < 27; g++) if (!onCube(g)) out[g] = t.s[g].total();
  }
  template <class Fn> void groups(Fn f) const {
    size_t n = S.groups + 1, step = n > 64u * threads ? 8 : 1;
    parallel((n + step - 1) / step, [&](size_t j) { static thread_local auto t = std::make_unique<Scratch>(); for (size_t G = j * step; G < std::min(n, j * step + step); G++) f(G, *t); });
  }
 public:
  StageProver(const Sites& S, int d, bool second, const Vec& U, const Vec& M, const Vec& Y) : S(S), d(d), second(second), mat(16 * 75), wts(8 * 50), sums(UNITS > 1 ? 8 * 75 : 0) {
    static const Term x[5] = {{1, 2, 1}, {1, 2, 3}, {2, 4, 3}, {0, 0, 4}, {0, 0, 1}}, first[5] = {{2, 29, 54}, {1, 27, 53}, {0, 25, 54}, {2, 29, 50}, {0, 25, 51}},
      then[5] = {{0, 26, 27}, {1, 28, 27}, {1, 28, 29}, {2, 29, 25}, {1, 28, 26}};
    for (int i = 0; i < 50; i++) {
      int y = i / 5 % 5; const Term* row = i < 25 ? x : second ? then : first; Term t = row[i % 5]; t = {t.slot + 3 * y + 15 * (i >= 25), t.a + 5 * y, t.b + 5 * y};
      terms[i] = t; left[t.slot] = t.a; bySlot[t.slot].push_back(i); used.push_back(t.a); used.push_back(t.b);
    }
    std::sort(used.begin(), used.end()); used.erase(std::unique(used.begin(), used.end()), used.end());
    for (int i = 0; i < 75; i++) for (int j = 0; j < 8; j++) {
      const F* c = &(i < 25 ? U : i < 50 ? M : Y)[64 * (i % 25) + 8 * j]; u64 m[16]; sumMatrices(c, m);
      for (int o = 0; o < 16; o++) ((u64*)&mat[16 * i + o])[j] = m[o];
      if (i < 50) wts[8 * i + j] = split(c);
      if (sums.n) for (int b = 0; b < 8; b++) for (int x = 0; x < 1 << b; x++) sums[8 * i + j][(1 << b) + x] = sums[8 * i + j][x] + c[b];
    }
  }
  Stage run(Writer& w, const Vec& r, Big<E8>& values, Big<E8>& rows) const {
    size_t n = S.groups; int l = S.l; Vec xs, k, s(81), e7 = eqt(&r[7], 1, l - 7), e4 = eqt(&r[4], 1, 3); F rest = 1;
    for (size_t G = 0; G < n; G++) rest += e7[G];
    e7.resize(n + 1); e7[n] = rest;   // the idle group stands for all the others
    auto more = [&](const Vec& x) { xs.insert(xs.end(), x.begin(), x.end()); };
    groups([&](size_t G, Scratch& t) { grid(G, t, &values[81 * G]); });
    lap(" grid");
    { size_t step = 64; std::vector<std::array<F, 81>> part(n / step + 1); E8 e = split(e4.data());
      parallel(part.size(), [&](size_t j) { Dot8 a[81]; for (size_t G = j * step; G < std::min(n + 1, j * step + step); G++) { E8 c = e * spread8(e7[G]); for (int g = 0; g < 81; g++) a[g].add(c, values[81 * G + g]); }
        for (int g = 0; g < 81; g++) part[j][g] = a[g].total(); });
      for (auto& p : part) for (int g = 0; g < 81; g++) s[g] += p[g]; }
    more(gridRounds(w, s, 4, &r[0], k));
    Vec next(27 * (n + 1)); static thread_local Fold table[32]; Fold* m = table; folds(eqt(xs.data(), 1, 4), m);
    groups([&](size_t G, Scratch& t) {
      Sum8 a; for (int g = 0; g < 81; g++) a.add(spread8(k[g]), values[81 * G + g]);
      F v[8]; join(a.lanes(), v); for (int h = 0; h < 8; h++) next[27 * G + (h & 1) + 3 * (h >> 1 & 1) + 9 * (h >> 2)] = v[h];
      products(G, t, m, &next[27 * G]);
    });
    lap(" products"); s.assign(27, 0);
    for (size_t G = 0; G <= n; G++) for (int g = 0; g < 27; g++) s[g] += e7[G] * next[27 * G + g];
    more(gridRounds(w, s, 3, &r[4], k));
    Vec T(n + 1); std::vector<E8*> row(n + 1); folds(eqt(xs.data(), 1, 7), m);
    groups([&](size_t G, Scratch& t) {
      T[G] = dot(k.data(), &next[27 * G], 27); E8* o = row[G] = &rows[480 * G]; slice(G, t);
      for (int s = 0; s < 30; s++) for (int j = 0; j < 8; j++) o[16 * s + 2 * j] = folded<16>(t.bits[left[s]], j, m), o[16 * s + 2 * j + 1] = right<16>(t, s, j, 0, m);
    });
    lap(" rows");
    auto cross = [](const E8* a, const E8* b) { Dot8 s; for (int i = 0; i < 480; i += 2) s.add(a[i] + b[i], a[i + 1] + b[i + 1]); return s.total(); };
    for (int i = 7; i < l; i++) {   // row[n] is the idle row
      size_t h = (n + 1) / 2; Vec e = eqt(&r[0] + i + 1, 1, l - 1 - i), q(h), msg(2);
      parallel(h, [&](size_t j) { q[j] = cross(row[2 * j], row[2 * j + 1]); });
      for (size_t j = 0; j < h; j++) msg[0] += e[j] * (T[2 * j] + T[2 * j + 1] + q[j]), msg[1] += e[j] * q[j];
      w.send({iotaInv(msg[0]), iotaInv(msg[1])});
      F x = iota(w.round(6, 1)[0]); xs.push_back(x);
      parallel(h, [&](size_t j) { E8 *a = row[2 * j], *b = row[2 * j + 1], c = spread8(x); for (int y = 0; y < 480; y++) a[y] = a[y] + c * (a[y] + b[y]); });
      for (size_t j = 0; j < h; j++) T[j] = T[2 * j] + x * (T[2 * j] + T[2 * j + 1] + q[j] + x * q[j]), row[j] = row[2 * j];
      T[h] = T[n]; row[h] = row[n]; n = h;
    }
    lap(" folds");
    Table A(2048), B(2048);
    for (int s = 0; s < 30; s++) for (int j = 0; j < 8; j++) { F a[8], b[8]; join(row[0][16 * s + 2 * j], a); join(row[0][16 * s + 2 * j + 1], b);
      for (int i = 0; i < 8; i++) A[32 * (8 * j + i) + s] = a[i], B[32 * (8 * j + i) + s] = b[i]; }
    F v = T[0]; B[30] = v + dot(A.p, B.p, 2048); A[30] = 1;
    Vec x = productRounds(w, 9, A, B, [](F a) { return iota(a); }, [](F a) { return iotaInv(a); }), b(A.p, A.p + 4), sent(4);
    for (int i = 0; i < 4; i++) sent[i] = iotaInv(b[i]);
    w.send(sent); Vec al = w.round(5, 4);
    for (F& a : al) a = iota(a);
    return Stage(xs, dot(A.p, B.p, 4), x, b, al);
  }
};
}
