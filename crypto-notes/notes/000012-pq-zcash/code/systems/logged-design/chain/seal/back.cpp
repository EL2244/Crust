// back.cpp: steps 0 (from the root on), 4 and 5 of the block proof: the table, the stages, the switch and the levels.
#include "stages_prove.h"
namespace seal {
namespace {
/// An F2-linear map on eight elements at once. Turn s of the input meets the matrices m[s].
struct Map8 {
  V m[8][4];
  Map8() {}
  explicit Map8(const F* images) {
    u64 t[16][16];
    for (int b = 0; b < 16; b++) sumMatrices(images + 8 * b, t[b]);
    for (int s = 0; s < 8; s++) for (int i = 0; i < 4; i++) for (int q = 0; q < 8; q++) ((u64*)&m[s][i])[q] = t[8 * (i >> 1) + (q + s) % 8][8 * (i & 1) + q];
  }
  struct Input { V l[8], h[8]; };
  static void turns(E8 a, Input& x) {
    V l = swapBytes(a.l), h = swapBytes(a.h), i = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
    for (int s = 0; s < 8; s++, i = _mm512_add_epi64(i, _mm512_set1_epi64(1))) x.l[s] = _mm512_permutex2var_epi64(l, i, l), x.h[s] = _mm512_permutex2var_epi64(h, i, h);
  }
  E8 operator()(const Input& x) const {
    V l = _mm512_setzero_si512(), h = l;
    for (int s = 0; s < 8; s++) l = xor3(l, affine(x.l[s], m[s][0]), affine(x.h[s], m[s][2])), h = xor3(h, affine(x.l[s], m[s][1]), affine(x.h[s], m[s][3]));
    return {swapBytes(l), swapBytes(h)};
  }
};
/// The middle states of a group, as cell[n]: word h, in two halves, holds byte n of the sites 16 h + u.
void cellsOf(const Sites& S, size_t G, E8* cell) {
  V y[16][25];
  for (int u = 0; u < 16; u++) statesAt(&S.in[400 * G + 25 * u], 3, y[u], 0, nullptr);
  for (int i = 0; i < 25; i++) for (int b = 0; b < 2; b++) {
    V a[8]; for (int u = 0; u < 8; u++) a[u] = y[8 * b + u][i];
    transpose8(a); for (V& x : a) x = swapBytes(x);
    transpose8(a); for (int j = 0; j < 8; j++) (&cell[8 * i + j].l)[b] = a[j];
  }
}
Table firstTable(const Shape& E, const Sites& S, Code& code) {
  Layout Y(E); Table T(size_t(Y.B) * E.levels[0].k()); static const auto map = std::make_unique<Map8>(TF.data()); u32 nb = code.blocks();
  parallel(S.groups, [&](size_t G) {
    E8 cell[200]; cellsOf(S, G, cell); static thread_local F word[200][8], raw[200][8];
    for (int n = 0; n < 200; n++) { Map8::Input x; Map8::turns(cell[n], x); join((*map)(x), word[n]); join(cell[n], raw[n]); }
    const __m128i order = _mm_setr_epi8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    for (u32 h = 0; h < 8 && 8 * G + h < Y.runs; h++) Y.cells(8 * G + h, [&](u32 n, size_t I, u32 r) {
      T[Y.B * I + r] = word[n][h];
      __m128i x = _mm_shuffle_epi8(raw[n][h].v, order); u32* o = (u32*)&code.coef[nb * I + r / 16] + r % 16;
      o[0] = _mm_extract_epi32(x, 0); o[16] = _mm_extract_epi32(x, 1); o[32] = _mm_extract_epi32(x, 2); o[48] = _mm_extract_epi32(x, 3);
    });
  });
  return T;
}
/// The switch from the claim on bits, and the weights on the words of level 0.
Table firstWeights(Writer& w, const Shape& E, const Sites& S, const Front& a) {
  Layout Y(E); Vec U = a.UF, eu = eqt(a.r.data(), 1, 4), e = eqt(&a.r[4], 1, S.l - 4), Gs(25600), am(128 * 200), s(128);
  for (int i = 0; i < 1600; i++) U[i] += a.UB[i];
  // Gs[128 n + 8 u + b]: the sum over runs s of e_s times bit b of cell n at site 16 s + u
  size_t parts = std::min<size_t>(S.groups, threads), step = (S.groups + parts - 1) / parts; std::vector<Vec> part(parts);
  parallel(parts, [&](size_t t) {
    Big<V> acc(400 * 16), y(4 * 400); u64 m[4][16];
    for (size_t G = t * step, end = std::min(S.groups, G + step); G < end; G += 4) {
      int n = std::min<size_t>(4, end - G);
      for (int g = 0; g < n; g++) { sumMatrices(&e[8 * (G + g)], m[g]); for (int u = 0; u < 16; u++) statesAt(&S.in[400 * (G + g) + 25 * u], 3, &y[400 * g + 25 * u], 0, nullptr); }
      for (int i = 0; i < 400; i++) {
        V c[16]; std::copy(&acc[16 * i], &acc[16 * i] + 16, c);
        for (int g = 0; g < n; g++) { V x = sliceBits(y[400 * g + i]); for (int o = 0; o < 16; o++) c[o] = xor2(c[o], affine(x, m[g][o])); }
        std::copy(c, c + 16, &acc[16 * i]);
      }
    }
    part[t].resize(25600);
    for (int i = 0; i < 400; i++) for (int z = 0; z < 64; z++) { u8 b[16]; for (int o = 0; o < 16; o++) b[o] = ((u8*)&acc[16 * i + o])[z]; part[t][128 * (8 * (i % 25) + z / 8) + 8 * (i / 25) + z % 8] = F::load(b); }
  });
  for (auto& p : part) for (int i = 0; i < 25600; i++) Gs[i] += p[i];
  // Claim i is on the conjugate 128 - i. power[128 k + i] is that conjugate of x^k, and am[128 n + i] of the weight of cell n.
  static const Vec power = [] { Vec p(128 * 128); for (int k = 0; k < 128; k++) { F x = F::x(k); for (int i = 128; i--;) p[128 * k + i] = x = square(x); } return p; }();
  for (int i = 128; i--;) { F c[200]; squareAll(U); squareAll(eu); cellWeights(U.data(), eu.data(), c); for (int n = 0; n < 200; n++) am[128 * n + i] = c[n]; }
  std::vector<Vec> claims(200);
  parallel(200, [&](size_t n) {   // bit k of the sums gives a word, which x^k multiplies
    F word[128]; Vec& c = claims[n]; c.resize(128);
    for (int k = 0; k < 128; k++) { u8 b[16] = {}; for (int j = 0; j < 128; j++) b[j / 8] |= Gs[128 * n + j].bit(k) << j % 8; word[k] = tf(F::load(b)); }
    for (int i = 0; i < 128; i += 4) { Sum4 t; for (int k = 0; k < 128; k++) t.add(load4(&power[128 * k + i]), spread4(word[k])); store4(&c[i], mul4(t.lanes(), load4(&am[128 * n + i]))); }
  });
  for (auto& c : claims) for (int i = 0; i < 128; i++) s[i] += c[i];
  Vec sg = proveSwitch(w, 7, 1, s); Big<Map8> maps(200);
  parallel(200, [&](size_t n) { Vec c(128); F im[128]; for (int i = 0; i < 128; i++) c[i] = sg[i] * am[128 * n + i]; for (int k = 0; k < 128; k++) im[k] = dot(c.data(), &power[128 * k], 128); maps[n] = Map8(im); });
  Table W(size_t(Y.B) * E.levels[0].k());
  parallel((Y.runs + 7) / 8, [&](size_t G) {
    Map8::Input x; Map8::turns(split(&e[8 * G]), x); static thread_local F word[200][8];
    for (int n = 0; n < 200; n++) join(maps[n](x), word[n]);
    for (u32 h = 0; h < 8 && 8 * G + h < Y.runs; h++) Y.cells(8 * G + h, [&](u32 n, size_t I, u32 r) { W[Y.B * I + r] = word[n][h]; });
  });
  return W;
}
}
void proveBack(Writer& w, const Shape& E, const State* In, const std::function<Front(int)>& front) {
  CHEAT(cheat::start()); lap("start"); Sites S(In, E.J); Code code(E.levels[0], w, 1); Table T = firstTable(E, S, code); lap("table");
  proveLevels(w, E.levels, 0, std::move(T), code, [&] {
    lap("samples"); Front a = front(S.l); lap("front");
    { Big<E8> values(81 * (S.groups + 1)), rows(480 * (S.groups + 1));
      a = tower(a, [&](int d, bool second, const Vec& r, F, const Vec& U, const Vec& M, const Vec& Y) { return StageProver(S, d, second, U, M, Y).run(w, r, values, rows); }); }
    lap("stages"); Table W = firstWeights(w, E, S, a); lap("switch"); return W;
  });
}
void verifyBack(Reader& r, const Shape& E, const std::function<Front(int)>& front) { verifyLevels(r, E.levels, 0, [&] { return firstClaim(r, E, front); }); }
}
