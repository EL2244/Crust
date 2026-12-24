// row_algebra.h: what the prover and the verifier of protocol R share. Names follow notes/short-proofs/flat-block-proof.md.
#pragma once
#include "code.h"
#include "opening.h"
namespace block::row {
/// A level. An entry lists an inner one as w, nu, H, l, t, bits at points, bits at folds, tau', bits at the hand-down,
/// and the last as w, nu, H, l, t, bits at points, p, bits at zeta.
struct Level {
  u32 w, nu, H, n, t, gPoints, gFolds = 0, chis = 0, gZeta, p = 0; bool last;
  explicit Level(const std::vector<u32>& x) : w(x[0]), nu(x[1]), H(x[2]), n(x[3]), t(x[4]), gPoints(x[5]), last(x.size() == 8) {
    if (last) p = x[6], gZeta = x[7]; else gFolds = x[6], chis = x[7], gZeta = x[8];
  }
  size_t mu() const { return size_t(1) << nu; }
  size_t k() const { return size_t(H) << nu; }
  int R() const { return lg(w); }
  int vars() const { return R() + nu + lg(H); }
  size_t handed() const { return k() + 4 * mu() + E - 1; }   // N_1
  static constexpr int E = 9, G_SAMPLES = 10, G_GAMMA = 10;
};
inline std::vector<Level> levels(const Entry& e) { return {e.levels.begin(), e.levels.end()}; }

/// The samples of an inner level, from the coins of step 0. At level 0 they are coded: the two lowest bits of the index take x_p and x_p^2 + x_p.
struct Samples {
  int count, l; Vec z;
  static int number(const Level& L, bool coded) { return L.R() + 3 + 3 * coded; }
  static int coins(const Level& L, bool coded) { return number(L, coded) * (L.vars() - 2 * coded); }
  Samples() {}
  Samples(const Level& L, bool coded, const Vec& c) : count(number(L, coded)), l(L.vars()), z(count * l) {
    for (int p = 0, i = 0; p < count; p++) for (int b = 0; b < l; b++)
      z[p * l + b] = coded && b == L.R() ? om(p) : coded && b == L.R() + 1 ? om(p >> 1) : c[i++];
  }
  const F* at(int p) const { return &z[p * l]; }
};

/// a^(2^(-32 i)), i < 4
inline F unfrob32(F a, int i) { return i == 0 ? a : i == 1 ? frob96(a) : i == 2 ? frob64(a) : frob32(a); }
/// All a^(2^-i), i < 128.
inline Vec roots(F a) { Vec r(128); r[0] = a; for (int i = 127; i; i--) r[i] = a = square(a); return r; }
/// The weights of the claims s_i after the rounds of step 7 over GF(2^e), with the challenges x.
inline Vec switchWeights(const Vec& x, int e) {
  Vec r{1};
  for (int j = x.size(); j--;) {
    int step = e << (j + 1); Vec o(2 * r.size()); F y = x[j];
    for (size_t i = r.size(); i--;) { y = frob(y, step); o[2 * i] = r[i]; o[2 * i + 1] = r[i] * y; }   // x^(2^(-step i))
    r = o;
  }
  return r;
}
inline F sumRound(F v, const Vec& m, F x) { return m[0] + x * (v + m[1] + x * m[1]); }
inline std::vector<u32> points(const F* c, u32 t, u32 n) { std::vector<u32> q(t); for (u32 i = 0; i < t; i++) q[i] = (i % 2 ? c[i / 2].hi() : c[i / 2].lo()) % n; return q; }
inline F valueAt(const F* a, size_t n, F x) { return dot(a, Xt(x, 1, lg(n)).data(), n); }
inline F eqAt(const F* a, const F* b, int n) { F r = 1; for (int i = 0; i < n; i++) r *= a[i] + b[i] + 1; return r; }

/// Level 0. The address bits 0-4, 9 and 10 select the cell, bits 5-8 the row, and the others the coefficient.
inline u32 address(u32 row, u32 cell) { return (cell & 7) | (cell >> 5) << 3 | row << 5 | (cell >> 3 & 3) << 9; }
constexpr int CELL_BITS[7] = {0, 1, 2, 9, 10, 3, 4}, ROW_BIT = 5, LOW = 11;
/// Entry i is sum_j e*_j eq(point, j)^(2^-i) over the cells j.
inline Vec cellFactors(const Vec& point) {
  F x[7]; for (int b = 0; b < 7; b++) x[b] = point[CELL_BITS[b]];
  Vec e = eqt(x, 1, 7), r(128); r[0] = dot(DB.data(), e.data(), 128);
  for (int i = 127; i; i--) { for (int j = 0; j < 128; j += 4) { F4 a = load4(&e[j]); store4(&e[j], reduce4(_mm512_clmulepi64_epi128(a, a, 0), _mm512_clmulepi64_epi128(a, a, 0x11))); } r[i] = dot(DB.data(), e.data(), 128); }
  return r;
}
/// Entry i is c_i times the product over b < n of 1 + y_b + x_b^(2^-i).
inline Vec timesEq(Vec c, const F* x, const F* y, int n) { for (int b = 0; b < n; b++) { Vec r = roots(x[b]); for (int i = 0; i < 128; i++) c[i] *= r[i] + y[b] + 1; } return c; }
/// The images of x^c under z -> sum_i c_i z^(2^-i).
inline Vec linearized(const Vec& c) {
  static const Vec table = [] { Vec t; for (int j = 0; j < 128; j++) { Vec r = roots(F::x(j)); t.insert(t.end(), r.begin(), r.end()); } return t; }();
  Vec o(128); for (int j = 0; j < 128; j++) o[j] = dot(&table[128 * j], c.data(), 128);
  return o;
}

/// The words of a column as code.h packs it: cell b of row r is element 4 r + b.
inline Vec words(const u8* column, u32 w) {
  Vec o(w);
  for (u32 r = 0; r < w; r++) {
    u32 G = groupWidth(4 * w) / 4, g = r / G, e = 4 * std::min(G, w - G * g); const u8* p = column + 16 * G * g + 4 * (r % G); u32 x[4];
    for (int t = 0; t < 4; t++) memcpy(x + t, p + e * t, 4);
    o[r] = tf(_mm_shuffle_epi8(_mm_loadu_si128((__m128i*)x), _mm_setr_epi8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15)));
  }
  return o;
}

/// The multiplier of step 8b; zz holds zeta and the coefficients of Z.
struct Multiplier {
  int nu; Vec zz; F z1, z2, z3, c;
  Multiplier() {}
  Multiplier(int nu, const Vec& zz) : nu(nu), zz(zz), z1(frob32(zz[0])), z2(frob64(zz[0])), z3(frob96(zz[0])), c(inverse((zz[0] + z1) * (zz[0] + z2) * (zz[0] + z3))) {}
  F operator()(F x) const { F s = sb(x, nu); return (s + z1) * (s + z2) * (s + z3) * (c + (s + zz[0]) * valueAt(&zz[1], Level::E, x)); }
};

/// One term of the weights that step 8c puts on the words of a level: the product of q_b over the set bits of the word's number and of p_b
/// over the others, times the factor c_i in the claim s_i of step 7.
struct WordTerm { Vec p, q; F c[4]; F factor(const Vec& sg) const { return dot(c, sg.data(), 4); } };
/// The terms for the equations at zeta, at the chi_j and at the points; coins are those of step 8c.
inline std::vector<WordTerm> wordTerms(const Level& L, const Vec& y, F zeta, const F* chi, const Vec& coins, const std::vector<u32>& pts) {
  int bits = lg(L.handed()); std::vector<WordTerm> o;
  auto add = [&](F c, F x, int f, bool inB) {   // c eq(y, i mod 2^f) X_(i div 2^f)(x) weighs cell i
    Vec p(bits), q(bits);
    for (int b = 0; b < bits; b++) if (b < f) p[b] = y[b] + 1, q[b] = y[b]; else p[b] = 1, q[b] = x, x = square(x) + x;
    for (int i = 0; i < 4; i++) {
      if (!inB || !i) { o.push_back({Vec(bits - 2), Vec(bits - 2), {}}); for (int b = 2; b < bits; b++) o.back().p[b - 2] = b < f ? unfrob32(p[b], i) : 1, o.back().q[b - 2] = unfrob32(q[b], i); }
      F a[2] = {unfrob32(p[0], i), unfrob32(p[1], i)}, d[2] = {unfrob32(q[0], i), unfrob32(q[1], i)};
      o.back().c[i] = unfrob32(c, i) * dot(THS.data(), tens(a, d, 1, 2).data(), 4);
    }
  };
  add(1, zeta, L.nu, false);
  for (u32 j = 0; j < L.chis; j++) add(coins[L.t + (L.t + 1) / 2 + j], chi[j], 0, false);
  for (u32 i = 0; i < L.t; i++) add(coins[i], om(pts[i]), 0, true);
  return o;
}
inline int pointCoins(const Level& L) { return L.t + (L.t + 1) / 2 + L.chis; }

/// The product of two polynomials of degree below 2^n, on the basis X_j.
inline Vec product(const F* a, const F* b, int n) {
  if (!n) return {a[0] * b[0], 0};
  size_t h = size_t(1) << (n - 1); Vec sa(h), sb(h), o(4 * h);
  for (size_t i = 0; i < h; i++) sa[i] = a[i] + a[h + i], sb[i] = b[i] + b[h + i];
  Vec A = product(a, b, n - 1), C = product(a + h, b + h, n - 1), M = product(sa.data(), sb.data(), n - 1);
  for (size_t i = 0; i < 2 * h; i++) M[i] += A[i];
  for (size_t i = 0; i < h; i++) o[i] = A[i], o[h + i] = A[h + i] + M[i] + M[h + i], o[2 * h + i] = M[h + i] + C[i], o[3 * h + i] = C[h + i];
  return o;
}
/// The right side of the last level's test.
class LastTest {
  const Level& L; Vec xi, gamma, eY, rem, powers; F zeta; const Vec& values; size_t w4;
 public:
  /// samples holds the xi_i and then the alpha_i; gamma holds the gamma_i and then the polynomial.
  LastTest(const Level& L, const Vec& samples, const Vec& values, const Vec& gamma, const Vec& remainder, const Vec& eY, F zeta)
      : L(L), xi(samples), gamma(gamma), eY(eY), rem(L.mu()), zeta(zeta), values(values), w4((L.w + 3) & ~3u) {
    Vec pr = product(&gamma[L.p], remainder.data(), L.nu);
    for (size_t i = 0; i < L.mu(); i++) rem[i] = pr[i] + zeta * pr[L.mu() + i];
    powers.resize(L.p * w4);
    for (u32 i = 0; i < L.p; i++) { F a = 1; for (u32 r = 0; r < L.w; r++) powers[i * w4 + r] = a, a *= samples[L.p + i]; }
  }
  F operator()(F x, const F* U) const {
    Vec d(L.p + 1), c(w4), xt = Xt(x, 1, L.nu);
    for (u32 i = 0; i < L.p; i++) d[i] = x + xi[i];
    d[L.p] = sb(x, L.nu) + zeta; d = inverses(d);
    for (u32 i = 0; i < L.p; i++) d[i] *= gamma[i];
    for (size_t r = 0; r < w4; r += 4) { Sum4 s; for (u32 i = 0; i < L.p; i++) s.add(spread4(d[i]), load4(&powers[i * w4 + r])); store4(&c[r], s.lanes()); }
    return trB(dot(c.data(), U, L.w) + dot(d.data(), values.data(), L.p) +
               (dot(&gamma[L.p], xt.data(), L.mu()) * dot(eY.data(), U, L.w) + dot(rem.data(), xt.data(), L.mu())) * d[L.p]);
  }
};
}
