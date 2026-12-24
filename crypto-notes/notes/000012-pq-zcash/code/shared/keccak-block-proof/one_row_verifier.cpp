// one_row_verifier.cpp: the verifier's side of protocol R.
#include <functional>
#include "row_algebra.h"
namespace block::row {
namespace {
/// A claim on the words of a level: the value, and its form on the weights eY(row) eq(y, I mod mu) h(I div mu).
struct WordClaim { F v; std::function<F(const Vec& Y, const Vec& y, const Vec& h)> form; };

class Verifier : public OpeningVerifier {
  Entry entry; std::vector<Level> L; size_t units; Samples samples; Vec values, slopes, lastCoins;

  /// Step 0, or step 1 of the last level.
  void step0(Reader& T, size_t j) {
    const Level& M = L[j]; T.root(j, lg(M.n));
    if (M.last) { lastCoins = T.round(M.G_SAMPLES, 2 * M.p, 0, M.p); values = T.words(M.p); return; }
    samples = Samples(M, j == 0, T.round(M.gFolds, Samples::coins(M, j == 0)));
    values = T.words(samples.count); slopes = T.words(samples.count);
  }
  Vec step7(Reader& T, int rounds, int e, F& v) {
    Vec x;
    for (int i = 0; i < rounds; i++) { F a = T.words(1)[0]; x.push_back(T.round(entry.grind(1), 1)[0]); v += frob(a, e << i) + x[i] * a; }
    return switchWeights(x, e);
  }
  Vec sums(Reader& T, int n, F& v) { Vec y; while (n--) { Vec m = T.words(2); y.push_back(T.round(entry.grind(2), 1)[0]); v = sumRound(v, m, y.back()); } return y; }

  WordClaim first(Reader& T, const Claim& c) {
    F v = c.v; Vec sg = step7(T, 7, 1, v);
    return {v, [=, this, &c](const Vec& Y, const Vec& y, const Vec& h) {
      const Vec& common = c.terms[0].point; int low = entry.a + entry.b + 6 - LOW, rest = L[0].nu - low;
      Vec k = cellFactors(common); for (int i = 0; i < 128; i++) k[i] *= sg[i];
      k = timesEq(k, &common[ROW_BIT], Y.data(), 4);
      Vec e = eqt(&y[low], 1, rest), Z(units); F s;
      for (size_t u = 0; u < units; u += e.size()) scale(&Z[u], e.data(), h[u >> rest], std::min(e.size(), units - u));
      for (auto& t : c.terms) {   // sum_u Z_u map(unit_u), with the Z_u sorted by the bytes of unit_u
        static thread_local F bucket[16][256]; memset((void*)bucket, 0, sizeof bucket);
        for (size_t u = 0; u < units; u++) { const u8* b = (const u8*)&t.unit[u]; if (!t.unit[u].zero()) for (int p = 0; p < 16; p++) bucket[p][b[p]] += Z[u]; }
        Vec bit(128);
        for (int p = 0; p < 16; p++) for (int b = 7; b >= 0; b--) for (int i = 0; i < 1 << b; i++) bit[8 * p + b] += bucket[p][(1 << b) + i], bucket[p][i] += bucket[p][(1 << b) + i];
        s += dot(bit.data(), linearized(timesEq(k, &t.point[LOW], y.data(), low)).data(), 128);
      }
      return s;
    }};
  }
  /// The form of one term on the first nw words.
  static F termForm(const WordTerm& t, size_t nw, const Level& M, const Vec& D, const Vec& y) {
    size_t full = nw >> M.nu, part = nw & (M.mu() - 1); int bits = t.p.size(); Vec below(M.nu + 1); below[0] = 1;
    for (u32 b = 0; b < M.nu; b++) below[b + 1] = below[b] * (t.p[b] + y[b] * (t.p[b] + t.q[b]));
    F some, prefix = 1;
    for (int b = M.nu; b--;) if (part >> b & 1) some += prefix * t.p[b] * (y[b] + 1) * below[b], prefix *= t.q[b] * y[b]; else prefix *= t.p[b] * (y[b] + 1);
    Vec hi = tens(&t.p[M.nu], &t.q[M.nu], 1, bits - M.nu);
    return dot(hi.data(), D.data(), full) * below[M.nu] + (part ? hi[full] * D[full] * some : F());
  }
  /// Steps 8a and 8b of level j, step 0 of the next level, then steps 8c and 7.
  WordClaim inner(Reader& T, size_t j, const WordClaim& c) {
    const Level &M = L[j], &N = L[j + 1]; F v = c.v; Vec Y, chi; int R = M.R();
    for (int i = 0; i < R; i++) {
      Vec m = T.words(2); if (i) slopes = T.words(samples.count);
      chi = i + 1 < R ? T.round(M.gFolds, 1) : T.round(M.gFolds, 1 + M.chis, 1, 1 + M.chis);
      Y.push_back(chi[0]); v = sumRound(v, m, chi[0]);
      for (int p = 0; p < samples.count; p++) values[p] += (chi[0] + samples.at(p)[i]) * slopes[p];
    }
    Vec atChi = T.words(4 * M.chis), wt = T.round(entry.grind(1), samples.count);
    v += dot(wt.data(), values.data(), samples.count);
    Vec y = sums(T, M.nu, v), h = T.words(M.H);
    v += c.form(Y, y, h);
    for (int p = 0; p < samples.count; p++) v += wt[p] * eqAt(samples.at(p) + R, y.data(), M.nu) * dot(eqt(samples.at(p) + R + M.nu, 1, lg(M.H)).data(), h.data(), M.H);
    need(v.zero());
    Multiplier lambda(M.nu, T.round(M.gZeta, 1 + M.E, 0, 1)); F zeta = lambda.zz[0];
    step0(T, j + 1);
    Vec coins = T.round(M.gPoints, pointCoins(M)), eY = eqt(Y.data(), 1, R); auto pts = points(&coins[M.t], M.t, M.n);
    auto cols = T.columns(j, j, 16 * M.w, M.n, pts);
    v = valueAt(h.data(), M.H, zeta);
    for (u32 s = 0; s < M.chis; s++) {
      F a, x = chi[1 + s];
      for (int i = 0; i < 4; i++, x = frob32(x)) a += unfrob32(lambda(x) * atChi[4 * s + i], i);
      v += coins[M.t + (M.t + 1) / 2 + s] * a;
    }
    for (u32 i = 0; i < M.t; i++) v += coins[i] * trB(lambda(om(pts[i])) * dot(eY.data(), words(cols[i], M.w).data(), M.w));
    Vec sg = step7(T, 2, 32, v); auto terms = wordTerms(M, y, zeta, &chi[1], coins, pts); size_t nw = M.handed() / 4;
    return {v, [=, &N](const Vec& Y, const Vec& y, const Vec& h) {
      Vec e = eqt(Y.data(), 1, N.R()), D(N.w * N.H + 1); F s;
      for (u32 r = 0; r < N.w; r++) scale(&D[r * N.H], h.data(), e[r], N.H);
      for (auto& t : terms) s += t.factor(sg) * termForm(t, nw, N, D, y);
      return s;
    }};
  }
  void last(Reader& T, size_t j, const WordClaim& c) {
    const Level& M = L[j]; F v = c.v;
    Vec Y = sums(T, M.R(), v), y = sums(T, M.nu, v), h = T.words(M.H);
    need(c.form(Y, y, h) == v);
    F zeta = T.round(M.gZeta, 1, 0, 1)[0]; Vec remainder = T.words(M.mu());
    need(dot(eqt(y.data(), 1, M.nu).data(), remainder.data(), M.mu()) == valueAt(h.data(), M.H, zeta));
    Vec gamma = T.round(M.G_GAMMA, M.p + M.mu()), packed = T.words(M.k() / 4, 4), g(M.k());
    for (size_t i = 0; i < M.k(); i++) g[i] = tf(u64(((const u32*)packed.data())[i]));
    auto pts = points(T.round(M.gPoints, (M.t + 1) / 2).data(), M.t, M.n); auto cols = T.columns(j, j, 16 * M.w, M.n, pts);
    LastTest test(M, lastCoins, values, gamma, remainder, eqt(Y.data(), 1, M.R()), zeta);
    for (u32 i = 0; i < M.t; i++) need(test(om(pts[i]), words(cols[i], M.w).data()) == valueAt(g.data(), M.k(), om(pts[i])));
  }
 public:
  Verifier(const Entry& e, size_t units) : entry(e), L(levels(e)), units(units) { need(units <= e.units); }
  void commit(Reader& T) override { step0(T, 0); }
  void open(Reader& T, const Claim& c) override {
    WordClaim w = first(T, c); size_t j = 0;
    for (; !L[j].last; j++) w = inner(T, j, w);
    last(T, j, w);
  }
};
}
}
std::unique_ptr<block::OpeningVerifier> block::oneRowVerifier(const Entry& e, size_t units) { return std::make_unique<row::Verifier>(e, units); }
