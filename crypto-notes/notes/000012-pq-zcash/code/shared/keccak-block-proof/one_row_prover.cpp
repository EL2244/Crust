// one_row_prover.cpp: the prover's side of protocol R.
#include "row_kernels.h"
namespace block::row {
namespace {
class Prover : public OpeningProver {
  Entry entry; std::vector<Level> L; Table table;
  std::unique_ptr<Code> code, below; Buffer planes, planesBelow;   // the commitment of this level and of the one before
  Vec phi;                             // above level 0: the words, row by row
  Samples samples; Vec rowValues;      // entry 16 p + r: row r, as folded so far, at sample p
  Vec lastCoins, lastValues;

  /// The values at the samples if asked, and the slopes in variable i.
  void sendSamples(Writer& T, int i, bool values) {
    int R = 4; Vec v, s;
    for (int p = 0; p < samples.count; p++) {
      Vec e = eqt(samples.at(p) + i + 1, 1, R - 1 - i); F a, d; const F* x = &rowValues[16 * p];
      for (size_t r = 0; r < e.size(); r++) a += e[r] * x[2 * r], d += e[r] * (x[2 * r] + x[2 * r + 1]);
      v.push_back(a + samples.at(p)[i] * d); s.push_back(d);
    }
    if (values) T.send(v);
    T.send(s);
  }
  /// Step 0 above level 0, or step 1 of the last level.
  void commitCells(Writer& T, size_t j, const std::vector<u32>& cells) {
    const Level& M = L[j]; size_t k = M.k(), G = groupWidth(4 * M.w) / 4, stride = 16 * G * ((M.w + G - 1) / G);
    below = std::move(code); planesBelow = std::move(planes); planes = Buffer(stride * k); phi.assign(chunks(M.w * k) + CHUNK, F());
    for (u32 r = 0; r < M.w; r++) for (size_t I = 0; I < k; I++) {
      F x = F::load(&cells[4 * (r * k + I)]); phi[r * k + I] = tf(x);
      u32 y[4]; _mm_storeu_si128((__m128i*)y, _mm_shuffle_epi8(x.v, _mm_setr_epi8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15)));
      for (int t = 0; t < 4; t++) memcpy(planes.p + stride * I + 16 * G * (r / G) + 4 * G * t + 4 * (r % G), y + t, 4);
    }
    code = std::make_unique<Code>(j, planes.p, 4 * M.w, k, M.n); T.root(code->commit(T), j, lg(M.n));
    if (M.last) {
      lastCoins = T.round(M.G_SAMPLES, 2 * M.p, 0, M.p); lastValues.assign(M.p, F());
      for (u32 i = 0; i < M.p; i++) { Vec x = Xt(lastCoins[i], 1, lg(k)); for (u32 r = M.w; r--;) lastValues[i] = lastValues[i] * lastCoins[M.p + i] + dot(x.data(), &phi[r * k], k); }
      T.send(lastValues); return;
    }
    samples = Samples(M, false, T.round(M.gFolds, Samples::coins(M, false))); rowValues.assign(16 * samples.count, F());
    std::vector<Tensor> ts; for (int p = 0; p < samples.count; p++) ts.push_back(Tensor::eq(samples.at(p) + 4, M.vars() - 4));
    for (u32 r = 0; r < M.w; r++) { Vec v = contract(&phi[r * k], k, ts); for (int p = 0; p < samples.count; p++) rowValues[16 * p + r] = v[p]; }
    sendSamples(T, 0, true);
  }
  /// Step 7 on the claims s; it gives their weights.
  Vec step7(Writer& T, Vec s, int e) {
    Vec x;
    for (int e1 = e; s.size() > 1; e1 *= 2) {
      size_t n = s.size() / 2; F v; for (size_t i = n; i--;) v = frob(v, 2 * e1) + s[2 * i + 1];
      T.send({v}); x.push_back(T.round(entry.grind(1), 1)[0]);
      F y = x.back(); Vec o(n); for (size_t i = n; i--;) { y = frob(y, 2 * e1); o[i] = s[2 * i] + y * s[2 * i + 1]; }
      s = o;
    }
    return switchWeights(x, e);
  }
  /// The rounds on the rows. Entry (r, r') of the matrix is the inner product of the weights of row r with row r'. The last round's coins go to chi.
  Vec folds(Writer& T, const Level& M, Vec m, Vec& chi) {
    int R = M.R(); size_t S = size_t(1) << R; Vec Y;
    for (int i = 0; i < R; i++) {
      size_t n = S >> i; F h0, h2;
      for (size_t a = 0; a < n; a += 2) h0 += m[a * S + a], h2 += m[a * S + a] + m[a * S + a + 1] + m[(a + 1) * S + a] + m[(a + 1) * S + a + 1];
      T.send({h0, h2});
      if (M.last) chi = T.round(entry.grind(2), 1);
      else { if (i) sendSamples(T, i, false); chi = i + 1 < R ? T.round(M.gFolds, 1) : T.round(M.gFolds, 1 + M.chis, 1, 1 + M.chis); }
      F y = chi[0]; Y.push_back(y);
      for (size_t a = 0; a < n; a++) foldPairs(&m[a * S], &m[a * S], n, y);
      for (size_t a = 0; a < n; a += 2) for (size_t b = 0; b < n / 2; b++) m[a / 2 * S + b] = m[a * S + b] + y * (m[a * S + b] + m[(a + 1) * S + b]);
      if (!M.last) for (int p = 0; p < samples.count; p++) foldPairs(&rowValues[16 * p], &rowValues[16 * p], n, y);
    }
    return Y;
  }
  /// The nu sum rounds on the row f under the weights, which are used up, and the message h.
  Vec components(Writer& T, const Level& M, const Vec& f, Vec& weights, Vec& h) {
    Vec y, a(M.k() / 2); const F* from = f.data();
    for (size_t n = M.k(); n > M.H; n /= 2, from = a.data()) {
      T.send(sumMessage(from, weights.data(), n)); y.push_back(T.round(entry.grind(2), 1)[0]);
      foldPairs(a.data(), from, n, y.back()); foldPairs(weights.data(), weights.data(), n, y.back());
    }
    h.assign(a.begin(), a.begin() + M.H); CHEAT(cheat::keepClaim(h, weights)); T.send(h); return y;
  }
  /// Level 0 up to the folds: the folded row, the weights on it, and the challenges.
  Vec first(Writer& T, const Claim& c, Vec& f, Vec& weights, Vec& chi) {
    const Level& M = L[0]; const Vec& common = c.terms[0].point; Vec S(16 * 128), t(128), s(128), k = cellFactors(common), e = eqt(&common[ROW_BIT], 1, 4);
    std::vector<Vec> er;
    for (u32 r = 0; r < 16; r++) {   // S(r, i) = sum_I Psi'(I)^(2^-i) phi_r(I)
      for (u32 j = 0; j < 128; j++) { u32 x = address(r, j); t[j] = c.low[x] + common[LOW] * (c.low[x] + c.low[x + 2048]); }
      for (int i = 128; i--;) { for (auto& z : t) z = square(z); S[128 * r + i] = dot(TF.data(), t.data(), 128); }
      er.push_back(roots(e[r])); for (int i = 0; i < 128; i++) s[i] += k[i] * er[r][i] * S[128 * r + i];
    }
    Vec sg = step7(T, s, 1), m(256);
    for (int i = 0; i < 128; i++) k[i] *= sg[i];
    for (int r = 0; r < 16; r++) { for (int i = 0; i < 128; i++) t[i] = k[i] * er[r][i]; for (int u = 0; u < 16; u++) m[16 * r + u] = dot(t.data(), &S[128 * u], 128); }
    Vec Y = folds(T, M, m, chi);
    int low = table.ubits - LOW; size_t used = table.units << low, n = size_t(1) << low;
    f.assign(chunks(M.k()), F()); weights.assign(f.size(), F()); foldRows(table.bits, used, eqt(Y.data(), 1, 4), f.data());
    auto map = std::make_unique<Lin>(linearized(timesEq(k, &common[ROW_BIT], Y.data(), 4)).data());
    std::vector<Vec> lo; for (auto& x : c.terms) lo.push_back(eqt(&x.point[LOW], 1, low));
    for (size_t u = 0; u < table.units; u++) {
      F* w = &weights[u << low];
      for (size_t i = 0; i < n; i += 4) { Sum4 a; for (size_t x = 0; x < lo.size(); x++) a.add(spread4(c.terms[x].unit[u]), load4(&lo[x][i])); store4(w + i, a.lanes()); }
      for (size_t i = 0; i < n; i++) w[i] = (*map)(w[i]);
    }
    return Y;
  }
  /// The rest of step 8a and step 8b of level j, step 0 of the next level, steps 8c and 7, and the next level's folds.
  Vec inner(Writer& T, size_t j, Vec& f, Vec& weights, Vec& chi) {
    const Level &M = L[j], &N = L[j + 1]; size_t k = N.k(); std::vector<Tensor> ts;
    for (u32 s = 0; s < M.chis; s++) { F x = chi[1 + s]; for (int i = 0; i < 4; i++, x = frob32(x)) ts.push_back(Tensor::basis(x, lg(M.k()))); }
    T.send(contract(f.data(), M.k(), ts));
    Vec wt = T.round(entry.grind(1), samples.count), h; ts.clear();
    for (int p = 0; p < samples.count; p++) ts.push_back(Tensor::eq(samples.at(p) + 4, M.vars() - 4));
    accumulate(weights.data(), M.k(), ts, wt);
    Vec y = components(T, M, f, weights, h);
    Multiplier lambda(M.nu, T.round(M.gZeta, 1 + M.E, 0, 1));
    std::vector<u32> cells(4 * N.w * k); handDown(M, f.data(), lambda, cells.data());
    commitCells(T, j + 1, cells);
    Vec coins = T.round(M.gPoints, pointCoins(M)); auto pts = points(&coins[M.t], M.t, M.n);
    below->open(T, pts); below.reset(); planesBelow = Buffer();
    auto terms = wordTerms(M, y, lambda.zz[0], &chi[1], coins, pts); size_t nw = M.handed() / 4; ts.clear();
    for (auto& t : terms) ts.emplace_back(t.p.data(), t.q.data(), t.p.size());
    Vec D = contract(phi.data(), nw, ts), s(4), c, w(phi.size());
    for (size_t e = 0; e < terms.size(); e++) for (int i = 0; i < 4; i++) s[i] += terms[e].c[i] * D[e];
    Vec sg = step7(T, s, 32); for (auto& t : terms) c.push_back(t.factor(sg));
    accumulate(w.data(), nw, ts, c); std::fill(w.begin() + nw, w.end(), F());
    size_t S = size_t(1) << N.R(); Vec m(S * S);
    for (u32 r = 0; r < N.w; r++) for (u32 u = 0; u < N.w; u++) m[r * S + u] = dot(&w[r * k], &phi[u * k], k);
    Vec Y = folds(T, N, m, chi), e = eqt(Y.data(), 1, N.R());
    f.assign(chunks(k), F()); weights.assign(f.size(), F());
    for (size_t I = 0; I < k; I += 4) {
      Sum4 a, b; for (u32 r = 0; r < N.w; r++) a.add(spread4(e[r]), load4(&phi[r * k + I])), b.add(spread4(e[r]), load4(&w[r * k + I]));
      store4(&f[I], a.lanes()); store4(&weights[I], b.lanes());
    }
    return Y;
  }
  void last(Writer& T, const Level& M, const Vec& Y, const Vec& f, Vec& weights) {
    Vec h, y = components(T, M, f, weights, h); F zeta = T.round(M.gZeta, 1, 0, 1)[0];
    Vec x = Xt(zeta, 1, lg(M.H)), remainder(M.mu()); size_t k = M.k(), n = size_t(1) << lg(k);
    for (size_t I = 0; I < k; I++) remainder[I % M.mu()] += x[I >> M.nu] * f[I];
    T.send(remainder);
    Vec gamma = T.round(M.G_GAMMA, M.p + M.mu()), U(n * M.w), g(n);
    for (u32 r = 0; r < M.w; r++) for (size_t I = 0; I < k; I++) U[I * M.w + r] = phi[r * k + I];
    transform(U.data(), lg(k), M.w, false);
    LastTest test(M, lastCoins, lastValues, gamma, remainder, eqt(Y.data(), 1, M.R()), zeta);
    for (size_t q = 0; q < n; q++) g[q] = test(om(q), &U[q * M.w]);
    transform(g.data(), lg(k), 1, true);
    Vec packed(k / 4); for (size_t i = 0; i + 1 < k; i++) ((u32*)packed.data())[i] = tfInv(g[i]).lo();
    T.send(packed, 4);
    code->open(T, points(T.round(M.gPoints, (M.t + 1) / 2).data(), M.t, M.n));
  }
 public:
  explicit Prover(const Entry& e) : entry(e), L(levels(e)) {}
  void commit(Writer& T, const Table& t) override {
    const Level& M = L[0]; table = t; size_t used = t.units << (t.ubits - LOW);
    if (t.units > entry.units || used > M.k() || M.w != 16 || t.ubits - LOW > int(M.nu)) throw std::runtime_error("the table does not fit the entry");
    code = std::make_unique<Code>(0, t.bits, 64, used, M.n); T.root(code->commit(T), 0, lg(M.n));
    samples = Samples(M, true, T.round(M.gFolds, Samples::coins(M, true)));
    rowValues = codedValues(t.bits, used, samples, M.vars() - 4); sendSamples(T, 0, true);
  }
  void open(Writer& T, const Claim& c) override {
    Vec f, weights, chi, Y = first(T, c, f, weights, chi); size_t j = 0;
    for (; !L[j].last; j++) Y = inner(T, j, f, weights, chi);
    last(T, L[j], Y, f, weights);
  }
};
}
}
std::unique_ptr<block::OpeningProver> block::oneRowProver(const Entry& e) { return std::make_unique<row::Prover>(e); }
