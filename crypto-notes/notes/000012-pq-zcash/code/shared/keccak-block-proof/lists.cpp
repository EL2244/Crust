// lists.cpp: steps 0, 7 and 8 with levels that fold rows: at half the distance, on lists (with values), and with values, slopes and polynomial multipliers.
#include "opening.h"
#include "rows.h"
namespace block {
namespace {
/// Folds R, row length k, columns n, points t, grinding bits at folds and at points, samples, grinding bits at samples or seeds, pairs of seeds.
struct Level { u32 R, k, n, t, gf, gq, samples, gz, seeds; };
std::vector<Level> levelsOf(const Entry& e) {
  std::vector<Level> v;
  for (auto& x : e.levels) v.push_back({x.at(0), x.at(1), x.at(2), x.at(3), x.at(4), x.at(5), x.at(6), x.at(7), x.at(8)});
  if (v.size() < 2 || v[0].R != 7 || v[0].k < e.units << (e.a + e.b - 6)) throw std::runtime_error("entry");
  for (size_t l = 1; l < v.size(); l++) if (v[l].k << v[l].R != v[l - 1].k || v[l].R < 2) throw std::runtime_error("entry");
  return v;
}
/// FROB[32 i + l] = (x^i)^(2^l)
const Vec FROB = [] { Vec f(4096); for (int i = 0; i < 128; i++) { F a = F::x(i); for (int l = 0; l < 32; l++, a = square(a)) f[32 * i + l] = a; } return f; }();
/// The map z -> sum_l c_l z^(2^l).
template <int D> struct Twist {
  std::unique_ptr<Lin> m[D];
  Twist(const std::vector<X<D>>& c) {
    for (int d = 0; d < D; d++) { F k[32], im[128]; for (int l = 0; l < 32; l++) k[l] = c[l].c[d]; for (int i = 0; i < 128; i++) im[i] = dot(&FROB[32 * i], k, 32); m[d] = std::make_unique<Lin>(im); }
  }
  X<D> operator()(F z) const { X<D> r; for (int d = 0; d < D; d++) r.c[d] = (*m[d])(z); return r; }
};
/// c_l times the product over i of eq(p_i^(2^l), y_i)
template <int D> void twistBy(std::vector<X<D>>& c, F p, X<D> y) { for (int l = 0; l < 32; l++, p = square(p)) c[l] = c[l] * (y + (p + 1)); }
/// The rows of a packed column.
template <int D> XVec<D> rowsOf(const u8* c, int level, u32 R) {
  XVec<D> r(size_t(1) << R);
  if (!level) { for (size_t i = 0; i < 128; i++) { const u8* p = c + (i & 63) + 4 * (i & 64); r.p(0)[i] = tf.t[0][p[0]] + tf.t[1][p[64]] + tf.t[2][p[128]] + tf.t[3][p[192]]; } return r; }
  size_t W = groupWidth(4 * D << R), e = std::min<size_t>(W, 4 * D << R);   // a last group of 16 lanes is the only one
  const __m128i turn = _mm_set_epi8(15, 11, 7, 3, 14, 10, 6, 2, 13, 9, 5, 1, 12, 8, 4, 0);
  for (size_t i = 0; i < r.n * D; i++) {
    const u8* p = c + 4 * i / W * 4 * W + 4 * i % W; u32 w[4]; for (int t = 0; t < 4; t++) memcpy(w + t, p + t * e, 4);
    r.p(i % D)[i / D] = tf(_mm_shuffle_epi8(F::load(w).v, turn));
  }
  return r;
}
template <int D> std::vector<X<D>> wide(const F* c, size_t n) { std::vector<X<D>> r; for (size_t i = 0; i < n; i++) r.push_back(X<D>(c + D * i)); return r; }
template <int D> Vec flat(const X<D>* a, size_t n) { Vec r; for (size_t i = 0; i < n; i++) r.insert(r.end(), a[i].c, a[i].c + D); return r; }
std::vector<u32> pointsOf(const Vec& c, const Level& L) { std::vector<u32> x; for (u32 i = 0; i < L.t; i++) x.push_back((i & 1 ? c[i / 2].hi() : c[i / 2].lo()) % L.n); return x; }
/// The samples of a level, each with its R + lg k coordinates. At level 0 two of them are fixed.
template <int D> using Point = std::vector<X<D>>;
int sampleCoins(const Level& L, int level, int D) { return D * L.samples * (L.R + lg(L.k) - (level ? 0 : 2)); }
u32 codedAt(u32 p) { return p + 2; }
template <int D> std::vector<Point<D>> samplesOf(const Vec& c, const Level& L, int level) {
  std::vector<Point<D>> z(L.samples); const F* s = c.data();
  for (u32 p = 0; p < L.samples; p++) for (u32 i = 0; i < L.R + lg(L.k); i++)
    if (!level && i == 7) z[p].push_back(om(codedAt(p))); else if (!level && i == 8) z[p].push_back(om(codedAt(p) >> 1)); else z[p].push_back(X<D>(s)), s += D;
  return z;
}
/// The sum of M_i(x) u_i, for the multipliers M_i = sum_j xi_j xi'_j^i X_j.
F multiplied(const Vec& seeds, u32 x, const F* u, u32 R) {
  size_t m = seeds.size() / 2; Vec Xj = Xt(om(x), 1, lg(m)); F s;
  for (size_t j = 0; j < m; j++) { F h; for (size_t i = size_t(1) << R; i--;) h = h * seeds[2 * j + 1] + u[i]; s += seeds[2 * j] * Xj[j] * h; }
  return s;
}

template <int D> struct Prover : OpeningProver {
  using E = X<D>; using EV = XVec<D>;
  Entry e; std::vector<Level> lv; bool slopes; Table tab; size_t k0; std::unique_ptr<Code> code;
  std::vector<Point<D>> z; EV sums;   // the samples of the level, and their sums by row
  Prover(const Entry& e) : e(e), lv(levelsOf(e)), slopes(e.kind == MULTIPLIERS) {}
  void send(Writer& w, const std::vector<E>& a) { w.send(flat(a.data(), a.size())); }
  /// The values (if asked) and the slopes in row variable i, after i folds.
  void sendSamples(Writer& w, u32 R, u32 i, bool values) {
    std::vector<E> v, s; size_t m = size_t(1) << (R - i);
    for (size_t p = 0; p < z.size(); p++) {
      EV q = tensor(&z[p][i + 1], R - i - 1, E(F(1)), true, m / 2); E a, b;
      for (size_t r = 0; r < m / 2; r++) { E lo = sums.get(p * m + 2 * r), d = lo + sums.get(p * m + 2 * r + 1); a += q.get(r) * (lo + z[p][i] * d); b += q.get(r) * d; }
      v.push_back(a); s.push_back(b);
    }
    if (values) send(w, v);
    if (slopes) send(w, s);
  }
  void commit(Writer& w, const Table& t) override {
    tab = t; k0 = t.units << (t.ubits - 12);
    if (t.units > e.units || t.ubits != 6 + e.a + e.b) throw std::runtime_error("table");
    code = std::make_unique<Code>(0, t.bits, 128, k0, lv[0].n); w.root(code->commit(w), 0, lg(lv[0].n));
    if (!lv[0].samples) return;
    z = samplesOf<D>(w.round(lv[0].gz, sampleCoins(lv[0], 0, D)), lv[0], 0);
    std::vector<u32> x; std::vector<Vec> q;
    for (u32 p = 0; p < z.size(); p++) { x.push_back(codedAt(p)); q.emplace_back(); for (size_t i = 7; i < z[p].size(); i++) q[p].push_back(z[p][i].c[0]); }
    auto s = rowSums(t.bits, k0, x, q); sums = EV(128 * z.size());
    for (u32 p = 0; p < z.size(); p++) memcpy((void*)(sums.p(0) + 128 * p), s[p].data(), 2048);
    sendSamples(w, 7, 0, true);
  }
  /// Entry (p, r) is the sum over I of eq(q_p, I) g(r + 2^R I), where q_p starts at coordinate from + R of sample p.
  void sumsByRow(const EV& g, u32 R, const std::vector<Point<D>>& q, size_t from, EV& out, size_t at) {
    size_t m = size_t(1) << R, k = (g.n + m - 1) >> R;
    parallel(q.size(), [&](size_t p) {
      EV t = tensor(&q[p][from + R], q[p].size() - from - R, E(F(1)), true, k);
      for (size_t I0 = 0; I0 < k; I0 += 256) for (size_t r = 0; r < m; r += 4) {
        XSum<D> s;
        for (size_t I = I0; I < std::min(k, I0 + 256); I++) { X4<D> c; for (int d = 0; d < D; d++) c.c[d] = spread4(t.p(d)[I]); s.add(g.get4((I << R) + r), c); }
        size_t o = ((at + p) << R) + r; out.set4(o, out.get4(o) + s.lanes());
      }
    });
  }
  /// The table whose rows are the low R bits of the index; g holds words in the basis TF.
  Buffer tableOf(const EV& g, u32 R) {
    size_t lanes = 4 * D << R, W = groupWidth(lanes), k = ((g.n - 1) >> R) + 1; size_t size = 4 * std::max(lanes, W); Buffer b(size * k);
    const __m128i turn = _mm_set_epi8(15, 11, 7, 3, 14, 10, 6, 2, 13, 9, 5, 1, 12, 8, 4, 0);
    for (size_t i = 0; i < g.n; i++) for (int d = 0; d < D; d++) {
      u32 w[4]; _mm_storeu_si128((__m128i*)w, _mm_shuffle_epi8(g.p(d)[i].v, turn));
      size_t el = ((i & ((1 << R) - 1)) * D + d) * 4; u8* o = b.p + size * (i >> R) + el / W * 4 * W + el % W;
      for (int t = 0; t < 4; t++) memcpy(o + t * W, w + t, 4);
    }
    return b;
  }
  static void convert(EV& g, const Lin& m) { parallel((g.n + 4095) / 4096, [&](size_t j) { for (int d = 0; d < D; d++) for (size_t i = 4096 * j; i < std::min(g.n, 4096 * j + 4096); i++) g.p(d)[i] = m(g.p(d)[i]); }); }
  /// R sum rounds on the pairs of tables. It gives their challenges.
  std::vector<E> folds(Writer& w, const Level& L, std::initializer_list<std::pair<EV*, EV*>> pairs) {
    std::vector<E> y; bool s = slopes && L.samples;
    for (u32 i = 0; i < L.R; i++) {
      E h[2]; for (auto& q : pairs) sumRound(*q.first, *q.second, h);
      if (s && i) sendSamples(w, L.R, i, false);
      w.send(flat(h, 2)); y.push_back(E(w.round(L.gf, D).data()));
      for (auto& q : pairs) q.first->fold(y.back()), q.second->fold(y.back());
      if (s) sums.fold(y.back());
    }
    return y;
  }
  void open(Writer& w, const Claim& cl) override {
    const Vec& pt = cl.terms[0].point; F row[7] = {pt[3], pt[4], pt[5], pt[6], pt[7], pt[8], pt[11]};
    auto at = [](int r, int j) { return (j & 7) | (r & 63) << 3 | (j >> 3) << 9 | (r >> 6) << 11; };
    Vec er = eqt(row, 1, 7), xi(32), low(4096);
    for (int r = 0; r < 128; r++) for (int j = 0; j < 32; j++) { low[32 * r + j] = cl.low[at(r, j)]; xi[j] += er[r] * low[32 * r + j]; }
    w.send(xi); Vec sg = w.round(e.grind(1), 32);
    EV A(4096), P(4096);
    for (int l = 0; l < 32; l++) {
      for (int r = 0; r < 128; r++) { A.p(0)[128 * l + r] = sg[l] * er[r]; P.p(0)[128 * l + r] = dot(&low[32 * r], TF.data(), 32); er[r] = square(er[r]); }
      for (size_t i = 0; i < 4096; i += 4) { F4 a = load4(&low[i]); store4(&low[i], reduce4(_mm512_clmulepi64_epi128(a, a, 0), _mm512_clmulepi64_epi128(a, a, 0x11))); }
    }
    std::vector<E> y = folds(w, lv[0], {{&A, &P}}), c; for (int l = 0; l < 32; l++) c.push_back(A.get(l));
    EV g(k0), wt(k0); foldRows(tab.bits, k0, tensor(y.data(), 7, E(F(1)), true, 128), g);
    { Twist<D> tw(c); int m = tab.ubits - 12; std::vector<Vec> in; for (auto& t : cl.terms) in.push_back(eqt(&t.point[12], 1, m));
      parallel(tab.units, [&](size_t u) {
        Vec s(size_t(1) << m), q(s.size());
        for (size_t t = 0; t < in.size(); t++) { scale(q.data(), in[t].data(), cl.terms[t].unit[u], q.size()); for (size_t i = 0; i < s.size(); i++) s[i] += q[i]; }
        for (size_t i = 0; i < s.size(); i++) wt.set((u << m) + i, tw(s[i]));
      }); }
    Buffer table;
    for (size_t l = 1; l < lv.size(); l++) {
      const Level &L = lv[l], &below = lv[l - 1]; bool last = l + 1 == lv.size(); size_t m = size_t(1) << L.R;
      if (l > 1) convert(g, tfInv);
      Buffer next = tableOf(g, L.R); convert(g, tf);
      auto up = std::make_unique<Code>(l, next.p, 4 * D << L.R, ((g.n - 1) >> L.R) + 1, L.n); w.root(up->commit(w), l, lg(L.n));
      // the equations of samples that are merged now, with the coordinate at which they start on g
      std::vector<Point<D>> eqs; size_t from = 0;
      if (slopes) { eqs = z; from = below.R; z.clear(); }
      if (L.samples) {
        z = samplesOf<D>(w.round(L.gz, sampleCoins(L, l, D)), L, l); sums = EV(m * z.size()); sumsByRow(g, L.R, z, 0, sums, 0); sendSamples(w, L.R, 0, true);
        if (!slopes) eqs = z;
      }
      if (L.seeds) {
        Vec sd = w.round(L.gz, 2 * L.seeds); size_t len = up->k + L.seeds - 1; int b = lg(len); Buffer v = up->cosets({0}, b); Vec q(size_t(1) << b); Bytes col(up->wireBytes());
        for (size_t x = 0; x < q.size(); x++) { up->pack(col.data(), v.p + x * up->size); q[x] = multiplied(sd, x, rowsOf<D>(col.data(), l, L.R).p(0), L.R); }
        for (int i = 0; i < b; i++) for (size_t x = 0; x < q.size(); x += 2 << i) { F s = om(x >> i); for (size_t u = x; u < x + (1 << i); u++) q[u + (1 << i)] += q[u], q[u] += s * q[u + (1 << i)]; }
        w.send(q.data(), len);
      }
      size_t T = below.t + eqs.size(); Vec coins = w.round(below.gq, (below.t + 1) / 2 + D * T);
      std::vector<u32> x = pointsOf(coins, below), s; auto beta = wide<D>(&coins[(below.t + 1) / 2], T);
      code->open(w, x); code = std::move(up); table = std::move(next);
      A = EV(T * m); P = EV(T * m);
      for (u32 q : x) s.push_back(q >> L.R);
      std::sort(s.begin(), s.end()); s.erase(std::unique(s.begin(), s.end()), s.end());
      Buffer cols = code->cosets(s, 0); Bytes col(code->wireBytes());
      auto steps = [&](u32 q, int n) { Point<D> r; for (int b = 0; b < n; b++) r.push_back(om(q >> b)); return r; };
      for (size_t i = 0; i < T; i++) {
        bool pnt = i < below.t; EV a = pnt ? tensor(steps(x[i], L.R).data(), L.R, beta[i], false, m) : tensor(&eqs[i - below.t][from], L.R, beta[i], true, m);
        for (size_t r = 0; r < m; r++) A.set(i * m + r, a.get(r));
        if (!pnt) continue;
        code->pack(col.data(), cols.p + code->size * (std::lower_bound(s.begin(), s.end(), x[i] >> L.R) - s.begin())); EV u = rowsOf<D>(col.data(), l, L.R);
        for (size_t r = 0; r < m; r++) P.set(i * m + r, u.get(r));
      }
      sumsByRow(g, L.R, eqs, from, P, below.t);
      folds(w, L, {{&wt, &g}, {&A, &P}});
      if (last) break;
      // the merged weights do not vanish where g is padded, so they are kept up to a whole number of entries of the last row
      { u32 rest = 0; for (size_t j = l + 1; j < lv.size(); j++) rest += lv[j].R;
        size_t n = (((g.n - 1) >> rest) + 1) << rest; EV a(n), b(n);
        for (size_t j = 0; j < g.n; j++) a.set(j, g.get(j)), b.set(j, wt.get(j));
        g = std::move(a); wt = std::move(b); }
      int nu = lg(L.k), parts = threads; std::vector<EV> add(parts);
      parallel(parts, [&](size_t id) {
        add[id] = EV(g.n);
        for (size_t i = id; i < T; i += parts) {
          EV a = i < below.t ? tensor(steps(x[i] >> L.R, nu).data(), nu, A.get(i), false, g.n) : tensor(&eqs[i - below.t][from + L.R], nu, A.get(i), true, g.n);
          for (size_t j = 0; j < g.n; j += 4) add[id].set4(j, add[id].get4(j) + a.get4(j));
        }
      });
      for (auto& a : add) for (size_t j = 0; j < g.n; j += 4) wt.set4(j, wt.get4(j) + a.get4(j));
    }
    std::vector<E> h; for (size_t i = 0; i < g.n; i++) h.push_back(g.get(i));
    send(w, h); code->open(w, pointsOf(w.round(lv.back().gq, (lv.back().t + 1) / 2), lv.back()));
  }
};

template <int D> struct Verifier : OpeningVerifier {
  using E = X<D>; using EV = XVec<D>;
  Entry e; std::vector<Level> lv; bool slopes; size_t units; std::vector<Point<D>> z; std::vector<E> val, slope;
  struct Term { E c; u32 x; Point<D> z; size_t at; };   // c X_I(om(x)) if z is empty, and c eq(z from at on, I) if not
  std::vector<Term> terms;
  Verifier(const Entry& e, size_t units) : e(e), lv(levelsOf(e)), slopes(e.kind == MULTIPLIERS), units(units) { need(units && units <= e.units); }
  std::vector<E> words(Reader& r, size_t n) { return wide<D>(r.words(D * n).data(), n); }
  void samples(Reader& r, int l) { z = samplesOf<D>(r.round(lv[l].gz, sampleCoins(lv[l], l, D)), lv[l], l); val = words(r, z.size()); if (slopes) slope = words(r, z.size()); }
  void commit(Reader& r) override { r.root(0, lg(lv[0].n)); if (lv[0].samples) samples(r, 0); }
  std::vector<E> folds(Reader& r, const Level& L, E& v) {
    std::vector<E> y; bool s = slopes && L.samples;
    for (u32 i = 0; i < L.R; i++) {
      if (s && i) slope = words(r, z.size());
      auto h = words(r, 2); E c(r.round(L.gf, D).data()); y.push_back(c);
      v = h[0] + c * (v + h[1] + c * h[1]);
      if (s) for (size_t p = 0; p < z.size(); p++) val[p] += (c + z[p][i]) * slope[p];
      for (auto& t : terms) if (t.z.empty()) t.c = t.c * (c + F(1) + c.times(om(t.x))), t.x >>= 1; else t.c = t.c * (c + F(1) + t.z[t.at++]);
    }
    return y;
  }
  size_t columnBytes(size_t l) const { return l ? 16 * D << lv[l].R : 512; }
  void open(Reader& r, const Claim& cl) override {
    const Vec& pt = cl.terms[0].point; F row[7] = {pt[3], pt[4], pt[5], pt[6], pt[7], pt[8], pt[11]}, cell[5] = {pt[0], pt[1], pt[2], pt[9], pt[10]};
    Vec xi = r.words(32); need(dot(eqt(cell, 1, 5).data(), xi.data(), 32) == cl.v);
    Vec sg = r.round(e.grind(1), 32), seeds, mixed; F v0; std::vector<E> c;
    for (int l = 0; l < 32; l++) { v0 += sg[l] * dot(xi.data(), TF.data(), 32); for (auto& a : xi) a = square(a); c.push_back(sg[l]); }
    E v = v0; std::vector<E> y = folds(r, lv[0], v), ys; size_t k = units << (e.a + e.b - 6);
    for (int i = 0; i < 7; i++) twistBy(c, row[i], y[i]);
    for (size_t l = 1; l < lv.size(); l++) {
      const Level &L = lv[l], &below = lv[l - 1]; r.root(l, lg(L.n)); k = ((k - 1) >> L.R) + 1;
      std::vector<Point<D>> eqs; std::vector<E> vals; size_t from = 0;
      if (slopes) { eqs = z; vals = val; from = below.R; z.clear(); }
      if (L.samples) { samples(r, l); if (!slopes) eqs = z, vals = val; }
      if (L.seeds) { seeds = r.round(L.gz, 2 * L.seeds); mixed = r.words(k + L.seeds - 1); }
      size_t T = below.t + eqs.size(); Vec coins = r.round(below.gq, (below.t + 1) / 2 + D * T);
      std::vector<u32> x = pointsOf(coins, below); auto beta = wide<D>(&coins[(below.t + 1) / 2], T);
      auto cols = readColumns(r, l - 1, l - 1, columnBytes(l - 1), below.n, x); EV ey = tensor(y.data(), below.R, E(F(1)), true, size_t(1) << below.R);
      for (u32 i = 0; i < below.t; i++) { v += beta[i] * dot(ey, rowsOf<D>(cols[i], l - 1, below.R), ey.n); terms.push_back({beta[i], x[i], {}, 0}); }
      for (size_t p = 0; p < eqs.size(); p++) { v += beta[below.t + p] * vals[p]; terms.push_back({beta[below.t + p], 0, eqs[p], from}); }
      y = folds(r, L, v); ys.insert(ys.end(), y.begin(), y.end());
    }
    const Level& L = lv.back(); size_t l = lv.size() - 1; EV g(k); { auto h = words(r, k); for (size_t i = 0; i < k; i++) g.set(i, h[i]); }
    std::vector<u32> x = pointsOf(r.round(L.gq, (L.t + 1) / 2), L), s = x; auto cols = readColumns(r, l, l, columnBytes(l), L.n, x);
    for (auto& t : terms) if (t.z.empty()) s.push_back(t.x);
    std::sort(s.begin(), s.end()); s.erase(std::unique(s.begin(), s.end()), s.end());
    std::vector<E> gx; evaluate(g, s, gx); auto valueAt = [&](u32 q) { return gx[std::lower_bound(s.begin(), s.end(), q) - s.begin()]; };
    EV ey = tensor(y.data(), L.R, E(F(1)), true, size_t(1) << L.R);
    for (u32 i = 0; i < L.t; i++) {
      EV u = rowsOf<D>(cols[i], l, L.R); need(dot(ey, u, ey.n) == valueAt(x[i]));
      if (L.seeds) need(multiplied(seeds, x[i], u.p(0), L.R) == dot(Xt(om(x[i]), 1, lg(mixed.size())).data(), mixed.data(), mixed.size()));
    }
    for (auto& t : terms) v += t.z.empty() ? t.c * valueAt(t.x) : dot(tensor(&t.z[t.at], t.z.size() - t.at, t.c, true, k), g, k);
    // the weight of step 7, folded: in bits of the address within a unit, and then of the unit's number
    size_t m = e.a + e.b - 6, in = std::min(m, ys.size()), over = ys.size() - in; EV h(units << (m - in));
    { EV q = tensor(ys.data() + in, over, E(F(1)), true, size_t(1) << over); for (size_t i = 0; i < h.n; i++) h.set(i, over ? q.get(i & (q.n - 1)) * g.get(i >> over) : g.get(i)); }
    for (auto& t : cl.terms) {
      std::vector<E> ct = c; for (size_t i = 0; i < in; i++) twistBy(ct, t.point[12 + i], ys[i]);
      Twist<D> tw(ct); Vec q = eqt(t.point.data() + 12 + in, 1, m - in), u(q.size()); EV a(h.n);
      for (size_t j = 0; j < units; j++) { scale(u.data(), q.data(), t.unit[j], q.size()); for (size_t i = 0; i < q.size(); i++) a.set(j * q.size() + i, tw(u[i])); }
      v += dot(a, h, h.n);
    }
    need(v == E());
  }
};
}
std::unique_ptr<OpeningProver> listsProver(const Entry& e) { if (e.kind == LISTS) return std::make_unique<Prover<2>>(e); return std::make_unique<Prover<1>>(e); }
std::unique_ptr<OpeningVerifier> listsVerifier(const Entry& e, size_t units) { if (e.kind == LISTS) return std::make_unique<Verifier<2>>(e, units); return std::make_unique<Verifier<1>>(e, units); }
}
