// wrap.cpp: see wrap.h. Prover and verifier run the same function.
#include "wrap.h"
#include <chrono>
#include <memory>
#include "certified.h"

namespace wrap {
Shape::Shape(const std::string &t) {
  if (sscanf(t.c_str(), "%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d", &k1, &q, &tops, &height, &samples, &a, &eta, &classes, &g1,
             &g2, &gq, &form, &cap) != 13)
    throw Refuse("bad shape");
  inner = form == 1;
  if (form < 0 || form > 2 || k1 < 0 || k1 > 128 || q < 1 || q > 32 || tops < 1 || tops > 64 || height < 11 || position_bits() > 30 || samples < 1 ||
      samples > 1024 || eta < 1 || eta > 2 || classes & ~1 || height % arity() || std::max({g1, g2, gq}) > 30 ||
      std::min({g1, g2, gq}) < 0)
    throw Refuse("bad shape");
}
int Shape::class_bits(int j) const {
  int b = ceil_log2(samples + 1);
  return classes ? b - (j + 1 < 1 << (b - 1) && samples < j + 1 + (1 << (b - 1))) : 1;
}
K Shape::sample(int j, K c) const { // low coordinates of the trace to F are set to j + 1, or to 1
  auto &t = tower();
  return c ^ mul(t.trace_one, t.point((t.coordinate(t.trace(c)) & ((1u << class_bits(j)) - 1)) ^ (classes ? j + 1 : 1)));
}
K fold_point(K c) { return (c ^ frob(c, 64)) >> tower().conj_at & 1 ? c : c ^ tower().conj_one; }

Format::Format(const Layout &L, Shape t, bool uncertified) : L(L), s(t), pub(L.base) {
  int groups = L.padded() / 16;
  if (L.opt.group != 16 || L.opt.grain != 32 || L.opt.first_stage || L.opt.slice != s.slice()) throw Refuse("layout is not for Wrap");
  if (!s.k1) s.k1 = groups;
  halves = 2 * L.lanes, half_bits = ceil_log2(halves);
  auto kept = [&](int g, int h) { return !(L.dropped[16 * g * L.lanes + h / 2] >> 32 * (h & 1) & 1); };
  vector<u8> full(halves);
  int total = 0;
  for (int i = 0; i < halves * groups; i++) total += kept(i % groups, i / groups);
  for (int h = 0; h < halves && s.k1 >= groups && regular * s.k1 < total; h++) {
    int n = 0;
    for (int g = 0; g < groups; g++) n += kept(g, h);
    for (int g = 0; g < groups && n == groups; g++) slots.push_back({u32(g), u32(h), u32(regular), u32(g)});
    regular += full[h] = n == groups;
  }
  u32 row = 0, hi = regular ? groups : 0; // the others fill what is left, row by row
  for (int h = 0; h < halves; h++)
    for (int g = 0; g < groups; g++)
      if (kept(g, h) && !full[h]) {
        while (hi == u32(s.k1)) hi = ++row < u32(regular) ? groups : 0;
        slots.push_back({u32(g), u32(h), row, hi++});
      }
  rows = (std::max<int>(row + 1, regular) + 3) / 4 * 4, row_bits = ceil_log2(rows);
  if (rows > 512 || s.height < ceil_log2(16 * s.k1)) throw Refuse("shape does not fit");
  int key[] = {s.k1, s.q, s.tops, s.height, s.samples, s.a, s.eta, s.classes, s.g1, s.g2, s.gq}, ok = uncertified;
  for (auto &c : CERTIFIED) ok |= !memcmp(c, key, sizeof key) && rows <= c[11];
  if (!ok) throw Refuse("shape is not certified");
  auto w = L.serialize();
  w.insert(w.end(), key, key + 11), w.push_back(s.form), w.push_back(rows);
  wrap::digest(s.slice(), w, digest);
}

namespace {
double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
// walks the union of the paths: sent(level, node) for each digest that the wire carries, tops last
template <class F> int siblings(const Shape &s, const vector<u32> &x, F sent) {
  int n = 0, a = s.arity();
  for (int h = 0; h <= s.height; h += a) {
    vector<u32> have, seen;
    for (u32 p : x) have.push_back(p >> h);
    for (u32 p : have) {
      u32 first = h < s.height ? p >> a << a : 0, count = h < s.height ? 1 << a : s.tops;
      if (std::count(seen.begin(), seen.end(), first)) continue;
      seen.push_back(first);
      for (u32 i = first; i < first + count; i++)
        if (!std::count(have.begin(), have.end(), i)) sent(h, i), n++;
    }
  }
  return n;
}

void run(const Format &f, const Witness *w, const u64 *x, Transcript &ch, Tamper cheat, std::map<std::string, double> *log) {
  const Layout &L = f.L;
  const Shape &s = f.s;
  auto &T = tower();
  int k1 = s.k1, k = 16 * k1, m = ceil_log2(k), size = 1 << m, rows = f.rows, packs = rows / 4, nl = s.samples;
  double t0 = now();
  size_t b0 = 0;
  auto tick = [&](const char *n) {
    if (log) (*log)[n + std::string(" ms")] += 1e3 * (now() - t0), (*log)[n + std::string(" B")] += ch.wire.size() - b0;
    t0 = now(), b0 = ch.wire.size();
  };
  // exports
  vector<u64> head(x, x + L.g.npub), sent;
  {
    Bits b;
    for (size_t i = 0; w && i < L.exports.size(); i++)
      b.put(_pext_u64(w->m.lane[L.exports[i].lane], L.exports[i].mask), __builtin_popcountll(L.exports[i].mask));
    b.n = L.export_bits(), b.b.resize((b.n + 7) / 8), ch.io(b.b.data(), b.b.size());
    for (auto &e : L.exports) sent.push_back(_pdep_u64(b.get(__builtin_popcountll(e.mask)), e.mask));
    if (b.n % 8 && b.b.back() >> b.n % 8) throw Refuse("spare bits");
  }
  Machine &pub = f.pub;
  if (!L.evaluate(pub, x, sent.data())) throw Refuse("a public constraint is false");
  head.insert(head.end(), sent.begin(), sent.end());
  for (u64 a : L.generated(pub)) head.push_back(a);
  head.resize((head.size() + 3) / 4 * 4);
  // 1. the table, the samples and their answers
  vector<u32> symbol;
  vector<K> packed; // packed[g * size + e]: coefficient e of the four rows that share exponent g
  std::unique_ptr<Table> table;
  vector<u8> start;
  auto open = [&](const vector<Digest> &roots) { // the first steps; their record goes to the front
    Transcript t(ch.prover, ch.slice);
    t.nonces = ch.nonces, memcpy(t.out, f.digest, 32);
    vector<u64> z = head;
    z.insert(z.end(), &roots[0][0], &roots[0][0] + 4 * s.tops);
    t.step(z.data(), 8 * z.size(), s.g1);
    return t;
  };
  if (w) {
    symbol.assign(size_t(rows) * k, 0), packed.assign(size_t(packs) * size, 0);
    for (auto &t : f.slots)
      for (int lo = 0; lo < 16; lo++)
        symbol[t.row * k + 16 * t.hi + lo] = w->row[(16 * t.group + lo) * L.lanes + t.half / 2] >> 32 * (t.half & 1);
    if (auto &t = f.slots[(cheat.symbol + 1) % f.slots.size()]; cheat.symbol >= 0) symbol[t.row * k + 16 * t.hi] ^= 1;
    for (int i = 0; i < rows; i++)
      for (int e = 0; e < k; e++) packed[i / 4 * size + e] |= K(symbol[i * k + e]) << 32 * (i % 4);
    for (K &a : packed) a = T.embed(a);
    table.reset(new Table(ch.slice, symbol.data(), rows, k, s.tops, s.height, s.arity()));
    tick("commit");
  }
  Transcript first(true, 0);
  if (w) first = open(table->roots()), memcpy(ch.out, first.out, 32), first.nonces.at = 0;
  ch.io(ch.out, 32);
  Digest state = {ch.out[0], ch.out[1], ch.out[2], ch.out[3]};
  ch.steps = calls_for(head.size() + 4 * s.tops);
  vector<K> coins = ch.squeeze(SAMPLES, 2 * nl), xi(nl), y(nl), power(size_t(packs) * nl), g;
  for (int j = 0; j < nl; j++) {
    xi[j] = s.sample(j, coins[2 * j]), power[j] = 1;
    for (int e = 1; e < packs; e++) power[e * nl + j] = mul(power[(e - 1) * nl + j], coins[2 * j + 1]);
  }
  if (w) {
    g.assign(size_t(nl) * size, 0);
#pragma omp parallel for
    for (int j = 0; j < nl; j++) {
      for (int e = 0; e < packs; e++) axpy(&g[j * size], power[e * nl + j], &packed[e * size], k);
      y[j] = dot(&g[j * size], basis_at(xi[j], m).data(), k), fft(&g[j * size], m);
    }
    if (cheat.sample >= 0) y[cheat.sample % nl] ^= 1;
  }
  ch.io(y.data(), 16 * nl), ch.step(y.data(), 16 * nl, -1);
  tick("samples");
  EndClaim end = front(L, pub, w, ch, s.inner);
  tick("front");
  // 2. from bits to symbols: the weight of half-lane j of call c is sum_t c[t] eq(r[t], c) G[j][t]
  K v = end.v, c[32];
  int nh = f.halves, l = L.l;
  vector<K> G(32 * nh), r(32 * l), W;
  if (w) {
    auto e = eq_table(end.r.data(), l);
    W.assign(size_t(32) << f.half_bits, 0);
#pragma omp parallel for
    for (int j = 0; j < L.lanes; j++)
      for (size_t i = 0; i < L.padded(); i++)
        for (u64 b = w->row[i * L.lanes + j] & ~L.dropped[i * L.lanes + j]; b; b &= b - 1) W[64 * j + __builtin_ctzll(b)] ^= e[i];
  }
  if (s.inner) {
    size_t n = size_t(1) << f.half_bits;
    vector<K> A, B, z, zi;
    K S[32];
    if (w) {
      A.resize(32 * n), B.resize(32 * n);
      for (int i = 0; i < 32 * nh; i++) A[i % 32 * n + i / 32] = W[i], B[i % 32 * n + i / 32] = end.U[i];
    }
    halve(ch, w ? A.data() : nullptr, B.data(), 32 * n, f.half_bits, true, v, z, zi);
    if (w) memcpy(S, A.data(), 512);
    if (cheat.adjust >= 0) S[0] ^= mul(v ^ dot(S, B.data(), 32), inv(B[0]));
    K b = ch.round(S, 32, 31, 1)[0];
    auto weight = monomials(zi.data(), f.half_bits);
    for (int j = 0; j < nh; j++) v ^= mul(weight[j], dot(&end.U[32 * j], S, 32));
    if (v && !w) throw Refuse("the sums do not match the claim");
    v = 0, r.assign(end.r.begin(), end.r.end()), r.resize(32 * l);
    for (int t = 0; t < 32; t++) {
      c[t] = t ? mul(c[t - 1], b) : 1, v ^= mul(c[t], dot(S, T.cantor, 32));
      auto e = monomials(z.data(), f.half_bits);
      for (int j = 0; j < nh; j++) G[32 * j + t] = e[j];
      for (int i = 0; t && i < l; i++) r[t * l + i] = sqr(r[(t - 1) * l + i]);
      for (K &a : z) a = sqr(a);
      for (K &a : S) a = sqr(a);
    }
  } else {
    K Q[32] = {}, dual[32], basis[32];
    memcpy(dual, T.dual, 512), memcpy(basis, T.cantor, 512);
    for (int t = 0; t < 32; t++) {
      for (int j = 0; j < nh; j++) {
        K a = dot(&end.U[32 * j], dual, 32);
        if (w) Q[t] ^= mul(a, dot(&W[32 * j], basis, 32));
        G[32 * j + t] = frob(a, -t);
      }
      for (int i = 0; i < l; i++) r[t * l + i] = frob(end.r[i], -t);
      for (int u = 0; u < 32; u++) dual[u] = sqr(dual[u]), basis[u] = sqr(basis[u]);
    }
    K b[32];
    for (int h = 16; h; h /= 2) {
      K e = 0;
      for (int t = h; t < 2 * h; t++) e ^= Q[t];
      e = frob(e, -h), b[h] = ch.round(&e, 1, 1, 1)[0], v ^= sqr_n(e, h) ^ mul(b[h], e);
      for (int t = 0; w && t < h; t++) Q[t] ^= mul(b[h], frob(Q[t + h], -h));
    }
    c[0] = 1;
    for (int h = 1; h < 32; h *= 2)
      for (int t = 0; t < h; t++) c[h + t] = mul(c[t], frob(b[h], -t));
  }
  int groups = L.padded() / 16;
  vector<K> high(32 * groups), low(32 * 16), A, B, psi, tau, h(k1), weight(k1);
  for (int t = 0; t < 32; t++) {
    auto e = eq_table(&r[t * l + 4], l - 4), d = eq_table(&r[t * l], 4);
    for (int i = 0; i < groups; i++) high[32 * i + t] = mul(e[i], c[t]);
    memcpy(&low[16 * t], d.data(), 256);
  }
  if (w) {
    A.assign(size_t(k) << f.row_bits, 0), B = A;
#pragma omp parallel for
    for (size_t i = 0; i < f.slots.size(); i++) {
      auto &p = f.slots[i];
      for (int t = 0; t < 32; t++) axpy(&A[p.row * k + 16 * p.hi], mul(high[32 * p.group + t], G[32 * p.half + t]), &low[16 * t], 16);
    }
    for (size_t i = 0; i < symbol.size(); i++) B[i] = T.point(symbol[i]);
  }
  sumcheck(ch, w ? A.data() : nullptr, B.data(), size_t(1) << f.row_bits, k, f.row_bits, s.inner, v, psi);
  if (w)
    for (auto p : {&A, &B}) {
      vector<K> t(k);
      for (int e = 0; e < k; e++) t[e % 16 * k1 + e / 16] = (*p)[e];
      std::swap(t, *p);
    }
  vector<K> folded = B; // sum_i psi_i f_i, by (lo, hi)
  sumcheck(ch, w ? A.data() : nullptr, B.data(), 16, k1, 4, s.inner, v, tau);
  for (int t = 0; t < 32; t++) {
    K e = 1;
    for (int i = 0; i < 4; i++) e = mul(e, 1 ^ tau[i] ^ r[t * l + i]);
    for (int i = 0; i < groups; i++) high[32 * i + t] = mul(high[32 * i + t], e);
  }
  psi = eq_table(psi.data(), f.row_bits), tau = eq_table(tau.data(), 4);
  for (auto &p : f.slots) weight[p.hi] ^= mul(psi[p.row], dot(&high[32 * p.group], &G[32 * p.half], 32));
  tick("symbols");
  // 3, 4. the fold; h_0 and y'_0 follow from the verifier's checks
  if (!weight[0] || !tau[0]) throw Refuse("zero weight");
  if (w) memcpy(h.data(), B.data(), 16 * k1);
  ch.io(&h[1], 16 * k1 - 16);
  if (!w || cheat.adjust >= 0) h[0] = mul(v ^ dot(&weight[1], &h[1], k1 - 1), inv(weight[0]));
  ch.step(h.data(), 16 * k1, ground_bits(2 * k1 + 6));
  K zeta = fold_point(ch.coin(0)), yp[32] = {};
  auto at_zeta = basis_at(zeta, m - 4);
  for (int i = 0; w && i < 16; i++) yp[i] = dot(&folded[i * k1], at_zeta.data(), k1);
  ch.io(yp + 1, 240);
  if (!w || cheat.adjust >= 0) yp[0] = mul(dot(h.data(), at_zeta.data(), k1) ^ dot(&tau[1], yp + 1, 15), inv(tau[0]));
  ch.step(yp, 256, s.g2);
  vector<K> gamma = ch.squeeze(GAMMA, s.eta * (nl + 16)), quotient(32 * s.eta);
  for (int e = 0; e < s.eta; e++) { // gamma' y' = low part + X_16 quotient
    K a[32] = {}, b[32];
    memcpy(a, &gamma[e * (nl + 16) + nl], 256), memcpy(b, yp, 512), fft(a, 5), fft(b, 5);
    for (int i = 0; i < 32; i++) a[i] = mul(a[i], b[i]);
    ifft(a, 5), memcpy(&quotient[32 * e], a + 16, 256);
  }
  vector<u32> z(s.eta * (k - 1));
  if (w) {
    vector<K> R(size), Y(size), d(size);
    for (int e = 0; e < k; e++) R[e] = folded[e % 16 * k1 + e / 16];
    memcpy(Y.data(), yp, 256), fft(R.data(), m), fft(Y.data(), m);
    vector<vector<K>> value(s.eta, vector<K>(size));
    for (int e = 0; e < s.eta; e++) {
      vector<K> a(size);
      memcpy(a.data(), &gamma[e * (nl + 16) + nl], 256), fft(a.data(), m);
      memcpy(value[e].data(), &quotient[32 * e], 256), fft(value[e].data(), m);
      for (int p = 0; p < size; p++) d[p] = T.point(p >> 4) ^ zeta;
      inv_many(d.data(), size);
      for (int p = 0; p < size; p++) value[e][p] ^= mul(mul(a[p], d[p]), R[p] ^ Y[p]);
    }
#pragma omp parallel for
    for (int p = 0; p < size; p++) {
      vector<K> u(nl);
      for (int j = 0; j < nl; j++) u[j] = xi[j] ^ T.point(p);
      inv_many(u.data(), nl);
      for (int j = 0; j < nl; j++) u[j] = mul(u[j], g[j * size + p] ^ y[j]);
      for (int e = 0; e < s.eta; e++) value[e][p] ^= dot(u.data(), &gamma[e * (nl + 16)], nl);
    }
    for (int e = 0; e < s.eta; e++) {
      for (K &a : value[e]) a = T.point(T.coordinate(a));
      ifft(value[e].data(), m);
      for (int i = 0; i < k - 1; i++) z[e * (k - 1) + i] = T.coordinate(value[e][i]);
    }
    if (cheat.row >= 0) z[cheat.row % z.size()] ^= 1;
  }
  ch.io(z.data(), 4 * z.size());
  tick("fold");
  // the test at a point: sum_i pr(coefficient[e][i]) v_i = target[e]
  struct Test {
    vector<K> pack[2];
    K scale[2], rest[2], solve[4];
  };
  auto test_at = [&](u32 p, Test &t) {
    K at = T.point(p), d = inv(T.point(p >> 4) ^ zeta), lead[4] = {1, 0, 0, 1};
    auto X = basis_at(at, m);
    vector<K> u(nl), a(nl);
    for (int j = 0; j < nl; j++) u[j] = xi[j] ^ at;
    inv_many(u.data(), nl);
    for (int e = 0; e < s.eta; e++) {
      const K *gm = &gamma[e * (nl + 16)];
      for (int j = 0; j < nl; j++) a[j] = mul(u[j], gm[j]);
      t.pack[e].resize(packs);
      for (int i = 0; i < packs; i++) t.pack[e][i] = dot(a.data(), &power[i * nl], nl);
      t.scale[e] = mul(d, dot(gm + nl, X.data(), 16));
      t.rest[e] = dot(a.data(), y.data(), nl) ^ mul(t.scale[e], dot(yp, X.data(), 16)) ^ dot(&quotient[32 * e], X.data(), 16);
      for (int i = 0; i < k - 1; i++) t.rest[e] ^= mul(X[i], T.point(z[e * (k - 1) + i]));
      for (int i = 0; i < s.eta; i++) lead[2 * e + i] = T.point(T.coordinate(mul(t.pack[e][0], K(1) << i) ^ mul(t.scale[e], psi[i])));
    }
    K det = inv(mul(lead[0], lead[3]) ^ mul(lead[1], lead[2]));
    for (int i = 0; i < 4; i++) t.solve[i] = mul(det, lead[i % 3 ? i : 3 - i]);
    return det != 0;
  };
  vector<u32> pos(s.q);
  vector<Test> test(s.q);
  auto good = [&](const u64 *out) {
    for (int i = 0; i < s.q; i++) {
      pos[i] = out[4 + i / 2] >> 32 * (i & 1) & ((1u << s.position_bits()) - 1);
      if (pos[i] >> s.height >= u32(s.tops) || std::count(&pos[0], &pos[i], pos[i])) return false;
    }
    if (w && s.cap && siblings(s, pos, [](int, u32) {}) > s.cap) return false;
    for (int i = 0; i < s.q; i++)
      if (!test_at(pos[i], test[i])) return false;
    return true;
  };
  ch.step(z.data(), 4 * z.size(), s.gq, 0, good);
  if (!w && !good(ch.out)) throw Refuse("bad positions");
  tick("positions");
  // 5. the columns, less the eta symbols that the tests determine, and the paths
  vector<vector<u32>> column(s.q, vector<u32>(rows));
  std::map<std::pair<int, u32>, Digest> node;
  for (int i = 0; i < s.q; i++) {
    auto &col = column[i];
    if (w) {
      auto X = basis_at(T.point(pos[i]), m);
      for (int e = 0; e < packs; e++) {
        K a = T.unpack(dot(&packed[e * size], X.data(), k));
        memcpy(&col[4 * e], &a, 16);
      }
      auto p = table->path(pos[i]);
      for (int h = 0, a = s.arity(); h < s.height; h += a)
        for (int j = 0; j < 1 << a; j++) node[{h, (pos[i] >> h >> a << a) + j}] = p[(h / a << a) + j];
      for (int j = 0; j < s.tops; j++) node[{s.height, j}] = table->roots()[j];
    }
    ch.io(&col[s.eta], 4 * (rows - s.eta));
    if (w) continue;
    K sum = 0, target[2] = {};
    vector<K> V(packs);
    for (int j = 0; j < rows; j++) sum ^= mul(psi[j], T.point(col[j]));
    for (int e = 0; e < packs; e++) memcpy(&V[e], &col[4 * e], 16), V[e] = T.embed(V[e]);
    for (int e = 0; e < s.eta; e++)
      target[e] = T.point(T.coordinate(dot(V.data(), test[i].pack[e].data(), packs) ^ mul(test[i].scale[e], sum) ^ test[i].rest[e]));
    for (int e = 0; e < s.eta; e++) col[e] = T.coordinate(mul(test[i].solve[2 * e], target[0]) ^ mul(test[i].solve[2 * e + 1], target[1]));
    node[{0, pos[i]}] = hash_column(ch.slice, pos[i], (u64 *)col.data(), rows / 2);
  }
  tick("columns");
  int done = 0;
  auto climb = [&](int h) { // the verifier computes the opened nodes up to height h
    for (int a = s.arity(); done < h && !w; done += a)
      for (u32 p : pos) {
        Digest child[4];
        for (int j = 0; j < 1 << a; j++) child[j] = node.at({done, (p >> done >> a << a) + j});
        node[{done + a, p >> (done + a)}] = hash_node(ch.slice, done + a, p >> (done + a), child, 1 << a);
      }
  };
  siblings(s, pos, [&](int h, u32 i) { climb(h), ch.io(&node[{h, i}], 32); });
  climb(s.height);
  for (int i = 0; i < s.q; i++) {
    ch.keep(column[i].data(), 4 * rows);
    for (int h = 0, a = s.arity(); h < s.height; h += a) // the path's own node first, swapped into place bit by bit
      for (int j = 1; j < 1 << a; j++) ch.keep(&node[{h, pos[i] >> h ^ j}], 32);
  }
  if (!w) {
    vector<Digest> roots;
    for (int j = 0; j < s.tops; j++) roots.push_back(node.at({s.height, j}));
    first = open(roots), ch.nonces.at = first.nonces.at;
    if (memcmp(first.out, &state, 32)) throw Refuse("the roots do not give the state");
  } else
    for (size_t n = first.nonces.n; n--;) ch.nonces.put(first.nonces.get(1), 1);
  ch.record.insert(ch.record.begin(), first.record.begin(), first.record.end());
  ch.hashes += first.hashes;
  tick("paths");
}
} // namespace

// The wire ends in the nonces' bits, a 1 and zeros to fill the byte, and the number of those bytes.
Proof prove(const Format &f, const Witness &w, const u64 *x, Tamper t, std::map<std::string, double> *log) {
  Transcript ch(true, f.s.slice());
  ch.wrong_element = t.element, ch.unground = t.unground;
  run(f, &w, x, ch, t, log);
  ch.nonces.put(1, 1);
  ch.wire.insert(ch.wire.end(), ch.nonces.b.begin(), ch.nonces.b.end()), ch.wire.push_back(ch.nonces.b.size());
  if (log) (*log)["nonces B"] += ch.nonces.b.size() + 1, (*log)["ground"] += ch.hashes;
  return {ch.wire, ch.record};
}
vector<u8> verify(const Format &f, const u64 *x, const vector<u8> &wire) {
  Transcript ch(false, f.s.slice());
  if (wire.empty() || wire.back() + 1u > wire.size() || wire.size() >> 17) throw Refuse("length");
  ch.wire.assign(wire.begin(), wire.end() - 1 - wire.back());
  ch.nonces.b.assign(wire.end() - 1 - wire.back(), wire.end() - 1), ch.nonces.n = 8 * wire.back();
  run(f, nullptr, x, ch, {}, nullptr);
  size_t spare = ch.nonces.n - ch.nonces.at;
  if (ch.at != ch.wire.size() || spare < 1 || spare > 8 || ch.nonces.get(spare) != 1) throw Refuse("trailing bits");
  return ch.record;
}
} // namespace wrap
