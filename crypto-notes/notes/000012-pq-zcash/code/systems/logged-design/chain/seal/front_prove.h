// front_prove.h: the prover's messages in steps 1 to 3 (CloserFrontWords.lean), from the inputs of all calls.
#pragma once
#include <sys/mman.h>
#include "front.h"
namespace seal {
/// A large array of field elements, zero at first.
struct Buffer {
  F* p = nullptr; size_t n = 0;
  Buffer() {}
  explicit Buffer(size_t n) : n(n) {
    p = (F*)mmap(0, 16 * n + 64, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) throw std::bad_alloc();
    madvise(p, 16 * n, MADV_HUGEPAGE);
  }
  Buffer(Buffer&& o) { *this = std::move(o); }
  Buffer& operator=(Buffer&& o) { std::swap(p, o.p); std::swap(n, o.n); return *this; }
  ~Buffer() { if (p) munmap(p, 16 * n + 64); }
  F& operator[](size_t i) const { return p[i]; }
};
/// Runs f(i, s) for i < n, where s is scratch of the thread, and then join(s) for each thread in turn.
template <class Scratch, class Fn, class Join> void parallelWith(size_t n, Fn f, Join join) {
  size_t t = std::max<size_t>(1, std::min<size_t>(threads, n)); std::vector<Scratch> s(t); std::atomic<size_t> next{0};
  parallel(t, [&](size_t k) { for (size_t i; (i = next++) < n;) f(i, s[k]); });
  for (auto& x : s) join(x);
}
/// a <- a + x (a + b), written to o
inline void line(F* o, const F* a, const F* b, F x, size_t n) {
  F4 k = spread4(x); size_t i = 0;
  for (; i + 4 <= n; i += 4) { F4 u = load4(a + i); store4(o + i, add4(u, mul4(k, add4(u, load4(b + i))))); }
  for (; i < n; i++) o[i] = a[i] + x * (a[i] + b[i]);
}
/// the inner product of a + b and c + d
inline F dotOfSums(const F* a, const F* b, const F* c, const F* d, size_t n) {
  Sum4 s; size_t i = 0;
  for (; i + 4 <= n; i += 4) s.add(add4(load4(a + i), load4(b + i)), add4(load4(c + i), load4(d + i)));
  F r = s.total();
  for (; i < n; i++) r += (a[i] + b[i]) * (c[i] + d[i]);
  return r;
}

inline F4 gather4(const F* x, const u32* at) {
  return _mm512_inserti64x4(_mm512_inserti64x4(_mm512_setzero_si512(), _mm256_set_m128i(x[at[1]].v, x[at[0]].v), 0), _mm256_set_m128i(x[at[3]].v, x[at[2]].v), 1);
}
/// Word j of a[i] changes places with word i of a[j].
inline void transposeLanes(Lanes* a) {
  for (int s = 1; s < 8; s *= 2) for (int i = 0; i < 8; i++) if (!(i & s)) {
    Lanes x = a[i], y = a[i + s], m = {0, 1, 2, 3, 4, 5, 6, 7}, up = (m & s) != 0;
    a[i] = __builtin_shuffle(x, y, m + (up & (8 - s))); a[i + s] = __builtin_shuffle(x, y, m + 8 - (~up & (8 - s)));
  }
}

/// Eight states side by side: lanes 2 i and 2 i + 1 of the result are lane i of In and of Out.
inline void inAndOut(const State* const* s, Lanes* lanes) {
  Lanes a[25], at; for (int u = 0; u < 8; u++) at[u] = u64(s[u]);
  for (int i = 0; i < 25; i++) lanes[2 * i] = a[i] = (Lanes)_mm512_i64gather_epi64((__m512i)(at + 8 * i), nullptr, 1);
  for (int r = 0; r < 12; r++) {
    Lanes c[5], d[5], b[25];
    #pragma GCC unroll 5
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    #pragma GCC unroll 5
    for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ (c[(x + 1) % 5] << 1 | c[(x + 1) % 5] >> 63);
    #pragma GCC unroll 25
    for (int j = 0; j < 25; j++) { int x = (j % 5 + 3 * (j / 5)) % 5, i = x + 5 * (j % 5); Lanes t = a[i] ^ d[x]; b[j] = RO[i] ? t << RO[i] | t >> (64 - RO[i]) : t; }
    #pragma GCC unroll 25
    for (int j = 0; j < 25; j++) a[j] = b[j] ^ (~b[j / 5 * 5 + (j + 1) % 5] & b[j / 5 * 5 + (j + 2) % 5]);
    a[0] ^= RC[r];
  }
  for (int i = 0; i < 25; i++) lanes[2 * i + 1] = a[i];
}
/// Weights of states, eight at a time, as bit matrices: matrix o sends a byte with one bit per state to byte o of the weighted sum.
inline std::vector<u64> bitMatrices(const F* e, size_t n) {
  std::vector<u64> M((n + 63) / 64 * 128);
  for (size_t u = 0; u < n; u++) for (int i = 0; i < 128; i++) if (e[u].bit(i)) M[u / 8 * 16 + i / 8] |= 1ULL << (8 * (7 - i % 8) + u % 8);
  return M;
}
/// out[64 lane + z] (+)= the sum of the weights of those of 64 states that have bit z of the lane set.
inline void foldBits(const State* const* s, const u64* M, F* out, bool add) {
  static const struct Orders { alignas(64) u8 bytes[64], bits[64];
    Orders() { for (int p = 0; p < 64; p++) bytes[p] = 8 * (7 - p % 8) + p / 8, bits[p] = 4 * (p % 16) + p / 16; } } order;
  const __m512i unit = _mm512_set1_epi64(0x8040201008040201), bytes = _mm512_load_si512(order.bytes), bits = _mm512_load_si512(order.bits);
  Lanes T[8][50];
  for (int g = 0; g < 8; g++) {
    inAndOut(s + 8 * g, T[g]);
    for (int q = 0; q < 50; q++) T[g][q] = (Lanes)_mm512_permutexvar_epi8(bits, _mm512_gf2p8affine_epi64_epi8(unit, _mm512_permutexvar_epi8(bytes, (__m512i)T[g][q]), 0));
  }
  for (int q = 0; q < 50; q++) {
    __m512i a[16], b[16];
    #pragma GCC unroll 16
    for (int o = 0; o < 16; o++) a[o] = _mm512_setzero_si512();
    for (int g = 0; g < 8; g += 2) {
      #pragma GCC unroll 16
      for (int o = 0; o < 16; o++) a[o] = _mm512_ternarylogic_epi64(a[o], _mm512_gf2p8affine_epi64_epi8((__m512i)T[g][q], _mm512_set1_epi64(M[16 * g + o]), 0),
        _mm512_gf2p8affine_epi64_epi8((__m512i)T[g + 1][q], _mm512_set1_epi64(M[16 * g + 16 + o]), 0), 0x96);
    }
    #pragma GCC unroll 2
    for (int pass = 0; pass < 2; pass++) {   // four perfect shuffles transpose 16 x 16 bytes
      #pragma GCC unroll 8
      for (int i = 0; i < 8; i++) b[2 * i] = _mm512_unpacklo_epi8(a[i], a[i + 8]), b[2 * i + 1] = _mm512_unpackhi_epi8(a[i], a[i + 8]);
      #pragma GCC unroll 8
      for (int i = 0; i < 8; i++) a[2 * i] = _mm512_unpacklo_epi8(b[i], b[i + 8]), a[2 * i + 1] = _mm512_unpackhi_epi8(b[i], b[i + 8]);
    }
    #pragma GCC unroll 16
    for (int k = 0; k < 16; k++) store4(out + 64 * q + 4 * k, add ? add4(a[k], load4(out + 64 * q + 4 * k)) : a[k]);
  }
}

class Prover : public Side {
  Writer& out; const State* In; u64 J;
  const State* stateAt(u64 site) const { return site < J ? In + site : &IDLE; }
  Vec coins(int bits, int n) override { return out.round(bits, n); }
  F exchange(F m0, F m1) { F m[2] = {m0, m1}; out.send(m, 2); return out.round(6, 1)[0]; }

  // ---- step 2
  struct Held { Vec phi, A, B; Buffer rows; };   // phi: what each record adds to the claim; the factors at the point; those of every record
  std::vector<Held> held; Unit* first = nullptr; Vec A, B;
  Held& of(Unit& u) { return held[&u - first]; }
  struct Scratch { Vec X, a, b; std::vector<u64> lanes; F m0, m1; };
  void begin(std::vector<Unit>& us) override {
    first = us.data(); held.resize(us.size());
    for (auto& u : us) if (u.c->stacked() && !u.G.linear) {
      u.words.resize(u.count); of(u).phi.assign(u.count + 1, 0);
      parallel(u.count, [&](size_t i) { u.item(i).words(u.nu.data(), u.words[i]); });
    }
  }
  /// The two factors of every entry of depth d, for record i. With a second record j, at depth 1, where the factors are affine: their sums over the two.
  void factors(const Unit& u, int d, size_t i, Scratch& s, F* a, F* b, size_t j = NOL) const {
    const Cone& C = u.m.cone[d]; u32 nc = u.G.P.ncall; bool two = j != NOL;
    s.X.resize(C.size()); s.lanes.resize(50 * (nc + 9)); s.b.resize(C.other.size() + 4); u64* L = s.lanes.data(); F *X = s.X.data(), *x = X + 1;
    for (u32 c = 0; c < nc; c += 8) {
      const State* p[8]; Lanes t[56], y[50];
      for (int k = 0; k < 8; k++) p[k] = stateAt(u.site(i) + c + k);
      inAndOut(p, t);
      if (two) { for (int k = 0; k < 8; k++) p[k] = stateAt(u.site(j) + c + k); inAndOut(p, y); for (int q = 0; q < 50; q++) t[q] ^= y[q]; }
      for (int q = 48; q >= 0; q -= 8) { transposeLanes(t + q); for (int k = 0; k < 8; k++) memcpy(L + 50 * (c + k) + q, t + q + k, 64); }   // what spills is overwritten
    }
    L[50 * nc] = 0;
    for (u32 w : C.constants) *x++ = two ? F() : u.scalar[w];
    for (u32 w : C.constants) *x++ = u.scalar[w];
    auto word = [&](size_t r, std::pair<u32, u32> k) { const Vec& v = u.words[r][k.first]; return k.second < v.size() ? v[k.second] : F(); };
    for (auto k : C.words) *x++ = two ? word(i, k) + word(j, k) : word(i, k);
    for (auto& v : C.views) *x++ = (*v.low)(L[v.lanes[0]] ^ L[v.lanes[1]]) + (*v.high)(L[v.lanes[2]] ^ L[v.lanes[3]]);
    u32 xs = 0, ls = 0, ps = 0;
    for (auto& q : C.sums) {
      F y = two ? F() : q.kc;
      for (; xs < q.xs; xs++) y += X[C.xs[xs]];
      if (ls + 4 <= q.ls) { Sum4 t; for (; ls + 4 <= q.ls; ls += 4) t.add(gather4(X, &C.ls[ls]), load4(&C.coefficients[ls])); y += t.total(); }
      for (; ls < q.ls; ls++) y += C.coefficients[ls] * X[C.ls[ls]];
      for (; ps < q.ps; ps += 2) y += X[C.ps[ps]] * X[C.ps[ps + 1]];
      *x++ = y;
    }
    size_t n = C.other.size(), t = 0; F* z = s.b.data();
    for (; t + 4 <= n; t += 4) store4(z + t, mul4(gather4(X, &C.other[t]), load4(&u.cofactor[t])));
    for (; t < n; t++) z[t] = X[C.other[t]] * u.cofactor[t];
    auto& E = u.m.entries[d];
    for (size_t k = 0; k < E.size(); k++) { F y; for (u32 e = E[k].from; e < E[k].to; e++) y += z[e]; a[k] = X[C.pivot[k]]; b[k] = y; }
  }
  F records(Unit& u, int d, F k, F v) override {
    if (!u.c->stacked() || u.G.linear) return v;
    Held& h = of(u); size_t n = u.m.entries[d].size(), count = u.count;
    for (size_t i = 0; i < count; i++) h.phi[i] += k;
    if (!n) return v;
    // Above depth 1, h.rows keeps the factors of every record. At depth 1 they are long, so rows takes their sums over each pair of records first.
    bool keep = d > 1; size_t pairs = (count + 1) / 2; Buffer rows(2 * pairs * n); Vec phi = h.phi, q(pairs), zero(n);
    if (keep) { h.rows = Buffer(4 * pairs * n); parallelWith<Scratch>(count, [&](size_t i, Scratch& s) { factors(u, d, i, s, &h.rows[2 * i * n], &h.rows[(2 * i + 1) * n]); }, [](Scratch&) {}); }
    size_t step = 1;
    for (size_t t = 0; t < u.r.size(); t++, count = pairs, pairs = (pairs + 1) / 2) {
      auto row = [&](size_t i, int j) { return i < count ? &rows[(2 * i * step + j) * n] : zero.data(); };
      parallelWith<Scratch>(pairs, [&](size_t p, Scratch& s) {
        if (t) q[p] = dotOfSums(row(2 * p, 0), row(2 * p + 1, 0), row(2 * p, 1), row(2 * p + 1, 1), n);
        else if (keep) { const F* x = &h.rows[4 * p * n]; q[p] = dotOfSums(x, x + 2 * n, x + n, x + 3 * n, n); }
        else { F* x = &rows[2 * p * n]; factors(u, d, 2 * p, s, x, x + n, 2 * p + 1 < count ? 2 * p + 1 : NOL); q[p] = dot(x, x + n, n); }
      }, [](Scratch&) {});
      Vec e = eqt(u.r.data() + t + 1, 1, u.r.size() - t - 1); F m0, m1; phi.resize(count); phi.resize(2 * pairs);
      for (size_t p = 0; p < pairs; p++) m1 += e[p] * q[p], m0 += e[p] * (phi[2 * p] + phi[2 * p + 1]);
      F x = exchange(m0 + m1, m1); v = afterEq(v, u.r[t], m0 + m1, m1, x); u.r[t] = x;
      for (size_t p = 0; p < pairs; p++) phi[p] = phi[2 * p] + x * (phi[2 * p] + phi[2 * p + 1] + q[p] + x * q[p]);
      parallelWith<Scratch>(pairs, [&](size_t p, Scratch& s) {
        if (t) { for (int j = 0; j < 2; j++) line(row(2 * p, j), row(2 * p, j), row(2 * p + 1, j), x, n); return; }
        F* y = &rows[2 * p * n];
        if (keep) { line(y, &h.rows[4 * p * n], &h.rows[(4 * p + 2) * n], x, 2 * n); return; }
        s.a.resize(2 * n); factors(u, d, 2 * p, s, &s.a[0], &s.a[n]); F4 c = spread4(x); size_t i = 0;
        for (; i + 4 <= 2 * n; i += 4) store4(y + i, add4(load4(&s.a[i]), mul4(c, load4(y + i))));
        for (; i < 2 * n; i++) y[i] = s.a[i] + x * y[i];
        for (i = 2 * p; i < std::min(count, 2 * p + 2); i++) u.words[i] = Words();
      }, [](Scratch&) {});
      if (t) step *= 2;
    }
    h.A.assign(&rows[0], &rows[n]); h.B.assign(&rows[n], &rows[2 * n]); return v;
  }
  void beginCross(std::vector<Unit>& us, int d, size_t n) override {
    A.assign(n, 0); B.assign(n, 0);
    parallelWith<Scratch>(us.size(), [&](size_t i, Scratch& s) {
      Unit& u = us[i]; if (u.m.entries[d].empty()) return;
      if (!u.shared) factors(u, d, 0, s, &A[u.off], &B[u.off]);
      else std::copy(of(u).A.begin(), of(u).A.end(), &A[u.off]), std::copy(of(u).B.begin(), of(u).B.end(), &B[u.off]);
    }, [](Scratch&) {});
  }
  Vec crossWords(size_t n) override { size_t h = (n + 1) / 2; Vec m{dot(&A[0], &B[h], n - h), dot(&A[h], &B[0], n - h)}; out.send(m); return m; }
  void crossCoin(size_t n, F y) override {
    size_t h = (n + 1) / 2; scale(&A[h], &A[h], y, n - h); scale(&B[0], &B[0], y, h);
    for (size_t j = h; j < n; j++) A[j - h] += A[j], B[j - h] += B[j];
  }
  Vec closingWords(size_t n) override { Vec m(A.begin(), A.begin() + n); out.send(m); return m; }
  void endCross(Unit& u, int d, const F* alpha, const F* beta) override {
    size_t n = u.m.entries[d].size(); if (d < 2 || !n || !u.shared) return;
    Held& h = of(u); F c = dot(alpha, beta, n);
    parallel(u.count, [&](size_t i) { h.phi[i] += c + dotOfSums(&h.rows[2 * i * n], beta, &h.rows[(2 * i + 1) * n], alpha, n); });
    h.rows = Buffer();
  }

  // ---- step 3. The first six rounds fold each block of 64 sites; the others fold blocks, as vectors of 3,200 weights and values.
  static constexpr size_t WIDE = 3200;
  /// Rows a, b of one width; a round pairs rows 2 i step and (2 i + 1) step.
  struct Table { size_t width, rows; F *a, *b; };
  static void message(const Table& t, size_t i, size_t j, F& m0, F& m1) {
    size_t w = t.width; m0 += dot(t.a + i * w, t.b + i * w, w); m1 += dotOfSums(t.a + i * w, t.a + j * w, t.b + i * w, t.b + j * w, w);
  }
  static void fold(const Table& t, size_t i, size_t j, F x) { size_t w = t.width; line(t.a + i * w, t.a + i * w, t.a + j * w, x, w); line(t.b + i * w, t.b + i * w, t.b + j * w, x, w); }
  /// A stacked class: its weights by call, and the bits of its calls summed over the records.
  struct Stack { Unit* u; Vec e; Buffer a, b; size_t s; };
  /// A block of thin sites, on the keys that its views use.
  struct Block { std::vector<u32> keys; Vec a, b; };
  struct Record { u64 site; const Circuit* G; const F* t; F e; };
  struct Loose { Vec a, x, y; std::vector<u32> at; Lanes lanes[8][50]; F m0, m1; u64 lane(int c, int q) const { return lanes[c / 8][q][c % 8]; } };
  /// The weights of a block's 64 sites by key, and their lanes.
  void weigh(const std::vector<Record>& rs, u64 site, Block& k, Loose& s) const {
    size_t from = std::upper_bound(rs.begin(), rs.end(), site, [](u64 x, const Record& r) { return x < r.site; }) - rs.begin() - 1;
    auto each = [&](auto f) {
      for (size_t i = from; i < rs.size() && rs[i].site < site + 64; i++) {
        const Record& r = rs[i]; u64 a = std::max(site, r.site), b = std::min(site + 64, r.site + r.G->P.ncall);
        for (u64 c = a; c < b; c++) for (u32 j = r.G->callStart[c - r.site]; j < r.G->callStart[c - r.site + 1]; j++) f(c - site, r, r.G->byCall[j]);
      }
    };
    s.at.assign(50 * knownHalves.size(), NOL);
    if (k.keys.empty()) {
      each([&](u64, const Record& r, u32 f) { s.at[r.G->features[f].key] = 0; });
      for (u32 x = 0; x < s.at.size(); x++) if (!s.at[x]) k.keys.push_back(x);
    }
    size_t w = k.keys.size(); for (u32 i = 0; i < w; i++) s.at[k.keys[i]] = i;
    s.a.assign(64 * w, 0);
    each([&](u64 c, const Record& r, u32 f) { s.a[c * w + s.at[r.G->features[f].key]] = r.e == F(1) ? r.t[f] : r.e * r.t[f]; });
    for (int g = 0; g < 8; g++) { const State* p[8]; for (int j = 0; j < 8; j++) p[j] = stateAt(site + 8 * g + j); inAndOut(p, s.lanes[g]); }
  }
  struct Sums { F m0, m1; };
  Front sites(std::vector<Unit>& us, int l, F v) override {
    for (auto& u : us) if (u.shared) v += publicPart(u);
    timer.lap(WORDS);
    Front f; std::vector<Stack> stacks; std::vector<Record> thin; std::vector<Vec> weights(us.size()); u64 edge = 0, end = 0;
    parallel(us.size(), [&](size_t i) { weights[i] = us[i].featureWeights(); });
    for (size_t i = 0; i < us.size(); i++) {
      Unit& u = us[i]; Vec e = u.eq(); end = std::max(end, u.site(u.count));
      if (!u.c->stacked()) { for (size_t j = 0; j < u.count; j++) thin.push_back({u.site(j), &u.G, weights[i].data(), e[j]}); continue; }
      size_t s = u.c->stride(); edge = std::max(edge, u.site(u.count)); stacks.push_back({&u, e, Buffer(s * WIDE), Buffer(s * WIDE), s});
      Stack& k = stacks.back(); auto M = bitMatrices(e.data(), u.count);
      parallel(s, [&](size_t c) {
        if (c < u.G.P.ncall) for (u32 j = u.G.callStart[c]; j < u.G.callStart[c + 1]; j++) { u32 x = u.G.byCall[j]; spreadKey(u.G.features[x].key, weights[i][x], &k.a[c * WIDE]); }
        for (size_t r = 0; r < u.count; r += 64) {
          const State* p[64]; for (size_t j = 0; j < 64; j++) p[j] = r + j < u.count ? In + u.site(r + j) + c : &IDLE;
          foldBits(p, &M[2 * r], &k.b[c * WIDE], r > 0);
        }
      });
    }
    std::sort(thin.begin(), thin.end(), [](const Record& a, const Record& b) { return a.site < b.site; });
    size_t blocks = (end + 63) / 64, firstThin = edge / 64; std::vector<Block> loose(blocks - firstThin);
    for (int t = 0; t < 6; t++) {
      F m0, m1; size_t step = size_t(1) << t; auto join = [&](auto& s) { m0 += s.m0; m1 += s.m1; };
      for (auto& k : stacks) parallelWith<Sums>(k.s / (2 * step), [&](size_t p, Sums& s) { message({WIDE, 0, k.a.p, k.b.p}, 2 * p * step, (2 * p + 1) * step, s.m0, s.m1); }, join);
      parallelWith<Loose>(loose.size(), [&](size_t j, Loose& s) {
        Block& k = loose[j];
        if (t) { for (size_t i = 0; i < 32; i += step) message({k.keys.size(), 0, k.a.data(), k.b.data()}, i, i + step / 2, s.m0, s.m1); return; }
        weigh(thin, edge + 64 * j, k, s); size_t w = k.keys.size();
        for (int side = 0; side < 2; side++) {
          s.x.clear(); s.y.clear();
          for (int c = 0; c < 64; c += 2) for (size_t i = 0; i < w; i++) {
            F a = s.a[c * w + i]; if (side) a += s.a[(c + 1) * w + i];
            if (a.zero()) continue;
            u32 q = k.keys[i] % 50; s.x.push_back(a); s.y.push_back((*knownHalves[k.keys[i] / 50])(s.lane(c, q) ^ (side ? s.lane(c + 1, q) : 0)));
          }
          (side ? s.m1 : s.m0) += dot(s.x.data(), s.y.data(), s.x.size());
        }
      }, join);
      F x = exchange(m0, m1); v = afterSum(v, m0, m1, x); f.r.push_back(x);
      for (auto& k : stacks) parallel(k.s / (2 * step), [&](size_t p) { fold({WIDE, 0, k.a.p, k.b.p}, 2 * p * step, (2 * p + 1) * step, x); });
      parallelWith<Loose>(loose.size(), [&](size_t j, Loose& s) {
        Block& k = loose[j]; size_t w = k.keys.size();
        if (t) { for (size_t i = 0; i < 32; i += step) fold({w, 0, k.a.data(), k.b.data()}, i, i + step / 2, x); return; }
        weigh(thin, edge + 64 * j, k, s); k.a.resize(32 * w); k.b.resize(32 * w); s.x.resize(w); s.y.resize(w);
        for (int c = 0; c < 64; c += 2) {
          for (size_t i = 0; i < w; i++) { const Half& h = *knownHalves[k.keys[i] / 50]; u32 q = k.keys[i] % 50; s.x[i] = h(s.lane(c, q)); s.y[i] = h(s.lane(c + 1, q)); }
          line(&k.a[c / 2 * w], &s.a[c * w], &s.a[(c + 1) * w], x, w); line(&k.b[c / 2 * w], s.x.data(), s.y.data(), x, w);
        }
      }, [](Loose&) {});
    }
    // The weights of block j are a factor times a vector.
    Buffer thinWeights(loose.size() * WIDE); std::vector<std::pair<F, const F*>> weight(blocks);
    parallel(loose.size(), [&](size_t j) {
      for (size_t i = 0; i < loose[j].keys.size(); i++) spreadKey(loose[j].keys[i], loose[j].a[i], &thinWeights[j * WIDE]);
      weight[firstThin + j] = {1, &thinWeights[j * WIDE]}; loose[j] = Block();
    });
    for (auto& k : stacks) {
      k.b = Buffer();
      for (size_t i = 0; i < k.u->count; i++) for (size_t j = 0; j < k.s / 64; j++) weight[k.u->site(i) / 64 + j] = {k.e[i], &k.a[64 * j * WIDE]};
    }
    // For many blocks, k rounds are answered from the values of a polynomial on {0, 1, infinity}^k, so that only one row in 2^k is stored.
    int k = std::clamp(lg(blocks) - 11, 0, 3); size_t group = size_t(1) << k, rows = (blocks + group - 1) / group;
    auto values = [&](size_t j, const u64* M, F* o, bool add) { const State* p[64]; for (int i = 0; i < 64; i++) p[i] = stateAt(64 * j + i); foldBits(p, M, o, add); };
    if (k) {
      int grid = 1; for (int i = 0; i < k; i++) grid *= 3;
      struct Grid { Vec b; Sum4 s[27]; }; Vec Q(grid), low = eqt(f.r.data(), 1, 6); auto M = bitMatrices(low.data(), 64);
      parallelWith<Grid>(rows, [&](size_t g, Grid& s) {
        s.b.resize(group * WIDE);
        for (size_t j = 0; j < group; j++) values(g * group + j, M.data(), &s.b[j * WIDE], false);
        for (size_t o = 0; o < WIDE; o += 4) {
          F4 a[27], b[27];
          for (size_t j = 0; j < group; j++) {
            int at = (j & 1) + 3 * (j >> 1 & 1) + 9 * (j >> 2); size_t x = g * group + j;
            a[at] = x < blocks ? mul4(spread4(weight[x].first), load4(weight[x].second + o)) : _mm512_setzero_si512(); b[at] = load4(&s.b[j * WIDE + o]);
          }
          for (int v = 0, p = 1; v < k; v++, p *= 3) for (int hi = 0; hi < 1 << (k - 1 - v); hi++) for (int lo = 0; lo < p; lo++) {
            int at = lo + 3 * p * ((hi & 1) + 3 * (hi >> 1)); a[at + 2 * p] = add4(a[at], a[at + p]); b[at + 2 * p] = add4(b[at], b[at + p]);
          }
          for (int i = 0; i < grid; i++) s.s[i].add(a[i], b[i]);
        }
      }, [&](Grid& s) { for (int i = 0; i < grid; i++) Q[i] += s.s[i].total(); });
      for (int t = 0; t < k; t++) {
        F m0, m1; int left = k - 1 - t;
        for (int hi = 0; hi < 1 << left; hi++) { int at = 3 * ((hi & 1) + 3 * (hi >> 1)); m0 += Q[at]; m1 += Q[at + 2]; }
        F x = exchange(m0, m1); v = afterSum(v, m0, m1, x); f.r.push_back(x); grid /= 3;
        for (int i = 0; i < grid; i++) Q[i] = Q[3 * i] + x * (Q[3 * i] + Q[3 * i + 1] + Q[3 * i + 2] + x * Q[3 * i + 2]);
      }
    }
    // One row more holds idle sites: no weight, and the bits of the idle call.
    Buffer a((rows + 1) * WIDE), b((rows + 1) * WIDE); Table T{WIDE, rows, a.p, b.p};
    {
      Vec all = eqt(f.r.data(), 1, 6 + k), high = eqt(f.r.data() + 6, 1, k); auto M = bitMatrices(all.data(), all.size());
      parallel(rows, [&](size_t g) {
        for (size_t j = 0; j < group; j++) {
          size_t x = g * group + j; values(x, &M[128 * j], &b[g * WIDE], j > 0);
          if (x >= blocks) continue;
          F4 c = spread4(high[j] * weight[x].first);
          for (size_t o = 0; o < WIDE; o += 4) store4(&a[g * WIDE + o], add4(load4(&a[g * WIDE + o]), mul4(c, load4(weight[x].second + o))));
        }
      });
      State o = perm(IDLE);
      for (size_t n = 0; n < WIDE; n++) b[rows * WIDE + n] = F(((n / 64 % 2 ? o : IDLE)[n / 128] >> (n % 64)) & 1);
    }
    size_t step = 1;
    for (size_t count = rows; int(f.r.size()) < l; count = (count + 1) / 2, step *= 2) {
      auto mate = [&](size_t p) { return 2 * p + 1 < count ? (2 * p + 1) * step : rows; };
      F m0, m1; parallelWith<Sums>((count + 1) / 2, [&](size_t p, Sums& s) { message(T, 2 * p * step, mate(p), s.m0, s.m1); }, [&](Sums& s) { m0 += s.m0; m1 += s.m1; });
      F x = exchange(m0, m1); v = afterSum(v, m0, m1, x); f.r.push_back(x);
      parallel((count + 1) / 2, [&](size_t p) { fold(T, 2 * p * step, mate(p), x); });
    }
    f.v = dot(a.p, b.p, WIDE); holds = f.v == v; splitLanes(a.p, f); return f;
  }
 public:
  bool holds = false;   // the verifier's claim is the true one, as it is if all constraints hold
  Prover(Writer& out, const State* In, u64 J) : out(out), In(In), J(J) {}
};
inline Front proveFront(Writer& out, const std::vector<Class>& cs, const State* In, u64 J, int l, bool& holds) {
  Prover p(out, In, J); Front f = runFront(p, cs, l); holds = p.holds; return f;
}
}
