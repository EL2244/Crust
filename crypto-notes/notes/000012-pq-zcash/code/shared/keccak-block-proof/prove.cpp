// prove.cpp: the prover of steps 1 to 6.
#include <chrono>
#include "keccak_rounds.h"
#include "witness.h"
namespace block {
std::vector<std::pair<std::string, double>> timings; size_t frontBytes;
namespace {
double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
struct Clock { double t = now(); void operator()(const char* s) { double u = now(); for (auto& x : timings) if (x.first == s) { x.second += u - t; t = u; return; } timings.push_back({s, u - t}); t = u; } };
std::vector<u64> range(size_t n) { std::vector<u64> r(n); for (size_t i = 0; i < n; i++) r[i] = i; return r; }
size_t up4(size_t n) { return (n + 3) & ~size_t(3); }

/// A table on places and bits, in pieces of 64 places that lie stride apart.
struct Places { F* p; size_t stride; F* operator()(size_t place) const { return p + place / 64 * stride + place % 64 * 64; } };
/// out(p)[z] = sum over the slots i of eq(r, i) times bit z of place p
void foldTable(const Entry& e, const Part& p, const u8* table, const Vec& r, Places out) {
  size_t octets = (p.slots / 8 + 3) & ~size_t(3); Vec w = eqt(r.data(), 1, r.size()); Big<ByteMap> m(16 * octets); Big<V> acc(64 * 16);
  for (size_t o = 0; o < p.slots / 8; o++) matrices(&w[8 * o], &m[16 * o]);
  auto row = [&](size_t slot, size_t place) {
    slot = std::min<size_t>(slot, p.slots - 1); size_t unit = p.unit0 + (slot >> e.a) * p.blocks + (place >> e.b);
    return (const V*)(table + 8 * ((unit << (e.a + e.b)) + ((slot & ((1 << e.a) - 1)) << e.b) + (place & ((1 << e.b) - 1))));
  };
  for (size_t t = 0; t < p.T->places; t += 64) {
    for (size_t o = 0; o < octets; o += 4) {
      V x[4][64];
      for (int n = 0; n < 4; n++) {
        const V* q[8]; for (int s = 0; s < 8; s++) q[s] = row(8 * (o + n) + s, t);
        for (int j = 0; j < 8; j++) { V a[8]; UNROLL for (int s = 0; s < 8; s++) a[s] = q[s][j]; transposeWords(a); UNROLL for (int s = 0; s < 8; s++) x[n][8 * j + s] = slice(a[s]); }
        for (int s = 0; s < 8; s++) { const V* f = row(8 * (o + n + 4) + s, t); UNROLL for (int j = 0; j < 8; j++) _mm_prefetch(f + j, _MM_HINT_T1); }
      }
      for (int j = 0; j < 64; j++) {
        V s[16]; UNROLL for (int c = 0; c < 16; c++) s[c] = o ? acc[16 * j + c] : _mm512_setzero_si512();
        weigh(s, x[0][j], &m[16 * o], x[1][j], &m[16 * o + 16]); weigh(s, x[2][j], &m[16 * o + 32], x[3][j], &m[16 * o + 48]);
        UNROLL for (int c = 0; c < 16; c++) acc[16 * j + c] = s[c];
      }
    }
    for (int j = 0; j < 64; j++) unslice(&acc[16 * j], out(t + j));
  }
}
/// out(at)[z] += o[view] times the image of bit z
template <class Fn> void spreadReads(const Reads& x, const Weights& W, Fn out) {
  const F* o = W.o.data();
  F im[64]; int lo = 16, hi = 0;
  for (int z = 0; z < 64; z++) if (!(im[z] = W.image(x.map, 64 * x.half + z)).zero()) lo = std::min(lo, z / 4), hi = z / 4 + 1;
  for (size_t j = 0; j < x.view.size(); j++) { F4 c = spread4(o[x.view[j]]); F* p = out(x.at[j]); for (int k = lo; k < hi; k++) store4(p + 4 * k, add4(load4(p + 4 * k), mul4(c, load4(im + 4 * k)))); }
}

struct TypeProver {
  const Entry& e; const Part& p; const Type& T; const std::vector<Item>& items; Maps maps; size_t first, groups, callBlocks;   // first: the type's first block
  Cone deep, flat; Big<F> kept[4][2]; Vec value;   // the factors of depth 2 and 3 in every slot, and the claim's value there
  std::unique_ptr<Weights> W; Vec r, rc, u;
  static std::vector<u32> factors(const Type& T, int lo, int hi) {
    std::vector<u32> w;
    if (lo == 1) for (auto* f : {&T.column, &T.message, &T.modulus}) for (u32 k : f->keys) if (f == &T.message || T.G.w[f->a[k]].t != VIEW) w.push_back(f->a[k]);
    for (int d = lo; d <= hi; d++) { for (auto& g : T.level[d].groups) w.push_back(g.a); for (auto& o : T.level[d].others) w.push_back(o.wire); }
    return w;
  }
  TypeProver(const Entry& e, const Part& p, const std::vector<Item>& items, size_t first) : e(e), p(p), T(*p.T), items(items), maps(T), first(first), groups(p.slots / 16),
    callBlocks((T.calls + 15) / 16), deep(T, factors(T, 2, 3)), flat(T, factors(T, 1, 1)), value(p.slots) {}
  const Item& item(size_t i) const { return items[std::min<size_t>(i, p.records - 1)]; }
  void load(Octet& o, size_t slot) const { for (int s = 0; s < 8; s++) o.item[s] = &item(slot + s); }

  /// The committed bits, the states of the last round, and the factors of the deep products.
  void witness(u8* table, States& st) {
    for (u32 w : deep.wire) if (T.G.w[w].t == VIEW && T.weighed(T.G.w[w].map)) throw std::runtime_error("a weighed map under a deep product");
    Octet o(T, maps, deep.wire.size());
    for (int d : {2, 3}) kept[d][0].reset(p.slots * up4(T.level[d].groups.size())), kept[d][1].reset(p.slots * up4(T.level[d].others.size()));
    for (size_t m = 0; m < callBlocks; m++) for (size_t g = 0; g < groups; g++)
      st.id.push_back((p.prefix << (p.bits() - 8)) + (m << (p.slotBits - 4)) + g), st.sets.push_back(2 * std::min<size_t>(16, T.calls - 16 * m));
    for (size_t i = 0; i < p.slots; i += 8) {
      load(o, i);
      o.run([&](u32 m, const V* t) {
        V* b = st.block(first + m / 16 * groups + i / 16) + 5 * (2 * (m % 16) + i / 8 % 2);
        UNROLL for (int j = 0; j < 25; j++) _mm512_stream_si512(b + j / 5 * ROW + j % 5, slice(t[j]));
      });
      for (size_t q = 0; q < T.places; q += 8) {
        V a[8]; for (int j = 0; j < 8; j++) a[j] = q + j < T.places ? o.lane[2 * T.laneOf[q + j]] : _mm512_setzero_si512();
        transposeWords(a); size_t unit = p.unit0 + (i >> e.a) * p.blocks + (q >> e.b);
        u8* to = table + 8 * ((unit << (e.a + e.b)) + ((i & ((1 << e.a) - 1)) << e.b) + (q & ((1 << e.b) - 1)));
        UNROLL for (int s = 0; s < 8; s++) _mm512_stream_si512((V*)(to + (size_t(s) << (e.b + 3))), a[s]);
      }
      o.evaluate(deep);
      for (int d : {2, 3}) {
        auto& L = T.level[d]; size_t na = up4(L.groups.size()), nb = up4(L.others.size());
        for (size_t j = 0; j < L.groups.size(); j++) for (int s = 0; s < 8; s++) kept[d][0][(i + s) * na + j] = o.value[8 * deep.number[L.groups[j].a] + s];
        for (size_t j = 0; j < L.others.size(); j++) for (int s = 0; s < 8; s++) kept[d][1][(i + s) * nb + j] = o.value[8 * deep.number[L.others[j].wire] + s];
      }
    }
    _mm_sfence();
  }
  /// Step 2 at depth 3 or 2.
  void deepProducts(Rounds& R, int d) {
    auto& L = T.level[d]; size_t na = up4(L.groups.size()), nb = up4(L.others.size()); W->expand(d);
    Big<F> a(p.slots * na), b(p.slots * na); Nodes N(na, range(p.slots), a.p, b.p, true); Vec w(nb), t(nb);
    for (size_t j = 0; j < L.others.size(); j++) w[j] = W->product[L.others[j].product];
    memcpy((void*)a.p, kept[d][0].p, 16 * a.n);
    for (size_t i = 0; i < p.slots; i++) {
      for (size_t j = 0; j < nb; j += 4) store4(&t[j], mul4(load4(&w[j]), load4(&kept[d][1][i * nb + j])));
      for (size_t j = 0; j < L.groups.size(); j++) { F s; for (u32 k = 0; k < L.groups[j].nb; k++) s += t[L.groups[j].b0 + k]; b[i * na + j] = s; }
      N.c[i] = value[i] += dot(&a[i * na], &b[i * na], na);
    }
    N.begin(r.data(), r.size()); N.run(R);
    Vec x(size_t(1) << L.bits), y(x), A, B; for (size_t j = 0; j < L.groups.size(); j++) x[L.groups[j].at] = a[j], y[L.groups[j].at] = b[j];
    Closing c = R.close(x, y, e.fourTermClosing()); F pi = c.pi; closingWeights(c.y, c.alpha, c.gamma, A, B); Vec wa(na);
    for (size_t j = 0; j < L.groups.size(); j++) { auto& g = L.groups[j]; wa[j] = A[g.at]; for (u32 k = g.b0; k < g.b0 + g.nb; k++) w[k] *= B[g.at]; }
    for (size_t i = 0; i < p.slots; i++) value[i] = pi * value[i] + dot(wa.data(), &kept[d][0][i * na], na) + dot(w.data(), &kept[d][1][i * nb], nb);
    W->close(d, c); kept[d][0].reset(0); kept[d][1].reset(0);
  }

  /// Step 2 at depth 1. The vectors of 16 slots are made piece by piece, once for the first four rounds and once to fold them.
  enum { PIECE = 32 };
  struct Segment { size_t from, to; F factor; int kind; };   // kinds: one column's words, groups, messages, one column's modulus words
  struct Flat {
    TypeProver& P; const Type& T; Maps maps; Octet o[2]; std::vector<ColumnWords> all; const ColumnWords* cw; Big<F> messages, work; const F* msg; size_t nm; Vec nu, w;
    std::vector<u32> at; std::vector<Segment> segments; F a[16][PIECE], b[16][PIECE];
    Flat(TypeProver& P) : P(P), T(P.T), maps(T, P.W->extra), o{Octet(T, maps, P.flat.wire.size()), Octet(T, maps, P.flat.wire.size())}, work(1 << 16), nm((T.message.a.size() + 1023) & ~1023), nu(P.W->nu(P.W->scale)) {
      u32 map = 0; for (auto& q : T.G.w) if (q.t == COLUMN_WORD) map = q.map;
      messages.reset(nm * P.p.slots + 16384);   // the large words of all slots, made once
      for (size_t i = 0; i < P.p.slots; i++) { const Rec* r = P.item(i).record; all.emplace_back(T, maps.m[map]); all[i].load(r); messageWords(r, nu.data(), &messages[nm * i], work.p); }
      auto end = [&](size_t from, F f, int kind) { at.resize((at.size() + PIECE - 1) / PIECE * PIECE, NOL); segments.push_back({from, at.size(), f, kind}); };
      // A word with no product still counts in b, unless it is 0, as in the first block of a column.
      for (int kind : {0, 3}) for (int q = 0; q < TQ; q++) {
        auto& f = kind ? T.modulus : T.column; int low = kind ? 3 : 6; size_t from = at.size();
        for (u32 b = 0; b < f.a.size() >> (low + QBITS); b++) for (u32 j = 0; j < 1u << low; j++) { u32 k = b << (low + QBITS) | q << low | j; if (kind || b || f.a[k] != NOL) at.push_back(f.at + k); }
        end(from, nu[kind ? 64 + q : q], kind);
      }
      size_t f = at.size(); for (auto& g : T.level[1].groups) at.push_back(g.at); end(f, 1, 1);
      f = at.size(); for (u32 k : T.message.keys) at.push_back(T.message.at + k); end(f, 1, 2);
      for (auto& x : T.level[1].others) w.push_back(P.W->product[x.product]);
    }
    void load(size_t g) {
      for (int h = 0; h < 2; h++) { P.load(o[h], 16 * g + 8 * h); o[h].run([](u32, const V*) {}); o[h].evaluate(P.flat); }
      cw = &all[16 * g]; msg = &messages[nm * 16 * g];
    }
    void piece(const Segment& S, size_t j0) {
      for (size_t j = 0; j < PIECE; j++) {
        u32 k = at[j0 + j]; size_t n = j0 + j - S.from;
        if (k == NOL) { for (int s = 0; s < 16; s++) a[s][j] = b[s][j] = 0; continue; }
        u32 wire = S.kind == 0 ? T.column.a[k] : S.kind == 1 ? T.level[1].groups[n].a : S.kind == 2 ? T.message.a[k -= T.message.at] : T.modulus.a[k -= T.modulus.at];
        if (wire == NOL) for (int s = 0; s < 16; s++) a[s][j] = 0;
        else if (P.flat.number[wire] == NOL) o[0].view(T.G.w[wire], &a[0][j], PIECE), o[1].view(T.G.w[wire], &a[8][j], PIECE);
        else for (int s = 0; s < 16; s++) a[s][j] = o[s / 8].value[8 * P.flat.number[wire] + s % 8];
        if (S.kind == 0) { UNROLL for (int s = 0; s < 16; s++) b[s][j] = cw[s](k); continue; }
        if (S.kind == 2) { for (int s = 0; s < 16; s++) b[s][j] = msg[s * nm + k]; continue; }
        if (S.kind == 3) { for (int s = 0; s < 16; s++) b[s][j] = cw[s].modulus(k); continue; }
        auto& g = T.level[1].groups[n];
        for (int h = 0; h < 4; h++) {
          Sum4 t; for (u32 x = g.b0; x < g.b0 + g.nb; x++) t.add(spread4(w[x]), load4(&o[h / 2].value[8 * P.flat.number[T.level[1].others[x].wire] + h % 2 * 4]));
          F y[4]; store4(y, t.lanes()); for (int s = 0; s < 4; s++) b[4 * h + s][j] = y[s];
        }
      }
    }
    /// Adds the products at the points of {0, 1, infinity}^k that lie off the cube.
    template <int k, bool cube> static void walk(const F (*a)[PIECE], const F (*b)[PIECE], F (*spare)[PIECE], Sum4* sum) {
      if constexpr (k == 0) { if (!cube) { Sum4 s = *sum; UNROLL for (int j = 0; j < PIECE; j += 4) s.add(load4(*a + j), load4(*b + j)); *sum = s; } }
      else {
        constexpr int h = 1 << (k - 1), step = k == 4 ? 27 : k == 3 ? 9 : k == 2 ? 3 : 1;
        walk<k - 1, cube>(a, b, spare, sum); walk<k - 1, cube>(a + h, b + h, spare, sum + step);
        for (int j = 0; j < h * PIECE; j += 4) store4(spare[0] + j, add4(load4(a[0] + j), load4(a[h] + j))), store4(spare[h] + j, add4(load4(b[0] + j), load4(b[h] + j)));
        walk<k - 1, false>(spare, spare + h, spare + 2 * h, sum + 2 * step);
      }
    }
  };
  void flatProducts(Rounds& R, Clock& clock) {
    W->expand(1); auto f = std::make_unique<Flat>(*this); size_t len = f->at.size(); std::vector<Vec> grid(groups, Vec(81)); Vec S(81), w = eqt(&r[0] + 4, 1, r.size() - 4);
    for (size_t g = 0; g < groups; g++) {
      f->load(g); clock("2: words");
      for (auto& s : f->segments) {
        Sum4 sum[81]; alignas(64) F spare[32][PIECE];
        for (size_t j = s.from; j < s.to; j += PIECE) { f->piece(s, j); Flat::walk<4, true>(f->a, f->b, spare, sum); }
        for (int x = 0; x < 81; x++) grid[g][x] += s.factor * sum[x].total();
      }
      for (int s = 0; s < 16; s++) grid[g][(s & 1) + 3 * (s >> 1 & 1) + 9 * (s >> 2 & 1) + 27 * (s >> 3)] = value[16 * g + s];
      for (int x = 0; x < 81; x++) S[x] += w[g] * grid[g][x];
      clock("2: products");
    }
    R.grid(S, 4, r.data(), true);
    Big<F> a(groups * len), b(groups * len); Nodes N(len, range(groups), a.p, b.p, true); Vec y = eqt(r.data(), 1, 4); N.begin(r.data() + 4, r.size() - 4);
    for (size_t g = 0; g < groups; g++) {
      clock("2: products"); f->load(g); clock("2: words");
      for (auto& s : f->segments) {
        F4 ka[16], kb[16]; for (int t = 0; t < 16; t++) ka[t] = spread4(y[t]), kb[t] = spread4(y[t] * s.factor);
        for (size_t j = s.from; j < s.to; j += PIECE) {
          f->piece(s, j);
          for (int i = 0; i < PIECE; i += 4) {
            Sum4 x, z; UNROLL for (int t = 0; t < 16; t++) x.add(ka[t], load4(f->a[t] + i)), z.add(kb[t], load4(f->b[t] + i));
            store4(&a[g * len + j + i], x.lanes()); store4(&b[g * len + j + i], z.lanes());
          }
        }
      }
      for (int t = 0; t < 4; t++) Rounds::collapse(grid[g], r[t]);
      N.c[g] = grid[g][0] + dot(&a[g * len], &b[g * len], len);
    }
    f->all.clear(); f->messages.reset(0); N.run(R);
    Vec x(size_t(1) << T.level[1].bits), z(x); for (size_t j = 0; j < len; j++) if (f->at[j] != NOL) x[f->at[j]] = a[j], z[f->at[j]] = b[j];
    W->close(1, R.close(x, z, false)); clock("2: products");
  }
  /// Step 3. It leaves u, the fold of Out at (r, rc) in out, and the weights on places with the fold of the table at r.
  void linearTerms(Rounds& R, const u8* table, const States& st, Vec& out, Places weights, Places fold) {
    W->expand(0);
    for (auto& x : T.inReads) spreadReads(x, *W, weights);
    foldTable(e, p, table, r, fold); F v; for (size_t q = 0; q < T.places; q += 64) v += dot(weights(q), fold(q), 4096);
    R.tr.send(&v, 1);
    Big<F> a(1600 * T.calls), b(1600 * T.calls); for (auto& x : T.outReads) spreadReads(x, *W, [&](size_t m) { return &b[1600 * m + 64 * x.lane]; });
    Vec w = eqt(r.data(), 1, r.size()); Big<ByteMap> m(32 * groups); for (size_t o = 0; o < 2 * groups; o++) matrices(&w[8 * o], &m[16 * o]);
    Nodes N(1600, range(T.calls), a.p, b.p, false); rc.resize(T.callBits); N.begin(rc.data(), T.callBits); Big<V> chis(10 * groups);
    for (size_t c = 0; c < T.calls; c++) {
      for (int y = 0; y < 5; y++) {
        for (size_t g = 0; g < groups; g++) {
          const V* q = st.block(first + c / 16 * groups + g) + ROW * y + 10 * (c % 16);
          UNROLL for (int j = 0; j < 10; j++) { chis[10 * g + j] = chi(q[j], q[j / 5 * 5 + (j + 1) % 5], q[j / 5 * 5 + (j + 2) % 5]); _mm_prefetch(q + ROW + j, _MM_HINT_T1); }
          if (!y) chis[10 * g] = xor2(chis[10 * g], IX.rc[11]), chis[10 * g + 5] = xor2(chis[10 * g + 5], IX.rc[11]);
        }
        for (int x = 0; x < 5; x++) {
          V s[16]; UNROLL for (int k = 0; k < 16; k++) s[k] = _mm512_setzero_si512();
          for (size_t g = 0; g < groups; g++) weigh(s, chis[10 * g + x], &m[32 * g], chis[10 * g + 5 + x], &m[32 * g + 16]);
          unslice(s, &a[1600 * c + Chi::at(x, y, 0)]);
        }
      }
      N.ready(c + 1);
    }
    N.run(R); u.assign(b.p, b.p + 1600); out.assign(a.p, a.p + 1600);
  }
};

/// Step 4 for several types. out holds each type's fold of Out.
void joinTypes(Rounds& R, const Layout& L, std::vector<std::unique_ptr<TypeProver>>& P, std::vector<Vec> out, const States& st, Vec& rho, Vec& U) {
  size_t M = P.size(); F mu = R.coin(M), m = 1; std::vector<Vec> u; Vec xi(11);
  for (size_t t = 0; t < M; t++) { m *= mu; u.push_back(P[t]->u); scale(u[t].data(), u[t].data(), m, 1600); u[t].resize(2048); out[t].resize(2048); }
  for (int b = 11; b--;) {
    size_t h = size_t(1) << b; F s[2];
    for (size_t t = 0; t < M; t++) for (size_t i = 0; i < h; i++) s[0] += u[t][i] * out[t][i], s[1] += (u[t][i] + u[t][h + i]) * (out[t][i] + out[t][h + i]);
    R.tr.send(s, 2); xi[b] = R.coin(2);
    for (size_t t = 0; t < M; t++) for (size_t i = 0; i < h; i++) u[t][i] += xi[b] * (u[t][i] + u[t][h + i]), out[t][i] += xi[b] * (out[t][i] + out[t][h + i]);
  }
  // For every site, <eq(xi, .), Out> and Omega. A block's 256 sites are folded first, as one table each.
  U = eqt(xi.data(), 1, 11); size_t n = st.id.size(); Big<F> a(256 * n), b(256 * n); ByteMap mz[25][8][16];
  for (int l = 0; l < 25; l++) for (int j = 0; j < 8; j++) matrices(&U[64 * l + 8 * j], mz[l][j]);
  const V flip = byteIndex([](int i) { return i ^ 7; });
  for (size_t t = 0; t < M; t++) {
    TypeProver& p = *P[t]; Vec s = Layout::site(p.p, p.r, p.rc), lo = eqt(s.data(), 1, 8), hi = eqt(s.data() + 8, u[t][0], s.size() - 8);
    for (size_t i = p.first; i < p.first + p.groups * p.callBlocks; i++) {
      scale(&b[256 * i], lo.data(), hi[st.id[i] & (hi.size() - 1)], 256);
      for (int q = 0; q < 32; q += 8) {   // eight sets at a time: a register holds one byte of a lane for 64 sites
        V acc[16]; UNROLL for (int c = 0; c < 16; c++) acc[c] = _mm512_setzero_si512();
        for (int l = 0; l < 25; l++) {
          V x[8];
          for (u32 k = 0; k < 8; k++) {
            const V* row = st.block(i) + ROW * (l / 5) + 5 * (q + k); V o = chi(row[l % 5], row[(l + 1) % 5], row[(l + 2) % 5]);
            if (!l && q + k < st.sets[i]) o = xor2(o, IX.rc[11]);
            x[k] = transposeBits(permute(flip, o));
          }
          transposeWords(x); UNROLL for (int j = 0; j < 8; j += 2) weigh(acc, x[j], mz[l][j], x[j + 1], mz[l][j + 1]);
        }
        F v[64]; unslice(acc, v); for (int k = 0; k < 64; k++) a[256 * i + q + k / 8 + 32 * (k % 8)] = v[k];
      }
    }
  }
  rho.resize(L.siteBits);
  for (int bit = 0; bit < 8; bit++) {
    size_t half = n << (7 - bit); F s[2];
    for (size_t i = 0; i < half; i++) s[0] += a[2 * i] * b[2 * i], s[1] += (a[2 * i] + a[2 * i + 1]) * (b[2 * i] + b[2 * i + 1]);
    R.tr.send(s, 2); F y = rho[bit] = R.coin(2);
    for (size_t i = 0; i < half; i++) a[i] = a[2 * i] + y * (a[2 * i] + a[2 * i + 1]), b[i] = b[2 * i] + y * (b[2 * i] + b[2 * i + 1]);
  }
  // Omega does not vanish on a type's dead blocks, so from here on all blocks take part.
  size_t all = size_t(1) << (L.siteBits - 8); Big<F> a4(4 * all), b4(4 * all);
  for (size_t i = 0; i < n; i++) a4[4 * st.id[i]] = a[i];
  for (size_t t = 0; t < M; t++) {
    TypeProver& p = *P[t]; Vec s = Layout::site(p.p, p.r, p.rc); F c = u[t][0]; for (int j = 0; j < 8; j++) c *= s[j] + rho[j] + 1;
    Vec hi = eqt(s.data() + 8, c, s.size() - 8); for (size_t i = 0; i < hi.size(); i++) b4[4 * (p.p.prefix * hi.size() + i)] = hi[i];
  }
  Nodes N(4, range(all), a4.p, b4.p, false); N.begin(&rho[8], L.siteBits - 8); N.run(R);
  U.resize(1600); scale(U.data(), U.data(), b4[0], 1600);
}

}

Bytes prove(const LevelList& levels, const List& list) {
  if (!entryFor(levels, list)) throw std::runtime_error("no entry holds the list");
  Clock clock; const Entry& e = *entryFor(levels, list); Layout L(e, list.counts());
  size_t M = L.parts.size(), blocks = 0; std::vector<std::unique_ptr<TypeProver>> P(M); std::vector<size_t> order;
  for (size_t t = 0; t < M; t++) order.push_back(t);   // blocks follow the order of sites
  std::sort(order.begin(), order.end(), [&](size_t a, size_t b) { return L.parts[a].prefix << L.parts[a].bits() < L.parts[b].prefix << L.parts[b].bits(); });
  for (size_t t : order) { P[t] = std::make_unique<TypeProver>(e, L.parts[t], list.parts[t].second, blocks); blocks += P[t]->groups * P[t]->callBlocks; }
  int ubits = 6 + e.a + e.b; Big<u8> table(L.units << (ubits - 3)); States st; st.v.reset(BLOCK * blocks);
  for (size_t t : order) P[t]->witness(table.p, st);
  clock("witness");
  Writer tr(firstState(levels, list), e.codedNonces()); auto opening = e.kind == ONE_ROW ? oneRowProver(e) : listsProver(e);
  opening->commit(tr, Table{table.p, ubits, L.units}); clock("0: commit"); frontBytes = tr.finish().size();
  Rounds R{e, tr}; std::vector<Vec> out(M); int placeBits = e.b; size_t pieces = 0, len = 8192 * M;
  for (auto& p : L.parts) placeBits = std::max(placeBits, lg(p.T->places)), pieces = std::max<size_t>(pieces, (p.T->places + 63) / 64);
  Big<F> weights(pieces * len), folds(pieces * len);   // the 2 M terms of step 6, side by side
  for (size_t t = 0; t < M; t++) {
    TypeProver& p = *P[t]; int n = p.p.slotBits + p.T.rowBits + EXTRA; Vec c = tr.round(e.grind(n), n);
    p.r.assign(c.begin(), c.begin() + p.p.slotBits); p.W = std::make_unique<Weights>(p.T, &c[p.p.slotBits]);
    p.deepProducts(R, 3); p.deepProducts(R, 2); clock("2: products"); p.flatProducts(R, clock);
    p.linearTerms(R, table.p, st, out[t], {&weights[8192 * t], len}, {&folds[8192 * t], len}); clock("3");
  }
  Vec rho, U, A, B;
  if (M == 1) rho = Layout::site(L.parts[0], P[0]->r, P[0]->rc), U = P[0]->u; else joinTypes(R, L, P, out, st, rho, U), clock("4");
  Big<F> a(960 * blocks), b(960 * blocks);
  for (int k = 12; k--;) {
    Vec w = eqt(&rho[0] + 8, 1, L.siteBits - 8);
    R.grid(firstPass(st, U, rho.data(), w), 5, &rho[0], true); clock("5: first pass");
    R.grid(secondPass(st, U, rho.data(), w), 3, &rho[5], true); clock("5: second pass");
    Nodes N(960, st.id, a.p, b.p, true); N.begin(&rho[0] + 8, L.siteBits - 8); thirdPass(st, U, rho.data(), N, k); clock("5: third pass");
    N.run(R);
    Vec x(1024), y(1024); for (int j = 0; j < 960; j++) x[j] = a[j], y[j] = b[j] + N.idle[j];
    Closing c = R.close(x, y, e.fourTermClosing()); closingWeights(c.y, c.alpha, c.gamma, A, B); U = Chi::pullBack(U, A, B, c.pi); clock("5: rest");
  }
  st.v.reset(0); a.reset(0); b.reset(0);
  F mu = R.coin(M), m = 1; Nodes N(len, range(pieces), weights.p, folds.p, false);
  for (size_t t = 0; t < M; t++) {
    TypeProver& p = *P[t]; const Type& T = p.T; Places u{&weights[8192 * t + 4096], len};
    Vec c = Layout::callPart(p.p, rho), em = eqt(c.data(), L.prefixPart(p.p, rho), T.callBits);
    for (int l = 0; l < 25; l++) for (size_t j = 0; j < T.byLane[l][0].size(); j++) {
      F4 k = spread4(em[T.byLane[l][0][j]]); F* q = u(T.byLane[l][1][j]);
      UNROLL for (int z = 0; z < 64; z += 4) store4(q + z, add4(load4(q + z), mul4(k, load4(&U[64 * l + z]))));
    }
    foldTable(e, p.p, table.p, Layout::slotPart(p.p, rho), {&folds[8192 * t + 4096], len});
    N.factor.push_back(m *= mu); N.factor.push_back(1);
  }
  // The bits from 12 up come first, and then the low bits from 11 down.
  Vec xi(6 + placeBits); N.begin(&xi[0] + 12, placeBits - 6); N.run(R); Vec low(folds.p, folds.p + len);
  for (int b = 12; b--;) {
    size_t h = size_t(1) << b; F s[2];
    for (size_t j = 0; j < 2 * M; j++) {
      F *u = &weights[4096 * j], *w = &folds[4096 * j], s0, s2; for (size_t i = 0; i < h; i++) s0 += u[i] * w[i], s2 += (u[i] += u[h + i], u[i]) * (w[i] += w[h + i], w[i]);
      s[0] += N.factor[j] * s0; s[1] += N.factor[j] * s2;
    }
    tr.send(s, 2); F y = (xi[b] = R.coin(2)) + 1;
    for (size_t j = 0; j < 2 * M; j++) for (F* t : {&weights[4096 * j], &folds[4096 * j]}) for (size_t i = 0; i < h; i++) t[i] = t[h + i] + y * t[i];
  }
  Claim claim; claim.low.resize(4096); Vec eh = eqt(&xi[0] + 6 + e.b, 1, placeBits - e.b);
  for (size_t j = 0; j < 2 * M; j++) {
    F c = N.factor[j] * weights[4096 * j]; claim.v += c * folds[4096 * j]; for (int i = 0; i < 4096; i++) claim.low[i] += c * low[4096 * j + i];
    claim.terms.push_back(term(e, L, L.parts[j / 2], j % 2 ? Layout::slotPart(L.parts[j / 2], rho) : P[j / 2]->r, xi, eh, c));
  }
  P.clear(); weights.reset(0); folds.reset(0); clock("6"); frontBytes = tr.finish().size() - frontBytes;
  opening->open(tr, claim); clock("7, 8: open");
  return tr.finish();
}
}
