// sinks.h: the weights of a slot's equations, as a table (for provers) or folded into the native value (for the verifier)
#pragma once
#include "gates.h"

// The calls of the predicate on anchors lie in the last 16 cells of a grid of 64 G calls
struct Grid {
  int G, W;                                            // groups of 64 calls, wide rows
  int calls() const { return 64 * G; }
  int phi(int j) const { return 64 * G - PHI_CALLS + j - 1; }      // the call of s_j, j = 1 .. 16
  int side() const { return 4 * G + 3 * W; }           // |Pi_2|
  int bit_groups() const { return 4 * G + 2 * W; }
  int wide_cell(int w) const { return 4 * G + 2 * W + w; }
};
constexpr int phi_tag(int j) { return j <= 14 ? T_SPAN : j == 15 ? T_ANCHOR : T_PAIR; }
enum { PHI_FIRST = C_PHI, PHI_PORT = C_PHI + 4, PHI_TOP = C_PHI + 8 };
// c[n + k] beta_(16 i) on symbol 8 k + i of both halves
inline void pack_weights(const Variables& v, int n, KV* o) { K g[64]; for (int i = 0; i < 64; i++) g[i] = v.c[n + (i >> 3 & 3)]; KV t; aos2kv(g, &t); km(&t, &BETA16, o); }
constexpr u64 HALF[2] = {0xffffffffULL, 0xffffffff00000000ULL};

// The predicate of Part 3. The weights on the parent's port are phi_port_weights
inline void weigh_predicate(const Grid& g, const Content& kind, Sink& s) {
  const Variables& v = *s.var; KV link, t, u; K w[4];
  auto sel = [&](int j, K r, int n, const KV* pw) { kms(pw, r, &t); kmask(&t, HALF[0], &u); s.block(g.phi(j), &u, 0); for (int k = 0; k < 4; k++) w[k] = mul(r, v.c[n + k]); s.select(g.phi(j), w); };
  pack_weights(v, C_LINK, &link);
  for (int j = 1; j <= 15; j++) {                      // h°(s_j) is sel(s_(j+1)), or R(s_(j+1)) for j = 14, 15
    K r = v.at(g.phi(j));
    if (j < 14) sel(j + 1, r, C_LINK, &link); else { kms(&link, r, &t); kmask(&t, HALF[1], &u); s.block(g.phi(j + 1), &u, 0); }
    kmask(&t, HALF[0] >> 1, &u); s.output(g.phi(j), &u); s.constant(kget(&t, 31));
  }
  K r = v.at(g.phi(16));
  pack_weights(v, PHI_FIRST, &link); sel(1, r, PHI_FIRST, &link); s.block(g.phi(16), &u, 0);      // L(s_16) = sel(s_1)
  const u8 one[2] = {1, 0}; s.fix(g.phi(16), false, 31, 32, one);
  if (kind.port_symbol >= 0) { pack_weights(v, PHI_PORT, &link); kms(&link, r, &t); kmask(&t, HALF[0], &u); s.block(g.phi(16), &u, 0);
    for (int k = 0; k < 4; k++) w[k] = mul(r, v.c[PHI_PORT + k]); s.elements(kind.port, kind.port_symbol, 8, 4, w); }
  pack_weights(v, PHI_TOP, &link); sel(16, r, PHI_TOP, &link);
}
inline void phi_port_weights(const Grid& g, const Variables& v, K* w) { K r = v.at(g.phi(16)); for (int k = 0; k < 4; k++) w[k] = mul(r, v.c[PHI_TOP + k]); }
// The local data: sixteen strings of 128 bytes and their selectors
struct Local { u8 s[PHI_CALLS][128]; u8 bit[PHI_CALLS]; };
inline int prev_of(const Layout& l, int c) { return c < l.calls ? l.prev[c] : -1; }
// lane 16 of the block of cell c, if it is fixed
inline bool pad_of(const Grid& g, const Layout& l, int c, u64& pad) {
  if (c < l.calls) { pad = l.pad[c]; return l.fixed[c]; }
  if (g.W >= 0 && c >= g.phi(1)) { pad = pad_lane(phi_tag(c - g.phi(1) + 1)); return true; }
  return false;
}

// ---------------------------------------------------------------- the table: side 0 is the input of a call, side 1 its output
struct Table : Sink {
  int calls = 0;
  KQ* main;                       // [2 j + side][64]: symbols 0-63 of call 64 j + i
  u64 used[64];
  K (*extra)[2][4];               // symbols 64-67
  K (*capacity)[2];               // pack n of the capacity weighs capacity[call][side] c[C_CAPACITY + n]
  K selector[64][4];              // in the last group
  K wide[2][256], one;
  u8* planes;
  Table() { main = alloc<KQ>(2 * MAX_CALLS); extra = (K(*)[2][4])alloc<K>(8 * MAX_CALLS); capacity = (K(*)[2])alloc<K>(2 * MAX_CALLS); planes = alloc<u8>(16 * STRIDE); }
  enum { STRIDE = 68 * 512 + 192 };
  KV* at(int call, int side) { return (KV*)(main + 64 * (2 * (call >> 6) + side) + (call & 63)); }
  void add(int call, int side, const KV* w) { u64& u = used[2 * (call >> 6) + side]; if (u >> (call & 63) & 1) ka(at(call, side), w); else *at(call, side) = *w, u |= 1ULL << (call & 63); }
  void constant(K w) override { one ^= w; }
  void block(int call, const KV* m, const K* e) override {
    int p = prev_of(*layout, call);
    if (m) { add(call, 0, m); if (p >= 0) add(p, 1, m); }
    if (e) for (int i = 0; i < 4; i++) { extra[call][0][i] ^= e[i]; if (p >= 0) extra[p][1][i] ^= e[i]; }
  }
  void output(int call, const KV* m) override { add(call, 1, m); }
  void select(int call, const K* w) override { assert(call >> 6 == (calls - 1) >> 6); for (int k = 0; k < 4; k++) selector[call & 63][k] ^= w[k]; }
  void wide_gates(int w, const K* g) override { for (int i = 0; i < GATES; i++) wide[w][i] ^= g[i]; }
  void elements(const Placed& s, int first, int width, int n, const K* w) override {
    int per = s.shape.per_block() / 2, total = n * width, k0_ = first / per, start = first - per * k0_;     // planes start at block k0_
    assert(start + total + 128 <= STRIDE);
    int lg = __builtin_ctz(width); V idx = byte_vector([&](int i) { return i >> lg; }); KV b, x, t, u;
    for (int p = 0; p < 16; p++) memset(planes + p * STRIDE, 0, start);
    if (width > 1) kperm(&BETA16, ~0ULL, byte_vector([&](int i) { return i & (width - 1); }), &b);
    for (int i = 0; i < total; i += 64) {
      int e = i >> lg; if (!(e & 63)) to_kv(w + e, std::min(64, n - e), &x);
      if (width > 1) { kperm(&x, ~0ULL, _mm512_add_epi8(idx, _mm512_set1_epi8(e & 63)), &t); km(&t, &b, &u); } else u = x;
      UN for (int p = 0; p < 16; p++) VS(planes + p * STRIDE + start + i, u.p[p]);
    }
    int end = start + total; for (int p = 0; p < 16; p++) memset(planes + p * STRIDE + end, 0, 68);
    for (int o = 0, k = k0_; o < end; o += per, k++) {
      UN for (int p = 0; p < 16; p++) u.p[p] = VL(planes + p * STRIDE + o);
      K e[4]; bool ex = per > 64 && o + 64 < end;
      if (ex) { V g = _mm512_i32gather_epi32(_mm512_mullo_epi32(IOTA16, _mm512_set1_epi32(STRIDE)), planes + o + 64, 1); VS(e, permb(PB, g)); }
      block(s.call + k, o + 64 > start ? &u : 0, ex ? e : 0);
    }
  }
  void start(const Variables* v, const Layout* l, int n) {
    bind(v); layout = l; calls = n; memset(used, 0, sizeof used); memset(extra, 0, 128 * n); memset(capacity, 0, 32 * n); memset(selector, 0, sizeof selector); memset(wide, 0, sizeof wide); one = K0;
  }
  // E2, pads and links. A grid with W < 0 has no predicate
  void structure(const Grid& g, const std::vector<Link>& links) {
    KV a, t, u, link; K rho[64], pw[4]; to_kv(var->a, 64, &a);
    for (int i = 0; i < 4; i++) pw[i] = mul(var->c[C_PAD], beta(16 * i));
    for (int c = 0; c < calls; c++) {
      if (!(c & 63)) kms(&a, var->b[c >> 6], &t), kv2aos(&t, rho);
      K r = rho[c & 63]; int p = prev_of(*layout, c); capacity[c][0] ^= r; if (p >= 0) capacity[p][1] ^= r;
      u64 pad; if (pad_of(g, *layout, c, pad)) { K e[4]; for (int i = 0; i < 4; i++) e[i] = mul(r, pw[i]); block(c, 0, e); if (pad) one ^= mul(e[0], k64(pad)); }
    }
    pack_weights(*var, C_LINK, &link);
    for (auto& l : links) { kms(&link, var->at(l.from), &t); kmask(&t, HALF[0], &u); output(l.from, &u); kmask(&t, HALF[l.half], &u); block(l.to, &u, 0); }
  }
  void finish() { KV z; k0(&z); for (int i = 0; i < 2 * ((calls + 63) / 64); i++) if (used[i]) for (int b = 0; b < 64; b++) if (!(used[i] >> b & 1)) *(KV*)(main + 64 * i + b) = z; }
  // All gate weights of a slot but E1 and the constants of E0
  void run(const Variables* v, const Grid& g, const Record& r) {
    start(v, &r.kind->layout, g.calls()); std::vector<Link> l; r.kind->links(r, l); structure(g, l); weigh_predicate(g, *r.kind, *this); r.kind->weigh(r, *this); finish();
  }
};
// The constant of E0: (sum of b_j) (sum of c_i beta_i); its weight at call 64 j + i has the further factor a_i
inline K round_constant(const Variables& v, int G) { K s = K0, u = K0; for (int j = 0; j < G; j++) s ^= v.b[j]; for (int i = 0; i < 4; i++) u ^= mul(v.c[C_ROUND + i], beta(i)); return mul(s, u); }
inline K sum_a(const Variables& v) { K s = K0; for (int i = 0; i < 64; i++) s ^= v.a[i]; return s; }

// ---------------------------------------------------------------- the fold: gate g of cell (i, x) counts LA[i] LB[x] t^(m - 1 - g)
struct Fold : Sink {
  Grid grid; const K *LA, *LB; K tp[256];             // tp[g] = t^(m - 1 - g)
  const K* pw;                                         // pw[s], s < 72: symbol or pack s of an output; an input counts t^72 times more
  K mu[MAX_CALLS + 64], out[MAX_CALLS + 64];           // symbol s of the block of call c counts mu[c] pw[s]; of its output, out[c] pw[s]
  K sum, one, common, join; KV pwv;
  K part[4][72];                                       // part[lg width][s]: an element from place s on, within its block
  void constant(K w) override { one ^= w; }
  void block(int call, const KV* m, const K* e) override { K s = m ? kdot(m, &pwv, 1) : K0; if (e) for (int i = 0; i < 4; i++) s ^= mul(e[i], pw[64 + i]); sum ^= mul(s, mu[call]); }
  void fix(int call, bool out, int lo, int hi, const u8* bytes) override {
    if (bytes) return Sink::fix(call, out, lo, hi, bytes);
    if (lo != zero_lo || hi != zero_hi || out != zero_out) { KV x; kmask(packs + out, (hi > 63 ? ~0ULL : (1ULL << hi) - 1) >> lo << lo, &x); zero_sum = kdot(&x, &pwv, 1); zero_lo = lo; zero_hi = hi; zero_out = out; }
    sum ^= mul(mul(zero_sum, rho[call]), out ? this->out[call] : mu[call]);
  }
  int zero_lo, zero_hi; bool zero_out; K zero_sum;
  void output(int call, const KV* m) override { sum ^= mul(kdot(m, &pwv, 1), out[call]); }
  void select(int call, const K* w) override { K s = K0; for (int k = 0; k < 4; k++) s ^= mul(w[k], tp[G_SELECT + k]); sum ^= mul(s, mul(LA[call & 63], LB[4 * (call >> 6)])); }
  void wide_gates(int w, const K* g) override { sum ^= mul(dot(g, tp, GATES), mul(LA[0], LB[grid.wide_cell(w)])); }
  void elements(const Placed& s, int first, int width, int n, const K* w) override {
    int per = s.shape.per_block() / 2, lg = __builtin_ctz(width);
    if (n < 16 || first % std::min(width, 4)) { for (int e = 0; e < n; e++) { K f = K0; for (int k = 0; k < width; k++) { int y = first + e * width + k; f ^= mul(mul(mu[s.call + y / per], pw[y % per]), beta(16 * k)); } sum ^= mul(f, w[e]); } return; }
    // places repeat after "period" elements; whole periods fill a vector, and an element that crosses into the next block takes a second lane
    int period = per == 64 ? 64 >> lg : width == 8 ? 17 : 68 >> lg, reps = period > 64 ? 0 : width == 8 && per == 68 ? 3 : 64 / period;
    if (!reps) { KV acc, x, m; k0(&acc); K tail[4] = {}; assert(width == 1);
      for (int y = first, end = first + n; y < end;) { int k = y / per, o = y % per, e = std::min(end, per * k + 64);
        if (o < 64) { K g[64] = {}; memcpy(g + o, w + y - first, 16 * (e - y)); aos2kv(g, &x); kms(&x, mu[s.call + k], &m); ka(&acc, &m); y = e; }
        for (; y < end && y < per * (k + 1); y++) tail[y % per - 64] ^= mul(w[y - first], mu[s.call + k]); }
      sum ^= kdot(&acc, &pwv, 1); for (int i = 0; i < 4; i++) sum ^= mul(tail[i], pw[64 + i]); return; }
    int step = reps * period, blocks = step * width / per, lanes = step; u8 we[64] = {}, me[64] = {}; K pat[64] = {};
    for (int e = 0; e < step; e++) { int y = first % per + e * width; we[e] = e; me[e] = y / per; pat[e] = part[lg][y % per];
      if (y % per + width > per) { we[lanes] = e; me[lanes] = y / per + 1; pat[lanes++] = mul(part[2][0], beta(64)); } }
    assert(lanes <= 64); V wi = VL(we), mi = VL(me); u64 mask = lanes == 64 ? ~0ULL : (1ULL << lanes) - 1;
    KV acc, a[8], b[8], x, m, t; k0(&acc); int q = 0, base = -1000; const K* mus = mu + s.call + first / per;
    for (int e = 0, k = 0; e < n; e += step, k += blocks) {
      to_kv(w + e, std::min(step, n - e), &x); kperm(&x, mask, wi, a + q);
      if (k + blocks + 1 >= base + 64) aos2kv(mus + (base = k), &m);
      kperm(&m, mask, _mm512_add_epi8(mi, _mm512_set1_epi8(k - base)), b + q);
      if (++q == 8) dotv(a, b, 8, &t), ka(&acc, &t), q = 0;
    }
    if (q) dotv(a, b, q, &t), ka(&acc, &t);
    aos2kv(pat, &x); sum ^= kdot(&acc, &x, 1);
  }
  // What all slots of a node share
  void prepare(const Variables* v, const Grid& g, const K* la, const K* lb, K t, int m) {
    bind(v); grid = g; LA = la; LB = lb; this->m = m; have_matrices = false; zero_lo = -1; KV x[4]; K up[256]; powers(t, K1, 4, x); from_kv(x, 256, up); for (int i = 0; i < 256; i++) tp[i] = i < m ? up[m - 1 - i] : K0;
    pw = tp + G_FW; aos2kv(pw, &pwv); t72 = up[72];
    for (int s = 0; s < 68; s++) part[0][s] = pw[s];
    for (int lg = 1; lg < 4; lg++) for (int s = 0, h = 1 << (lg - 1); s < 68; s += std::min(2 * h, 4)) part[lg][s] = s + h < 68 ? part[lg - 1][s] ^ mul(part[lg - 1][s + h], beta(16 * h)) : part[lg - 1][s];
    // E1: pack n of junction i
    K f[13], th[3]; for (int n = 0; n < 8; n++) f[n] = part[3][8 * n]; f[8] = part[2][64]; for (int n = 0; n < 4; n++) f[9 + n] = pw[68 + n];
    for (int i = 0; i < 3; i++) th[i] = dot(f, v->c + C_JOIN + 13 * i, 13);
    K s = K0; for (int j = 0; j < g.G; j++) { K u = K0; for (int i = 0; i < 3; i++) u ^= mul(th[i], lb[4 * j + i] ^ mul(t72, lb[4 * j + i + 1])); s ^= mul(u, v->b[j]); }
    join = mul(s, dot(v->a, la, 64)); common = mul(sum_a(*v), round_constant(*v, g.G));
    KV l, u; to_kv(la, 64, &l); for (int j = 0; j < g.G; j++) { kms(&l, lb[4 * j + 3], &u); kv2aos(&u, out + 64 * j); kms(&l, mul(t72, lb[4 * j]), &u); kv2aos(&u, in + 64 * j); }
    to_kv(v->a, 64, &l); for (int j = 0; j < g.G; j++) { kms(&l, v->b[j], &u); kv2aos(&u, rho + 64 * j); }
    cap = dot(v->c + C_CAPACITY, pw + 68, 4); padf = mul(v->c[C_PAD], part[2][64]); pack_weights(*v, C_LINK, &l); km(&l, &pwv, &u); kmask(&u, HALF[0], &l); linkf[0] = hs(&l); kmask(&u, HALF[1], &l); linkf[1] = hs(&l);
    last = 0;
  }
  int m; SE matrices[68]; bool have_matrices;
  const SE* pw_matrices() { if (!have_matrices) for (int i = 0; i < 68; i++) sex(pw[i], matrices + i); have_matrices = true; return matrices; }
  K t72, cap, padf, linkf[2], in[MAX_CALLS], rho[MAX_CALLS], fixed_sum, fixed_one; const Content* last; KV from[16], sources;      // the sources of links are fixed by the type
  // The native value without its mask and its linear gate
  K run(const Record& r) {
    layout = &r.kind->layout; int n = grid.calls();
    bool fresh = last != r.kind;
    if (fresh) {            // what reads the type only
      last = r.kind; KV a, b, t, all, padded, pads; k0(&all); k0(&padded); k0(&pads);
      for (int c = 0; c < n; c++) { int p = prev_of(*layout, c); mu[c] = p < 0 ? in[c] : in[c] ^ out[p]; }
      for (int j = 0; j < grid.G; j++) { K g[64]; u64 m = 0; for (int i = 0; i < 64; i++) { u64 pad = 0; m |= (u64)pad_of(grid, *layout, 64 * j + i, pad) << i; g[i] = k64(m >> i & 1 ? pad : 0); }
        aos2kv(rho + 64 * j, &a); aos2kv(mu + 64 * j, &b); km(&a, &b, &t); ka(&all, &t); kmask(&t, m, &t); ka(&padded, &t); aos2kv(g, &b); kma(&a, &b, &pads); }
      sum = join ^ mul(hs(&all), cap) ^ mul(hs(&padded), padf); one = common ^ mul(hs(&pads), var->c[C_PAD]);
      weigh_predicate(grid, *r.kind, *this); fixed_sum = sum; fixed_one = one;
    }
    sum = fixed_sum; one = fixed_one;
    static thread_local std::vector<Link> l; l.clear(); r.kind->links(r, l);
    KV all, right, x, t; k0(&all); k0(&right); int n_ = l.size(); assert(n_ <= 1024);
    if (fresh) { k0(&sources); for (int i = 0; i < n_; i += 64) { K a[64] = {}, b[64] = {}; for (int j = 0; j < 64 && i + j < n_; j++) a[j] = rho[l[i + j].from], b[j] = out[l[i + j].from]; aos2kv(a, from + i / 64); aos2kv(b, &x); kma(from + i / 64, &x, &sources); } }
    for (int i = 0; i < n_; i += 64) { K b[64] = {}; u64 m = 0; for (int j = 0; j < 64 && i + j < n_; j++) b[j] = mu[l[i + j].to], m |= (u64)l[i + j].half << j;
      aos2kv(b, &x); km(from + i / 64, &x, &t); ka(&all, &t); kmask(&t, m, &t); ka(&right, &t); }
    ka(&all, &sources); ka(&all, &right); sum ^= mul(hs(&all), linkf[0]) ^ mul(hs(&right), linkf[1]);
    r.kind->weigh(r, *this);
    return sum ^ mul(one, mul(mul(LA[0], LB[0]), tp[G_ONE]));
  }
};

// A void slot holds no call of its own
struct Void : Content {
  Record record;
  Void() { type = family = 0; record.kind = this; memset(record.name.b, 0, 32); }
  int check(const Record&, const Body&, State*) const override { return 0; }
  void links(const Record&, std::vector<Link>&) const override {}
  void weigh(const Record&, Sink&) const override {}
  void fixed(const Variables&, FixedWeights&) const override {}
  void wide(const Record&, const Body&, KV (*)[LANES]) const override {}
};
