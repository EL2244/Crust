// spend_proof.h: the row proof of step 2 on a relation of relation.h. Lane G + groups * r holds round r of the calls 4G .. 4G + 3.
#pragma once
#include <map>
#include "relation.h"
#include "row_prover.h"

struct SpendProof : RowSystem {
  const Relation& rel; void (*public_words)(const Bytes& x, u64* words);
  int groups, OUTPUT, PAD, TOP, QUOTIENT, half, tops;
  static int comp(int i) { return 16 * (i / 15) + i % 15; }       // the 30 components that are not tails
  static int after(int l, int d) { return l / 5 * 5 + (l + d) % 5; }
  // The glue, cut into pieces that read one word each. Words of a call: 0-24 input, 25-49 output, 50 + HR part + round spare
  enum { WORDS = 50 + SPARES * HR };
  struct Shape { int lo, n, at; bool spread; bool operator<(const Shape& o) const { return std::tie(lo, n, at, spread) < std::tie(o.lo, o.n, o.at, o.spread); } };
  struct Piece { u16 equation, call, word, shape; };
  struct Family { std::vector<Piece> terms, words; };            // many terms that differ in call and equation only
  std::vector<Shape> shapes; std::vector<Piece> pieces, rare; std::vector<Family> families;
  struct Fixed { Term t; std::vector<u16> equations; }; std::vector<Fixed> fixed;      // constants and public words
  std::vector<std::pair<int, Term>> port_terms; Mixed own_mix[2] = {}, quotient_mix = {}; std::vector<std::pair<int, int>> by_word[WORDS]; bool rare_word[WORDS] = {}; u32 spare_live[5] = {}, block_live[30];

  SpendProof(const Relation& r, void (*words)(const Bytes&, u64*)) : rel(r), public_words(words) {
    groups = (r.calls + 3) / 4; int lanes = HR * groups, slots = (lanes + 30) / 30 * 30; half = slots / 2; tops = slots / 30;
    OUTPUT = lanes; PAD = OUTPUT + groups; TOP = PAD + 9; QUOTIENT = TOP + 2 * tops;
    s = {2, 256, 98, 16, 65536, QUOTIENT + slots + MASKS, lanes, slots, 2, r.ports, 26, {16, 16, 16, 20}};
    assert(lanes < 1024 && groups <= 128 && QUOTIENT - OUTPUT <= 192 && r.glue.size() <= 4096 && s.rows <= 1996);
    for (int u = 0; u < 16; u++) basis[u] = 1 << u; plain_basis = true;
    for (int g = 0; g < 26; g++) gates.push_back({comp(g < 25 ? after(g, 1) : 25), comp(g < 25 ? after(g, 2) : 26), g / 16, g % 16}), read.push_back(comp(g));
    std::map<Shape, int> known; std::map<std::array<u64, 7>, std::vector<Piece>> alike; Bytes all;
    for (size_t e = 0; e < r.glue.size(); e++) for (const Term& t : r.glue[e]) {
      std::array<u64, 7> key = {t.kind, t.part, t.lo, t.n, t.at, t.spread, t.value}; all.insert(all.end(), (u8*)&key, (u8*)(&key + 1)); u32 w[2] = {(u32)e, t.call}; all.insert(all.end(), (u8*)w, (u8*)(w + 2));
      if (t.kind == Term::PORT) port_terms.push_back({e, t}), assert(!t.spread && !((t.lo | t.n) & 15)); else alike[key].push_back({(u16)e, t.call}); }
    for (auto& [k, v] : alike) { Term t{(Term::Kind)k[0]}; t.part = k[1]; t.lo = k[2]; t.n = k[3]; t.at = k[4]; t.spread = k[5]; t.value = k[6];
      if (t.kind >= Term::PUBLIC) { fixed.push_back({t}); for (auto& p : v) fixed.back().equations.push_back(p.equation); continue; }
      assert(t.kind != Term::IN || (!t.spread && !((t.lo | t.n) & 63)));
      std::vector<Piece> words; int first = t.kind == Term::IN ? 0 : t.kind == Term::OUT ? 25 : 50 + HR * t.part;
      for (int i = 0; i < t.n;) { int from = t.lo + i, n = t.spread ? t.n : std::min(t.n - i, 64 - (from & 63)); Shape h{from & 63, n, t.at + i, t.spread};
        if (!known.count(h)) known[h] = shapes.size(), shapes.push_back(h);
        words.push_back({0, 0, u16(first + from / 64), (u16)known[h]}); i += n; }
      for (auto& p : v) for (auto& w : words) { pieces.push_back({p.equation, p.call, w.word, w.shape}); if (v.size() < 64) rare.push_back(pieces.back()); }
      if (v.size() >= 64) families.push_back({v, words}); }
    for (auto& p : pieces) if (p.word >= 50) spare_live[(p.word - 50) / HR] |= 1u << (groups * ((p.word - 50) % HR) + p.call / 4) / 64;
    for (int i = 0; i < 30; i++) block_live[i] = i < 25 ? ~0u : ~0u << 2 * groups / 64;
    std::stable_sort(pieces.begin(), pieces.end(), [](auto& a, auto& b) { return a.call < b.call; });
    init("oracle-free merging: spend proof", all.data(), all.size());
    for (int g = 0; g < 26; g++) for (int c : {g < 25 ? g : 27, g < 25 ? after(g, 2) : -1}) if (c >= 0) own_mix[g / 16].add(comp(c), dual[comp(c) & 15], g % 16);
    for (int u = 0; u < 15; u++) quotient_mix.add(16 + u, dual[u], u);
    for (size_t f = 0; f < families.size(); f++) for (auto& p : families[f].words) by_word[p.word].push_back({f, p.shape});
    for (auto& p : rare) rare_word[p.word] = true;
  }
  int point(int n) const override { return n; }
  // Degree 16, and no two conjugate: the least conjugates differ
  bool valid_points(const int* pos) const override { alignas(64) u16 least[64] = {}; for (int q = 0; q < s.t; q++) { if (pos[q] < 256) return false; least[q] = WB[pos[q]]; }
    V x[2], y[2], m = VL(least); split_symbols(least, x[0], x[1]); for (int i = 1; i < 16; i++) { mul<2>(x, x, y); x[0] = y[0]; x[1] = y[1]; m = _mm512_min_epu16(m, permb2(x[0], ZIP_LO, x[1])); }
    VS(least, m); for (int q = 0; q < s.t; q++) for (int j = 0; j < q; j++) if (least[j] == least[q]) return false;
    return true; }
  bool tail(int c) const override { return (c & 15) == 15; }
  std::pair<int, int> quotient_place(int o, int i, int b) const override { return b < 15 ? std::pair{QUOTIENT + o * half + i % half, 16 * (i / half) + b} : std::pair{TOP + o * tops + i % tops, comp(i / tops)}; }
  int pad_count() const override { return 128; }
  std::pair<int, int> pad_place(int h, int a) const override { int e = 128 * h + a; return {PAD + e % 9, comp(e / 9)}; }
  void lay(Rows& w, const Assignment& a) const {
    for (int c = 0; c < 4 * groups; c++) { State st = c < rel.calls ? a.in[c] : State{}; int G = c / 4, q = c % 4;
      for (int r = 0; r < HR; r++) { u64 b[25]; keccak_linear(st.lane, b); for (int l = 0; l < 25; l++) w.at(groups * r + G, comp(l))[q] = b[l]; keccak_chi(b, st.lane); st.lane[0] ^= RCi(r);
        for (int p = 0; p < SPARES && c < rel.calls; p++) w.at(groups * r + G, comp(25 + p))[q] = a.spare[c][r][p]; }
      for (int l = 0; l < 25; l++) w.at(OUTPUT + G, comp(l))[q] = st.lane[l]; } }
  void gate_rest(const Rows& w, int l, int g, u64* out) const override { static thread_local u64 next[4][25];
    if (g == 25) { memcpy(out, w.at(l, comp(27)), 32); return; }
    if (!g) for (int q = 0; q < 4; q++) { u64 b[25]; for (int i = 0; i < 25; i++) b[i] = w.at(l + groups, comp(i))[q];      // gates are asked in order; the outputs follow the last round
      if (l + groups < s.lanes) keccak_linear_inverse(b, next[q]); else memcpy(next[q], b, 200);
      next[q][0] ^= RCi(l / groups); }
    for (int q = 0; q < 4; q++) out[q] = next[q][g] ^ w.at(l, comp(g))[q] ^ w.at(l, comp(after(g, 2)))[q]; }

  // Equation e, with digits d_0 .. d_3 in base 8, weighs v_0^(1 + d_0) v_1^d_1 v_2^d_2 v_3^d_3, and its bit i has the further factor v_4^i
  int equation_weights(const LeafRecord& r, KV* o) const { K f[12]; for (int i = 0; i < 4; i++) f[3 * i] = r.v[i], f[3 * i + 1] = sq(f[3 * i]), f[3 * i + 2] = sq(f[3 * i + 1]);
    int n = (rel.glue.size() + 63) / 64; tensor(f, r.v[0], n, o); return n; }
  static K own_weight(const LeafRecord& r, int i) { return i < 25 ? r.kappa_g[i] ^ r.kappa_g[after(i, 3)] : r.kappa_g[25]; }
  void next_weights(const LeafRecord& r, const KV* tau, KV* o) const { KV w[25]; for (int g = 0; g < 25; g++) kms(tau, r.kappa_g[g], w + g); weights_through_inverse(w, o); }
  void quotient_weights(const LeafRecord& r, K c, K (*y)[1024]) const { KV x[16], t; x_basis(r.zeta, mul(c, mul(r.kappa, r.vanish)), (s.slots + 63) / 64, x); from_kv(x, s.slots, y[0]);
    SE e; sex(r.kappa, &e); for (int i = 0; 64 * i < s.slots; i++) t = x[i], kse(&t, &e, x + i); from_kv(x, s.slots, y[1]); }
  // The weights on the rows from OUTPUT to QUOTIENT that are the same at every place but for the factor tau^j: q[i][row]
  void top_weights(const K (*y)[1024], int i, K* q) const { for (int o = 0; o < 2; o++) for (int t = 0; t < tops; t++) q[TOP - OUTPUT + o * tops + t] = kb16(y[o][tops * i + t], 1 << 15); }

  // Weights a_z on lane l of L^-1 b give weights on lane l' of b: through l itself if l' is its image, and through the column sums. In lane l of m[5] is the value
  // at xi of the first, and of m[x] that of the second, for a source in column x. A rotation by rho turns sum a_z xi^z into xi^rho (head) + xi^(rho - 64) (tail).
  static void through_inverse(const KV* a, const KV* xp, K back, KV* m) { KV par[6], r0, r1, t, u; V rho = byte_vector([](int l) { return l < 25 ? RHO[l] : 0; }), cut = byte_vector([](int l) { return l < 25 ? 63 - RHO[l] : 0; });
    for (int p = 0; p < 16; p++) { V s5[5] = {a->p[p]}, o[5]; parity_transposed(s5, o); for (int x = 0; x < 5; x++) par[x].p[p] = o[x]; }
    par[5] = *a; kperm(xp, ~0ULL, rho, &r0); kms(&r0, back, &r1); ka(&r0, &r1); KV n[6];
    for (int d = 0; d < 6; d++) { km(par + d, xp, &t);
      UN for (int p = 0; p < 16; p++) { V x = t.p[p]; UN for (int k = 1; k < 64; k *= 2) x = vx(x, _mm512_maskz_permutexvar_epi8(~0ULL << k, ROT[k], x)); t.p[p] = permb(cut, x); u.p[p] = permb(_mm512_set1_epi8(63), x); }
      km(&t, &r0, n + d); kma(&u, &r1, n + d); }
    m[5] = n[5]; for (int x = 0; x < 5; x++) { k0(m + x); for (int d = 0; d < 5; d++) kmask(n + d, 0x108421ULL << (x + d) % 5, &t), ka(m + x, &t); } }
  void weigh(LeafRecord& r) const override { Weights& w = r.weights; w.room = 400; w.used = 0; w.parts.clear(); w.ports.clear(); int nl = (s.lanes + 63) / 64, ng = (groups + 63) / 64;
    static thread_local K E[4][4096], val[1024], y[2][1024], flat[1024], a[4096]; static thread_local KV ev[64], t2[64];
    KV vp[8], xp, tp[4], t, u; K vs[513], sv[513], xs[64], sx[65], xq[4], lag[1024];
    powers(r.v[4], K1, 8, vp); from_kv(vp, 512, vs); sv[0] = K0; for (int i = 0; i < 512; i++) sv[i + 1] = sv[i] ^ vs[i];
    powers(r.xi, K1, 1, &xp); kv2aos(&xp, xs); km(vp, &xp, &t); kv2aos(&t, sx + 1); sx[0] = K0; for (int i = 1; i < 65; i++) sx[i] ^= sx[i - 1];
    xq[0] = K1; xq[1] = mul(xs[63], r.xi); xq[2] = sq(xq[1]); xq[3] = mul(xq[1], xq[2]);
    int n = equation_weights(r, ev); from_kv(ev, 64 * n, E[0]); for (int q = 1; q < 4; q++) { SE e; sex(xq[q], &e); for (int i = 0; i < n; i++) kse(ev + i, &e, t2 + i); from_kv(t2, 64 * n, E[q]); }
    // the value at xi of each shape; on an input, only its first weight
    for (size_t i = 0; i < shapes.size(); i += 64) { K f[3][64] = {}; KV x[3];
      for (size_t j = i; j < shapes.size() && j < i + 64; j++) { auto& h = shapes[j]; f[0][j - i] = vs[h.at]; f[1][j - i] = xs[h.lo]; f[2][j - i] = h.spread ? sv[h.n] : sx[h.n]; }
      to_kv(f, 192, x); km(x, x + 1, &t); km(&t, x + 2, &u); kv2aos(&u, val + i); }
    auto factor = [&](const Piece& p) { return p.word < 25 ? vs[shapes[p.shape].at] : val[p.shape]; };
    // dest[word], over the groups
    static thread_local KV family[32][2], dest[WORDS][2]; static thread_local K odd[WORDS][128]; assert(families.size() <= 32);
    for (size_t f = 0; f < families.size(); f++) { K g[128] = {}; for (auto& p : families[f].terms) g[p.call / 4] ^= E[p.call & 3][p.equation]; to_kv(g, 128, family[f]); }
    for (int i = 0; i < WORDS; i++) if (rare_word[i]) memset(odd[i], 0, 2048);
    for (size_t i = 0; i < rare.size(); i += 64) { K f[2][64] = {}; KV x[2]; size_t m = std::min<size_t>(64, rare.size() - i);
      for (size_t j = 0; j < m; j++) { auto& p = rare[i + j]; f[0][j] = E[p.call & 3][p.equation]; f[1][j] = factor(p); }
      to_kv(f, 128, x); km(x, x + 1, &t); kv2aos(&t, f[0]); for (size_t j = 0; j < m; j++) odd[rare[i + j].word][rare[i + j].call / 4] ^= f[0][j]; }
    for (int i = 0; i < WORDS; i++) { bool some = rare_word[i]; if (some) to_kv(odd[i], 128, dest[i]); else if (by_word[i].empty()) k0(dest[i]), k0(dest[i] + 1);
      for (auto [f, h] : by_word[i]) { SE e; sex(factor({0, 0, (u16)i, (u16)h}), &e); for (int k = 0; k < 2; k++) if (some) kse(family[f] + k, &e, &t), ka(dest[i] + k, &t); else kse(family[f] + k, &e, dest[i] + k); some = true; } }
    static thread_local u8 planes[16][1024 + 128];
    auto store = [&](const KV* x, int n, int at) { for (int k = 0; k < n; k++) UN for (int p = 0; p < 16; p++) VS(planes[p] + at + 64 * k, x[k].p[p]); };
    auto load = [&](int n, KV* x) { for (int k = 0; k < n; k++) UN for (int p = 0; p < 16; p++) x[k].p[p] = VL(planes[p] + 64 * k); };
    std::vector<int> state, spare, all; for (int i = 0; i < 30; i++) { all.push_back(comp(i)); (i < 25 ? state : spare).push_back(comp(i)); }
    KV* v = w.take(5 * nl); for (int p = 0; p < 5; p++) { for (int k = 0; k < HR; k++) store(dest[50 + HR * p + k], 2, groups * k); load(nl, v + nl * p); }
    w.parts.push_back({0, s.lanes, false, spare, v, 0, 0, spare_live});
    // lanes
    powers(r.theta[0], K1, 4, tp); K along = K1 ^ kget(tp + 1, 0) ^ kget(tp + 2, 0) ^ kget(tp + 3, 0), geo = mul(along, hs(tp)), back = frob(r.theta[1], 6);
    auto images = [&](K f, KV* o) { SE e; sex(f, &e); kse(UNIT, &e, o); kse(UNIT + 1, &e, o + 1); };
    KV *own = w.take(4), *next = w.take(50), tau, m[6]; images(mul(r.kappa, geo), own); images(mul(sq(r.kappa), geo), own + 2);
    w.parts.push_back({0, s.lanes, true, {}, 0, r.lagrange}); w.parts.back().mixed = {{own_mix, own}, {own_mix + 1, own + 2}};
    powers(r.tau, K1, 1, &tau); through_inverse(&tau, &xp, back, m);
    { K g[64] = {}; memcpy(g, r.kappa_g, 400); aos2kv(g, &t); km(&t, m + 5, &u);
      for (int x = 0; x < 5; x++) kms(m + x, g[x] ^ g[x + 5] ^ g[x + 10] ^ g[x + 15] ^ g[x + 20], &t), ka(&u, &t);
      kms(&u, along, &t); kv2aos(&t, g); for (int l = 0; l < 25; l++) images(g[l], next + 2 * PIx(l % 5, l / 5)); }
    w.parts.push_back({groups, s.lanes - groups, true, state, next, r.lagrange});
    // inputs
    through_inverse(vp, &xp, back, m); K mf[6][64]; from_kv(m, 384, mf); static thread_local KV sums[2][6], first[25][2];
    for (int i = 0; i < ng; i++) for (int x = 0; x < 5; x++) { sums[i][x] = dest[x][i]; for (int k = 5; k < 25; k += 5) ka(sums[i] + x, dest[x + k] + i); }
    for (int l = 0; l < 25; l++) { SE e[6]; for (int x = 0; x < 6; x++) sex(mf[x][l], e + x);
      for (int i = 0; i < ng; i++) { sums[i][5] = dest[l][i]; dots(sums[i]->p, 16, e, 1, 6, first[PIx(l % 5, l / 5)][i].p); } }
    // the first lanes, then outputs, pads and the top bits of the quotients
    from_kv(r.lagrange, 64 * nl, lag); quotient_weights(r, geo, y); int rows = QUOTIENT - OUTPUT, nb = (groups + rows + 63) / 64; v = w.take(30 * nb); KV last[2], rest[2]; to_kv(lag + s.lanes - groups, groups, last);
    KV pads[2]; images(sq(xq[2]), pads); from_kv(UNIT, 128, a); from_kv(pads, 128, a + 128); memset(a + 256, 0, 256);
    for (int i = 0; i < 30; i++) {
      if (i < 25) { SE e; sex(mul(r.kappa_g[i], geo), &e); store(first[i], 2, 0); for (int k = 0; k < ng; k++) kse(last + k, &e, &t), ka(dest[25 + i] + k, &t); store(dest[25 + i], 2, groups); }
      else if (i == 25) memset(planes, 0, sizeof planes);
      memcpy(flat + groups, a + 9 * i, 144); top_weights(y, i, flat); to_kv(flat + groups, rows - groups, rest); store(rest, 2, 2 * groups); load(nb, v + nb * i); }
    w.parts.push_back({0, groups, false, all, v, 0, 0, block_live, OUTPUT, rows});
    KV* phase[2]; for (int p = 0; p < 2; p++) { phase[p] = w.take((s.slots + 63) / 64); for (int o = 0; o < 2; o++) memcpy(flat + half * o, y[o] + half * p, 16 * half); to_kv(flat, s.slots, phase[p]); }
    w.parts.push_back({QUOTIENT, s.slots, true, {}, 0, phase[1], phase[0]}); w.parts.back().mixed = {{&quotient_mix, 0}};
    // the constant term
    K pub = K0, t64 = mul(kget(&tau, 63), r.tau), t128 = sq(t64); for (int k = 0; k < HR; k++) { K e = K0; for (int g = 0; g < groups; g++) e ^= lag[groups * k + g]; kmask(&tau, RCi(k), &t); pub ^= mul(e, hs(&t)); }
    pub = mul(mul(pub, r.kappa_g[0]), mul(K1 ^ t64, K1 ^ t128));
    std::vector<u64> words(rel.public_words + 1); public_words(r.x, words.data());
    for (auto& f : fixed) { const Term& h = f.t; K e = K0, x = K0; for (u16 q : f.equations) e ^= E[0][q]; const u64 one[2] = {h.value}, *src = h.kind == Term::PUBLIC ? words.data() : one;
      if (h.spread) { if (src[h.lo >> 6] >> (h.lo & 63) & 1) x = sv[h.at + h.n] ^ sv[h.at]; }
      else if (h.n <= 64) { u64 bits = (((u128)src[(h.lo >> 6) + 1] << 64 | src[h.lo >> 6]) >> (h.lo & 63)) & (h.n == 64 ? ~0ULL : (1ULL << h.n) - 1); for (; bits; bits &= bits - 1) x ^= vs[h.at + __builtin_ctzll(bits)]; }
      else { assert(!((h.lo | h.at) & 63)); k0(&u); for (int i = 0; i < h.n; i += 64) kmask(vp + (h.at + i) / 64, src[(h.lo + i) / 64] & (h.n - i >= 64 ? ~0ULL : (1ULL << (h.n - i)) - 1), &t), ka(&u, &t); x = hs(&u); }
      pub ^= mul(e, x); }
    w.pub = pub; for (auto& [e, h] : port_terms) w.ports.push_back({h.call, h.lo, h.n, mul(E[0][e], vs[h.at]), r.v[4]});
  }
  void linear_part(const Rows& w, const LeafRecord& r, const KV (*own)[4], std::vector<Pair>& pairs, Correlation& loose) const override {
    static thread_local K E[4096], y[2][1024], flat[1024], vs[640]; static thread_local KV ev[64], shape[1024], word[WORDS], in[25]; KV tp[4], sum[4] = {}, x[4], t, nw[25], last[2], wt[16]; K lag[1024];
    powers(r.tau, K1, 4, tp); next_weights(r, tp, nw); from_kv(r.lagrange, 1024, lag); to_kv(lag + s.lanes - groups, groups, last);
    auto add = [&](const KV* f, K c) { SE e; sex(c, &e); for (int k = 0; k < 4; k++) kse(f + k, &e, &t), ka(sum + k, &t); };
    for (int i = 0; i < 25; i++) { pairs.emplace_back(); for (int k = 0; k < 4; k++) kms(nw + i, kget(tp + k, 0), pairs.back().u + k); fold_rows(w, groups, s.lanes - groups, r.lagrange, comp(i), pairs.back().v);
      add(own[comp(i)], own_weight(r, i)); fold_rows(w, OUTPUT, groups, last, comp(i), x); add(x, r.kappa_g[i]); }
    fold_rows(w, 0, s.lanes, r.lagrange, comp(27), x); add(x, r.kappa_g[25]); quotient_weights(r, K1, y);
    for (int i = 0; i < 30; i++) { top_weights(y, i, flat); to_kv(flat + TOP - OUTPUT, 2 * tops, wt); fold_rows(w, TOP, 2 * tops, wt, comp(i), x); add(x, K1);
      for (int o = 0; o < 2; o++) memcpy(flat + half * o, y[o] + half * (i / 15), 16 * half);
      to_kv(flat, s.slots, wt); fold_rows(w, QUOTIENT, s.slots, wt, comp(i), x); add(x, beta(i % 15)); }
    pairs.emplace_back(); memcpy((void*)pairs.back().u, tp, 4096); memcpy((void*)pairs.back().v, sum, 4096);
    // the glue, call by call
    from_kv(ev, 64 * equation_weights(r, ev), E); powers(r.v[4], K1, 8, ev); from_kv(ev, 512, vs + 64);
    for (size_t i = 0; i < shapes.size(); i++) { auto& h = shapes[i]; K g[64] = {};
      if (h.spread) for (int j = 0; j < h.n; j++) g[h.lo] ^= vs[64 + h.at + j]; else memcpy(g + h.lo, vs + 64 + h.at, 16 * h.n);
      aos2kv(g, shape + i); }
    for (size_t i = 0; i < pieces.size();) { int c = pieces[i].call, G = c / 4, last_equation = -1; bool used[WORDS] = {}; SE e; memset((void*)word, 0, 25 * sizeof(KV));
      for (; i < pieces.size() && pieces[i].call == c; i++) { auto& p = pieces[i]; if (p.equation != last_equation) sex(E[last_equation = p.equation], &e);
        if (used[p.word]) kse(shape + p.shape, &e, &t), ka(word + p.word, &t); else kse(shape + p.shape, &e, word + p.word), used[p.word] = true; }
      weights_through_inverse(word, in);
      for (int l = 0; l < 25; l++) { loose.add(c & 3, in + l, w.at(G, comp(l))); if (used[25 + l]) loose.add(c & 3, word + 25 + l, w.at(OUTPUT + G, comp(l))); }
      for (int k = 0; k < SPARES * HR; k++) if (used[50 + k]) loose.add(c & 3, word + 50 + k, w.at(groups * (k % HR) + G, comp(25 + k / HR))); }
  }
};
