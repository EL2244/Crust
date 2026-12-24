// node.h: the merge proofs of Section 4 (six rounds) and Part 5 (eight rounds): types, queries, records, Check, and a node as the content of a slot
#pragma once
#include "sinks.h"

static const Blake G_LOG("logged merges: G");
// -DUNSIZED gives the variant of uncapped-merge-ladder.md: no sizes or heights, and evaluations in K[y], y^2 = beta_64 y + 1, sent in two parts
#ifdef UNSIZED
constexpr bool SIZED = false;
#else
constexpr bool SIZED = true;
#endif
constexpr int SIZE_CAP = 8190, HEIGHT_CAP = 64, SHOWN_CAP = 1 << 14, FAMILIES = 4, PACKS = 13, PARTS = SIZED ? 1 : 2, ROUND3 = 316 + 64 * PARTS, GRIND2 = SIZED ? 18 : 20;
enum Label : u8 { L_CHAIN = 1, L_ID, L_ROUND /* + round - 1 */, L_NODE_NAME = 16, L_SLOT_NAME = 18, L_MASK };
struct Query { Bytes b; Query& put(const void* p, size_t n) { b.insert(b.end(), (const u8*)p, (const u8*)p + n); return *this; }
  Query& num(u64 x, int n) { assert(n <= 8); return put(&x, n); } Query& head(const Head& h) { return put(h.b, 32); } Head ask() const { assert(b.size() != 37); return G_LOG.head(b.data(), b.size()); } };

struct NodeType;
struct NodeRecord : Record {
  struct Slot { u8 type = 0; u16 size = 0; bool live = true; const Record* child = 0; Head name; K value, omega[PARTS], mask; };
  const NodeType* T; Slot slot[4];
  u8 digest[8][64]; u32 nonce[8]; Head link;
  Blake::Answer rho1, rho2;
  K xi1, xi2, xi3[PARTS], xi4, xi5, theta; int pos[32];
  K LA[64], LB[128], mix[4];           // Lagrange weights at xi1 and xi2; the weight of each slot's row in the vector that is opened
  K packs[16], rounds[4], port[4];     // (U + xi3 U')(xi) on packs and round bits; the weights on the port
  K point[PARTS][64];                         // the row vector a of the evaluation point
  mutable KV (*fixed)[LANES] = 0;      // (U + xi3 U')(xi) for each family that is needed
  mutable KV (*opened)[16] = 0;        // [position][vector]: planes 0-7 psi_i(z_p), planes 8-9 psi-hat_i(z_p)
  ~NodeRecord() { free(fixed); free(opened); }
};
// On the wire a body leaves out the subroots that its paths reach; missing marks them until Check has filled them in
struct NodeBody : Body { mutable Bytes message[8]; Bytes columns, paths; mutable u64 missing = 0; };
static const Content* KIND[16];        // by type byte
static const Content* FAMILY[FAMILIES];

// The challenge of round 2: the variables, the point (a, a')
struct RoundTwo { Variables v; K a[PARTS][64], a2[16 * 28];
  // The weight of pack k of group j in part p of the word times a'. In the variant, packs 2 i and 2 i + 1 of a row of the word form one entry
  K pack(int p, int j, int k) const { if (SIZED) return a2[16 * j + k]; k += PACKS * j; return !p ? a2[k] : k & 1 ? a2[k - 1] ^ mul(a2[k], beta(64)) : a2[k + 1]; } };
// The parts of an evaluation, from dot(i, p) = the sum of part i of a times part p of P'
template <class F> inline void evaluation(F dot, K* o) { o[0] = dot(0, 0); if (PARTS == 2) { K h = dot(1, 1); o[0] ^= h; o[PARTS - 1] = dot(0, 1) ^ dot(1, 0) ^ mul(h, beta(64)); } }

struct NodeType : Content {
  const char* name; int f, ell, t, r, subroots, rounds, mu, seed; Grid grid; int grind[8];
  u32 admits = 0; Head id;
  // derived
  int m, side, depth, groups, lanes, nb, main_lanes, vectors, chunks, n2, ng, nz, vecs;
  StringShape column; Placed message[8];
  int per;                             // blocks of columns in a group of 64 calls
  std::vector<short> path_calls;
  // Block b of all columns lies side by side, so that its cells share pi_2. Steps of paths fill the gaps
  int column_call(int q, int b) const { return 64 * (b / per) + t * (b % per) + q; }
  int path_call(int q, int d) const { return path_calls[q * depth + d]; }
  Ks sum1, sum2; u16 denominators[128];
  int stratum(int i) const { return (long)i * ell / t; }
  bool eight() const { return rounds == 8; }
  NodeType(int type_, const char* name_, int f_, int G, int W, int ell_, int t_, int r_, int sub, std::array<int, 8> b) : name(name_), f(f_), ell(ell_), t(t_), r(r_), subroots(sub), grid{G, W} {
    type = type_; rounds = f == 4 ? 8 : 6; mu = f == 4 ? 2 : 1; seed = f == 4 ? 2 : 4; std::copy(b.begin(), b.end(), grind);
    m = GATES + (eight() ? FAMILIES : 0); side = grid.side(); depth = __builtin_ctz(ell / sub); vecs = eight() ? 1 : f;
    groups = f * grid.bit_groups(); lanes = groups / mu; column = {8 * lanes, T_COLUMN, false}; nb = column.calls();
    main_lanes = lanes - (nb - 1); vectors = nb + 1; assert(main_lanes > 16 * (nb - 1) && nb <= 15 && t <= 32);
    chunks = (r + 64) / 64; n2 = 5 * (side - 1) + 1; ng = mu * ROW + r; nz = eight() ? 2 * ROW + 255 : ROW + 131;
    int six[] = {64 * sub + 64, 2 * seed * ng, 16 * ROUND3 * f, 16 * n2 * f, 16 * (2 * m - 1 + ROW) * f, 2 * nz};
    int more[] = {six[0], six[1], six[2], six[3], 16 * (2 * m - 1) * f, 16 * (4 * (f - 1) + 1), 16 * ROW, 2 * nz};
    family = vecs == 2 ? 3 : 2; wide_rows = vecs;
    per = 64 / t; std::vector<int> owner(t * (nb + depth), -1); for (int b = 0; b < nb; b++) for (int q = 0; q < t; q++) owner.at(column_call(q, b)) = b;
    for (int c = 0; c < (int)owner.size(); c++) { int b = owner[c]; if (b < 0) { path_calls.push_back(layout.add(true, true, pad_lane(T_NODE))); continue; }
      layout.add(true, b == nb - 1, b == nb - 1 ? pad_lane(T_COLUMN) : 0); if (b) layout.prev[c] = c - column_call(0, b) + column_call(0, b - 1); }
    for (int i = 0; i < rounds; i++) { StringShape s{(eight() ? more : six)[i], T_MESSAGE + i, i == 0 || i == rounds - 1}; message[i] = {s, layout.add(s, i > 0)}; }
    port = message[0]; port_symbol = 32 * sub;
    auto sums = [](int points, int n) { Ks s(n, K0); std::vector<u16> X(1024); for (int x = 0; x < points; x++) { x_basis_b(x, n, X.data()); for (int i = 0; i < n; i++) s[i] ^= kfromb(X[i]); } return s; };
    sum1 = sums(64, 316); sum2 = sums(side, n2);
    for (int i = 0; i < side; i++) { u16 d = 1; for (int j = 0; j < side; j++) if (j != i) d = b16(d, WB[i ^ j]); denominators[i] = binv(d); }
  }
  size_t body_bytes() const { size_t n = (size_t)t * (column.bytes + 64 * depth); for (int i = 0; i < rounds; i++) n += message[i].shape.bytes; return n; }
  u64 reached(const NodeRecord& n) const { u64 m = 0; for (int q = 0; q < t; q++) m |= 1ULL << (n.pos[q] >> depth); return m; }
  Bytes wire(const NodeRecord& n, const NodeBody& b) const { Bytes o; u64 m = reached(n); for (int i = 0; i <= subroots; i++) if (i == subroots || !(m >> i & 1)) o.insert(o.end(), &b.message[0][64 * i], &b.message[0][64 * i] + 64);
    for (int i = 1; i < rounds; i++) o.insert(o.end(), b.message[i].begin(), b.message[i].end()); o.insert(o.end(), b.columns.begin(), b.columns.end()); o.insert(o.end(), b.paths.begin(), b.paths.end()); return o; }
  bool unwire(const NodeRecord& n, const Bytes& w, NodeBody& b) const { u64 m = b.missing = reached(n); if (w.size() != body_bytes() - 64 * __builtin_popcountll(m)) return false;
    const u8* p = w.data(); auto get = [&](Bytes& o, size_t k) { o.assign(p, p + k); p += k; };
    b.message[0].assign(message[0].shape.bytes, 0); for (int i = 0; i <= subroots; i++) if (i == subroots || !(m >> i & 1)) memcpy(&b.message[0][64 * i], p, 64), p += 64;
    for (int i = 1; i < rounds; i++) get(b.message[i], message[i].shape.bytes); get(b.columns, t * column.bytes); get(b.paths, 64 * t * depth); return true; }
  int nonce_bytes(int i) const { return (grind[i] + 13) / 8; }
  // Lane u of a column (four symbols; 16 mu rows each) lies in vector lane_vector(u) at place lane_place(u): the last nb - 1 lanes are lane 16 of blocks 0 .. nb - 2
  int lane_vector(int u) const { return u < main_lanes ? u / 16 : nb; }
  int lane_place(int u) const { return u < main_lanes ? u % 16 : u - main_lanes; }
  int lane_at(int v, int k) const { int u = v < nb ? 16 * v + k : main_lanes + k; return u < (v < nb ? main_lanes : lanes) ? u : -1; }
  // places in the messages, in elements
  int at_p1(int c) const { return ROUND3 * c; }
  int at_j(int c) const { return eight() ? (2 * m - 1) * c : (2 * m - 1 + ROW) * c; }
  int at_v(int c) const { return eight() ? 0 : at_j(c) + 2 * m - 1; }
  int v_message() const { return eight() ? 6 : 4; }

  // ------------------------------------------------------------ queries (Part 6)
  void name_slots(NodeRecord& n) const {
    for (int c = 0; c < f; c++) { auto& s = n.slot[c]; if (!s.live) continue;
      s.name = Query().head(id).num(L_SLOT_NAME, 1).num(n.height, SIZED).num(s.type, 1).num(c, 1).num(s.size, 2 * SIZED).head(s.child->name).put(n.digest[0], DIGEST).ask(); }
  }
  Blake::Answer outer(const NodeRecord& n, int i) const {
    Query w; if (i) w.head(n.link).num(L_ROUND + i, 1); else { w.head(id).num(L_ROUND, 1).num(n.height, SIZED); for (int c = 0; c < f; c++) w.num(n.slot[c].type, 1).num(n.slot[c].size, 2 * SIZED).head(n.slot[c].name); }
    w.put(n.digest[i], DIGEST); if (i == 2) for (int c = 0; c < f; c++) w.put(n.slot[c].omega, 16 * PARTS);
    u8 q[37]; memcpy(q, w.ask().b, 32); memcpy(q + 32, n.nonce + i, 4); q[36] = grind[i]; return G_LOG.ask(q, 37);
  }
  // Round i from 0. With search, the least nonce that grinds and gives a valid challenge is taken
  bool ask(NodeRecord& n, int i, bool search, u32 start = 0) const {
    if (!i) name_slots(n);
    Head before = n.link;
    u32 end = nonce_bytes(i) < 4 ? 1u << 8 * nonce_bytes(i) : -16; if (search) n.nonce[i] = 0;
    Blake::Answer a = outer(n, i); if (search) a.m[8] = n.nonce[i] = Blake::grind(a, 8, grind[i], end, start);
    u32 o[16]; a.block(0, o); if (n.nonce[i] >= end || o[8] & ((1u << grind[i]) - 1)) return false;
    memcpy(n.link.b, o, 32); alignas(64) K k[8]; if (i > 1) a.read(1, k, 128);
    if (i == 0) n.rho1 = a;
    if (i == 1) n.rho2 = a;
    if (i == 2) { n.xi1 = k[0]; memcpy(n.xi3, k + 1, 16 * PARTS); K s[6]; s_chain(n.xi1, 6, s); Ks l(64); l[0] = K1;
      KV t, u; for (int b = 0; b < 6; b++) { kb(s[b], &t); t.p[0] = vx(t.p[0], byte_vector([&](int x) { return WB[x >> b] ^ 1; })); if (b) { KV y = u; km(&y, &t, &u); } else u = t; } kv2aos(&u, n.LA); }
    if (i == 3) { n.xi2 = k[0]; K p[128], s = K1; memset(n.LB, 0, sizeof n.LB); for (int x = 0; x < side; x++) p[x] = s, s = mul(s, n.xi2 ^ kfromb(WB[x]));
      s = K1; for (int x = side; x--;) n.LB[x] = kb16(mul(p[x], s), denominators[x]), s = mul(s, n.xi2 ^ kfromb(WB[x]));
      for (int c = 0; c < f; c++) if (n.slot[c].live) n.slot[c].mask = kload(Query().head(n.link).num(L_MASK, 1).num(c, 1).head(n.slot[c].child->name).ask().b); }
    if (i == 4) n.xi4 = k[0];
    if (i == (eight() ? 5 : 4)) { n.xi5 = k[1]; if (eight()) lagrange(n.xi5, f, n.mix); else for (int c = 0; c < f; c++) n.mix[c] = c ? mul(n.mix[c - 1], n.xi5) : K1; }
    if (i == rounds - 2) { n.theta = k[2]; if (in_k64(n.theta)) return n.link = before, search && ask(n, i, true, n.nonce[i] + 1); }
    if (i == rounds - 1) for (int q = 0; q < t; q++) n.pos[q] = stratum(q) + ((u64)((u32*)k)[q] * (stratum(q + 1) - stratum(q)) >> 32);
    return true;
  }
  void round_two(const NodeRecord& n, RoundTwo& x) const { n.rho2.read(1, &x, offsetof(RoundTwo, a2) + 256 * grid.G); }
  void name_node(NodeRecord& n) const { Query w; w.head(n.link).num(L_NODE_NAME, 1); for (int c = 0; c < f; c++) w.put(&n.slot[c].value, 16); n.name = w.ask(); }
  // The native rules on the header; types and sizes of live slots come from the children
  bool header(NodeRecord& n) const {
    n.T = this; n.kind = this; int total = f; bool any = false;
    for (int c = 0; c < f; c++) { auto& s = n.slot[c];
      if (s.live) { s.type = s.child->kind->type; s.size = s.child->slots; if (SIZED && s.child->height >= n.height && s.type) return false; any |= s.type != 0; }
      else if (s.type == 0 || (s.type == 1 && s.size)) return false;
      if (s.type >= 16 || !(admits >> s.type & 1)) return false;
      total += s.size; }
    n.slots = total; return any && (SIZED ? total <= SIZE_CAP && n.height <= HEIGHT_CAP : total <= SHOWN_CAP);      // with no sizes, total counts the slots shown
  }
  // The parts of (U + xi3 U')(xi) that all slots share
  void shared_weights(NodeRecord& n, const RoundTwo& x) const {
    K wa = dot(x.v.a, n.LA, 64), a[64], b[64];
    K e0 = K0; for (int i = 0; i < 4; i++) { for (int j = 0; j < grid.G; j++) a[j] = n.LB[4 * j + i]; e0 ^= mul(dot(a, x.v.b, grid.G), x.v.c[C_ROUND + i]); }
    for (int i = 0; i < 4; i++) n.rounds[i] = mul(mul(e0, wa), beta(i));
    for (int k = 0; k < PACKS; k++) { n.packs[k] = K0; for (int p = 0; p < PARTS; p++) { for (int j = 0; j < grid.G; j++) a[j] = n.LB[4 * j], b[j] = x.pack(p, j, k); n.packs[k] ^= mul(n.xi3[p], dot(a, b, grid.G)); } }
    phi_port_weights(grid, x.v, n.port); memcpy(n.point, x.a, sizeof x.a);
  }
  bool needs(const NodeRecord& n, int fam) const { if (eight()) return true; for (int c = 0; c < f; c++) if (KIND[n.slot[c].type]->family == fam) return true; return false; }
  void fixed_weights(const NodeRecord& n, const RoundTwo& x) const {
    if (n.fixed) return;
    n.fixed = (KV(*)[LANES])aligned_alloc(64, sizeof(KV) * FAMILIES * LANES); KV base[LANES], t; static thread_local FixedWeights w; KV conj[2]; FixedWeights::fold_conjugates(n.LA, conj);
    for (int l = 0; l < 25; l++) kms(BETA + (l & 1), n.packs[l >> 1], base + l);
    k0(base + 25); for (int i = 0; i < 4; i++) kset(base + 25, i, n.rounds[i]); kset(base + 25, 20, mul(n.packs[12], beta(64)));
    for (int fam = 0; fam < FAMILIES; fam++) if (needs(n, fam)) {
      KV* u = n.fixed[fam]; memcpy((void*)u, base, sizeof base); if (!fam || !FAMILY[fam]) continue;
      w.clear(); FAMILY[fam]->fixed(x.v, w);
      { K s = K0; for (int i = 0; i < std::min(grid.W, w.tied); i++) s ^= mul(x.v.row[i], n.LB[grid.wide_cell(i)]); KV y[LANES]; FixedWeights::ties(x.v, mul(s, n.LA[0]), y); for (int l = 0; l < LANES; l++) ka(u + l, y + l); }
      for (auto* b : w.bits) if (b->w < grid.W) { KV y; kms(conj, n.LB[4 * grid.G + 2 * b->w], &y); kms(conj + 1, n.LB[4 * grid.G + 2 * b->w + 1], &t); ka(&y, &t); kma(&y, &b->coef, u + b->lane); }
      kmask(u + 25, (1ULL << 21) - 1, u + 25);
    }
  }
  void fixed_weights(const NodeRecord& n) const { if (!n.fixed) { static thread_local RoundTwo x; round_two(n, x); fixed_weights(n, x); } }
  // The verifier's work on a node whose children have records: header, challenges, native values, name
  bool derive(NodeRecord& n) const {
    if (!header(n)) return false;
    for (int i = 0; i < rounds; i++) if (!ask(n, i, false)) return false;
    static thread_local RoundTwo x; static thread_local Fold* F = new Fold; round_two(n, x); shared_weights(n, x); fixed_weights(n, x);
    F->prepare(&x.v, grid, n.LA, n.LB, n.xi4, m);
    for (int c = 0; c < f; c++) if (n.slot[c].live) { const Record& ch = *n.slot[c].child;
      n.slot[c].value = F->run(ch) ^ mul(n.slot[c].mask, F->tp[G_ZERO]) ^ (eight() ? F->tp[GATES + ch.kind->family] : K0); }
    name_node(n); return true;
  }

  // ------------------------------------------------------------ multipliers, as polynomials with 64 lanes
  // Z(h, v, j): coefficient j for vector v; h < seed are the pairs of psi, h = 4 is psi-hat
  int z_len() const { return std::max(64 * chunks, 128 * mu) + 2; }
  V* Z(V* z, int h, int v, int j) const { return z + (((long)h * vectors + v) * z_len() + j) * 2; }
  size_t z_size() const { return 5L * vectors * z_len() * 2; }
  // The seeds: psi'[block][chunk][plane], then psi''[place][chunk][plane]; byte j of a chunk belongs to coefficient 64 chunk + j
  const V* seeds(const NodeRecord& n) const { static thread_local V* s = alloc<V>(100 * 48); n.rho1.read(1, s, (size_t)(nb + 68) * chunks * 128 * seed); return s; }
  template <int N> void psi_(const V* s, V* z) const {
    static thread_local V t[3][64 * 8]; V in[64]; const V* second = s + nb * chunks * N;
    for (int c = 0; c < chunks; c++) {
      for (int p = 0; p < N; p++) { t64(second + N * c + p, N * chunks, t[0] + p, N);
        for (int i = 0; i < 64; i++) in[i] = second[((64 + (i & 3)) * chunks + c) * N + p]; t64(in, 1, t[1] + p, N);
        for (int i = 0; i < 64; i++) in[i] = i / 4 < nb - 1 ? s[(i / 4 * chunks + c) * N + p] : ZV; t64(in, 1, t[2] + p, N); }
      for (int v = 0; v < vectors; v++) for (int j = 0; j < 64; j++) { V u[N], o[N]; bool on = 64 * c + j <= r;
        UN for (int p = 0; p < N; p++) u[p] = v == nb ? t[2][N * j + p] : _mm512_set1_epi8(((const u8*)(s + (v * chunks + c) * N + p))[j]);
        if (on) mul<N>(t[v == nb] + N * j, u, o);
        UN for (int p = 0; p < N; p++) Z(z, p >> 1, v, 64 * c + j)[p & 1] = on ? o[p] : ZV; }
    }
  }
  void psi(const NodeRecord& n, V* z) const { if (seed == 4) psi_<8>(seeds(n), z); else psi_<4>(seeds(n), z); }
  // bin: gamma -> its coordinates on X_0(theta) .. X_127(theta)
  void bin_map(const NodeRecord& n, LinearMap& M) const { KV x[2]; K a[128], b[128]; x_basis(n.theta, K1, 2, x); from_kv(x, 128, a); bool ok = invert_map(a, b); assert(ok); M.set(b); }
  // gamma for the 64 rows of group g
  void gammas(const NodeRecord& n, const KV* la, int g, KV* y) const {
    int c = g / grid.bit_groups(), x = g % grid.bit_groups(); kms(la, mul(n.mix[c], n.LB[x]), y);
    if (x >= 4 * grid.G) { KV t; x -= 4 * grid.G; kms(BETA + (x & 1), mul(n.mix[c], n.LB[grid.wide_cell(x / 2)]), &t); ka(y, &t); }
  }
  static u64* dual_matrices() { static u64 d[4]; if (!d[0]) for (int k = 0; k < 4; k++) { u8 c[8]; for (int u = 0; u < 8; u++) c[u] = DUAL[8 * (k & 1) + u] >> 8 * (k >> 1); d[k] = mcols(c); } return d; }
  void psi_hat(const NodeRecord& n, V* z) const {
    LinearMap M; bin_map(n, M); KV la, y; static thread_local KV t[16]; aos2kv(n.LA, &la); const u64* d = dual_matrices();
    for (int v = 0; v < vectors; v++) for (int p = 0; p < mu; p++) {
      for (int k = 0; k < 16; k++) { int u = lane_at(v, k); if (u < 0) k0(t + k); else gammas(n, &la, u * mu + p, &y), M.apply(&y, t + k); }
      for (int q = 0; q < 16; q++) { V a[16], o[16]; UN for (int k = 0; k < 16; k++) a[k] = p2l(t[k].p[q]); tq8(a, o); tq8(a + 8, o + 8);
        UN for (int i = 0; i < 8; i++) { V l = permb2(o[i], EVEN, o[8 + i]), h = permb2(o[i], ODD, o[8 + i]), *w = Z(z, 4, v, (8 * q + i) * mu), c = vx(af(l, d[0]), af(h, d[1])), e = vx(af(l, d[2]), af(h, d[3]));
          for (int s = 0; s < mu; s++, w += 2) if (!(s & p)) w[0] = p ? vx(w[0], c) : c, w[1] = p ? vx(w[1], e) : e; } }      // the dual of X^p is 1 + X, or 1
    }
  }
  // The multipliers at the opened points
  void open_multipliers(const NodeRecord& n) const {
    if (n.opened) return;
    n.opened = (KV(*)[16])alloc<KV>(16 * 32); static thread_local V* z = alloc<V>(5 * 16 * 712 * 2); psi(n, z); psi_hat(n, z);
    static thread_local BM lo[64][4], hi[16][4]; u16 X[64];
    for (int q = 0; q < t; q += 4) {
      for (int e = 0; e < 4; e++) { int x = n.pos[std::min(q + e, t - 1)]; x_basis_b(x, 64, X); for (int j = 0; j < 64; j++) lo[j][e] = bm(X[j]); x_basis_b(x >> 6, 16, X); for (int j = 0; j < 16; j++) hi[j][e] = bm(X[j]); }
      for (int h = 0; h < 5; h++) if (h < seed || h == 4) for (int v = 0; v < vectors; v++) for (int c = 0, len = h < 4 ? r + 1 : 128 * mu; c < len; c += 64) {
        V l[4] = {}, g[4] = {}; const V* y = Z(z, h, v, c);
        for (int j = 0, J = std::min(64, len - c); j < J; j++) { V a = y[2 * j], b = y[2 * j + 1]; UN for (int e = 0; e < 4; e++) bma(a, b, lo[j][e], l[e], g[e]); }
        UN for (int e = 0; e < 4; e++) { V* o = n.opened[q + e][v].p + 2 * h; bma(l[e], g[e], hi[c / 64][e], o[0], o[1]); } }
    }
  }
  // A column as vectors of 64 symbols: pairs of planes
  void column_planes(const u8* col, V (*o)[2]) const {
    alignas(64) u64 x[16] = {}; for (int k = 0; k < nb; k++) { alignas(64) u8 b[136] = {}; memcpy(b, col + 136 * k, std::min(136, column.bytes - 136 * k)); if (k < nb - 1) memcpy(x + k, b + 128, 8);
      o[k][0] = permb2(VL(b), EVEN, VL(b + 64)); o[k][1] = permb2(VL(b), ODD, VL(b + 64)); }
    o[nb][0] = permb2(VL(x), EVEN, VL(x + 8)); o[nb][1] = permb2(VL(x), ODD, VL(x + 8));
  }
  // S-hat(xi4; v), with the linear gates
  K gate_sum(const NodeRecord& n, const KV* v, const K* pw) const { K g[256]; gates(v, g); K s = dot(g, pw, GATES); if (eight()) for (int i = 0; i < FAMILIES; i++) s ^= mul(pw[GATES + i], kdot(v, n.fixed[i], LANES)); return s; }

  // ------------------------------------------------------------ Check. Bits: 1 paths, 2 digests, 4 .. 128 checks (1) .. (6), 256 lengths
  int check(const Record& r_, const Body& b_, State* in) const override {
    auto& n = (const NodeRecord&)r_; auto& b = (const NodeBody&)b_; int bad = 0;
    for (int i = 0; i < rounds; i++) if ((int)b.message[i].size() != message[i].shape.bytes) return 256;
    if ((int)b.columns.size() != t * column.bytes || (int)b.paths.size() != 64 * t * depth) return 256;
    for (int q0 = 0; q0 < t; q0 += 8) {           // eight columns at a time
      int w = std::min(8, t - q0); V A[25] = {}; alignas(64) u64 blk[8][24] = {};
      auto permute = [&](auto call) { if (in) for (int u = 0; u < w; u++) for (int l = 0; l < 25; l++) in[call(q0 + u)].lane[l] = A[l][u]; kp8(A); };
      auto add = [&] { V x[8], y[8]; for (int h = 0; h < 3; h++) { for (int u = 0; u < 8; u++) x[u] = VL(blk[u] + 8 * h); tq8(x, y); for (int i = 0; i < (h < 2 ? 8 : 1); i++) A[8 * h + i] = vx(A[8 * h + i], y[i]); } };
      for (int k = 0; k < nb; k++) { for (int u = 0; u < w; u++) column.block(&b.columns[(q0 + u) * column.bytes], k, blk[u]); add(); permute([&](int q) { return column_call(q, k); }); }
      for (int d = 0; d < depth; d++) { V x[8] = {}, y[8]; int side_ = 0;
        for (int u = 0; u < w; u++) x[u] = VL(&b.paths[64 * ((q0 + u) * depth + d)]), side_ |= (n.pos[q0 + u] >> d & 1) << u;
        tq8(x, y); for (int i = 0; i < 8; i++) { V h = A[i]; A[i] = _mm512_mask_blend_epi64(side_, h, y[i]); A[8 + i] = _mm512_mask_blend_epi64(side_, y[i], h); A[17 + i] = ZV; }
        A[16] = _mm512_set1_epi64(pad_lane(T_NODE)); permute([&](int q) { return path_call(q, d); }); }
      V o[8]; tq8(A, o); for (int u = 0; u < w; u++) { int i = n.pos[q0 + u] >> depth; if (b.missing >> i & 1) memcpy(&b.message[0][64 * i], o + u, 64), b.missing ^= 1ULL << i; if (memcmp(o + u, &b.message[0][64 * i], 64)) bad |= 1; }
    }
    State st = {}; for (int i = 0; i < rounds; i++) { absorb(st, message[i].shape, b.message[i].data(), in ? in + message[i].call : 0); if (memcmp(st.lane, n.digest[i], DIGEST)) bad |= 2; }
    fixed_weights(n);
    static thread_local KV x[64], v[LANES]; static thread_local K X1[320], X2[640], X4[448], A[PARTS][64];
    x_basis(n.xi1, K1, 5, x); from_kv(x, 320, X1); x_basis(n.xi2, K1, 10, x); from_kv(x, 640, X2); powers(n.xi4, K1, 7, x); from_kv(x, 448, X4); point_sums(n, A);
    x_basis(n.theta, K1, 28, x);
    const K *m3 = (const K*)b.message[2].data(), *m4 = (const K*)b.message[3].data(), *m5 = (const K*)b.message[4].data(), *jp = (const K*)b.message[5].data();
    K y = dot(n.port, &b.message[0][64 * subroots], 4), right = K0;
    for (int c = 0; c < f; c++) { const K *p1 = m3 + at_p1(c), *pp = p1 + 316, *p2 = m4 + n2 * c, *J = m5 + at_j(c);
      K om[PARTS]; evaluation([&](int i, int p) { return dot(pp + 64 * p, A[i], 64); }, om);
      if (!eq(dot(p1, sum1.data(), 316), y) || memcmp(om, n.slot[c].omega, sizeof om)) bad |= 4;
      K at = dot(p1, X1, 316); for (int p = 0; p < PARTS; p++) at ^= mul(n.xi3[p], dot(pp + 64 * p, X1, 64));
      if (!eq(dot(p2, sum2.data(), n2), at)) bad |= 8;
      K lin = K0, s;
      if (c < vecs) { to_kv((const K*)b.message[v_message()].data() + at_v(c), ROW, v); s = gate_sum(n, v, X4); right ^= mul(eight() ? K1 : n.mix[c], kdot(v, x, LANES)); }
      if (eight()) { K e[64]; KV u; if (!c) { x_basis(n.xi5, K1, 1, &u); kv2aos(&u, e); if (!eq(s, dot(jp, e, 13))) bad |= 32; } x_basis(kfromb(WB[c]), K1, 1, &u); kv2aos(&u, e); s = dot(jp, e, 13); }
      else lin = kdot(v, n.fixed[KIND[n.slot[c].type]->family], LANES);
      if (!eq(kload(J + m - 1) ^ lin, dot(p2, X2, n2))) bad |= 16;
      if (!eq(dot(J, X4, 2 * m - 1), mul(n.slot[c].value, s))) bad |= 32;
    }
    const u16* z = (const u16*)b.message[rounds - 1].data();
    { K X[64 * 28]; from_kv(x, 64 * 28, X); K s = K0; for (int i = mu - 1; i < nz; i += mu) if (TRACE[z[i]]) s ^= X[i / mu]; if (!eq(s, right)) bad |= 64; }
    open_multipliers(n);
    int ne = (std::max(ng, nz) + 63) / 64; for (int e = 0; e < ne; e++) { K a[64]; for (int i = 0; i < 64; i++) { int k = 64 * e + i; u64 g = 0; if (k < ng) memcpy(&g, &b.message[1][2 * seed * k], 2 * seed); a[i] = _mm_set_epi64x(k < nz ? z[k] : 0, g); } aos2kv(a, x + e); }
    for (int q = 0; q < t; q++) { alignas(64) u16 xl[64], xh[64]; x_basis_b(n.pos[q], 64, xl); x_basis_b(n.pos[q] >> 6, 64, xh);
      V a[10] = {}, col[16][2]; for (int e = 0; e < ne; e++) { BM mm = bm(xh[e]); UN for (int i = 0; i < 10; i += 2) bma(x[e].p[i], x[e].p[i + 1], mm, a[i], a[i + 1]); }
      KV s; k0(&s); column_planes(&b.columns[q * column.bytes], col);
      auto times = [&](const V* y, V e, V o) { V w = vx(e, gm(o, VB0)); UN for (int i = 0; i < 10; i += 2) s.p[i] = vx3(s.p[i], gm(y[i], e), gm(y[i + 1], o)), s.p[i + 1] = vx3(s.p[i + 1], gm(y[i], o), gm(y[i + 1], w)); };
      times(a, permb2(VL(xl), EVEN, VL(xl + 32)), permb2(VL(xl), ODD, VL(xl + 32)));
      for (int k = 0; k < vectors; k++) times(n.opened[q][k].p, col[k][0], col[k][1]);
      if (!is0(hs(&s))) bad |= 128; }
    return bad;
  }
  // A[i] = sum over the points x of Pi_1 of a_x X_i(x): the transpose of the transform
  static void point_sums(const NodeRecord& n, K (*all)[64]) {
    memcpy(all, n.point, sizeof n.point);
    for (K* A = all[0]; A < all[0] + 64 * PARTS; A += 64) for (int k = 0; k < 6; k++) for (int s = 0; s < 64; s += 2 << k) { u16 w = WB[s >> k]; for (int i = s; i < s + (1 << k); i++) { K x = A[i] ^ A[i + (1 << k)]; A[i + (1 << k)] ^= kb16(x, w); A[i] = x; } }
  }

  // ------------------------------------------------------------ the node in a slot (Part 2)
  enum { O_COLUMN = 0 /* E6, 32 */, O_SLOT = 32 /* E7 and E9, 6 a slot */, O_TRACE = 56 /* E10 */, O_CARRY = 57 };
  void links(const Record& r_, std::vector<Link>& l) const override { auto& n = (const NodeRecord&)r_;
    for (int q = 0; q < t; q++) for (int d = 0; d <= depth; d++) { int x = n.pos[q] >> d;
      l.push_back({short(d ? path_call(q, d - 1) : column_call(q, nb - 1)), short(d < depth ? path_call(q, d) : message[0].call + x / 2), u8(x & 1)}); } }
  void fixed(const Variables& v, FixedWeights& w) const override {
    KV p; w.tied = vecs;
    kb(v.other[O_TRACE], &p); kmask(&p, 0xffff0, &w.on_bits(0, 25)->coef);
  }
  static int spare(int j) { return 1604 + ((j + 12) & 15); }      // the entry of Y_j is j modulo 16
  static void roots(K theta, K* o) { K y = frob(theta, 113); for (int j = 15; j > 0; j--) o[j] = y, y = sq(y); o[0] = theta; }      // theta^(1 / 2^j)
  void wide(const Record& r_, const Body& b_, KV (*rows)[LANES]) const override { auto& n = (const NodeRecord&)r_; auto& b = (const NodeBody&)b_;
    for (int c = 0; c < vecs; c++) { to_kv((const K*)b.message[v_message()].data() + at_v(c), ROW, rows[c]); kmask(rows[c] + 25, 0x10000f, rows[c] + 25); }
    static thread_local KV z[28], x[28]; K g[64 * 28] = {}, th[16]; const u16* s = (const u16*)b.message[rounds - 1].data(); for (int i = mu - 1; i < nz; i += mu) g[i / mu] = kfromb(s[i]);
    to_kv(g, 64 * 28, z); roots(n.theta, th); for (int j = 0; j < 16; j++) { x_basis(th[j], K1, 28, x); kset(rows[0] + 25, spare(j) - 1600, kdot(x, z, 28)); }
  }
  // X_i(z_q) for i < 256 as four pairs of planes, and the further factors X_(256 j)(z_q), which lie in GF(256)
  struct Points { V low[32][4][2]; u64 high[32][16]; Head of;
    void set(const NodeRecord& n) { if (of == n.link) return; of = n.link; V s[16][2], x[128], y[128], h[16];
      for (int i = 0; i < 12; i++) { alignas(64) u16 w[64] = {}; for (int q = 0; q < n.T->t; q++) w[q] = WB[n.pos[q] >> i]; s[i][0] = permb2(VL(w), EVEN, VL(w + 32)); s[i][1] = permb2(VL(w), ODD, VL(w + 32)); }
      x[0] = h[0] = _mm512_set1_epi8(1); x[1] = ZV; for (int i = 0; i < 6; i++) for (int j = 0; j < 1 << i; j++) mul<2>(x + 2 * j, s[i], x + 2 * (j + (1 << i)));
      for (int i = 0; i < 4; i++) for (int j = 0; j < 1 << i; j++) h[j + (1 << i)] = gm(h[j], s[8 + i][0]);
      t64(x, 2, y, 2); t64(x + 1, 2, y + 1, 2);
      for (int q = 0; q < n.T->t; q++) { V (*o)[2] = low[q]; o[0][0] = y[2 * q]; o[0][1] = y[2 * q + 1]; BM a = bm(WB[n.pos[q] >> 6]), b = bm(WB[n.pos[q] >> 7]);
        for (int i = 1; i < 4; i++) { o[i][0] = o[i][1] = ZV; bma(o[i == 3][0], o[i == 3][1], i == 1 ? a : b, o[i][0], o[i][1]); }
        for (int j = 0; j < 16; j++) high[q][j] = MM[((const u8*)(h + j))[q]]; } } };
  // om[i] = sum over the positions of w[q] X_i(z_q), i < 64 count
  void point_weights(const NodeRecord& n, const K* w, int count, KV* om) const {
    static thread_local Points P; static thread_local KQ y[32][4]; P.set(n); int first = std::min(count, 4);
    for (int q = 0; q < t; q++) for (int p = 0; p < 8; p++) { BM m = bm(((const u16*)(w + q))[p]); for (int i = 0; i < first; i++) { V l = ZV, h = ZV; bma(P.low[q][i][0], P.low[q][i][1], m, l, h); y[q][i].p[2 * p] = l; y[q][i].p[2 * p + 1] = h; } }
    for (int i = 0; i < first; i++) for (int j0 = 0; 4 * j0 + i < count; j0 += 8) for (int p = 0; p < 16; p += 2) { V a[16] = {};
      if (count <= 4) for (int q = 0; q < t; q++) a[0] ^= y[q][i].p[p], a[1] ^= y[q][i].p[p + 1];
      else for (int q = 0; q < t; q++) { V u = y[q][i].p[p], v = y[q][i].p[p + 1]; UN for (int j = 0; j < 8; j++) { V m = _mm512_set1_epi64(P.high[q][j0 + j]); a[2 * j] ^= GA(u, m); a[2 * j + 1] ^= GA(v, m); } }
      UN for (int j = 0; j < 8; j++) if (4 * (j0 + j) + i < count) om[4 * (j0 + j) + i].p[p] = a[2 * j], om[4 * (j0 + j) + i].p[p + 1] = a[2 * j + 1]; }
  }
  void fold_columns(const NodeRecord& n, Fold& F, const K* lq) const;
  void weigh(const Record& r, Sink& S) const override { weigh(r, S, true, 0, 0); }
  // slot = true: the equations E3, E5 to E10 of a slot. Otherwise, for the final proof: E8 and E10 are left out, carried[c] gets the GATES weights on vector c,
  // and check (5) is left to the caller, with the weight *trace: trace (Tr(g')(theta) + right side); the right side is weighed here
  void weigh(const Record& r_, Sink& S, bool slot, K (*carried)[256], K* trace) const {
    auto& n = (const NodeRecord&)r_; const K* o = S.var->other; static thread_local K W[8192 + 64]; static thread_local KV X[64], om[64]; KV u, y;
    fixed_weights(n);
    for (int i = 0; i < rounds; i++) { S.fix(message[i].call + message[i].shape.calls() - 1, true, 0, DIGEST / 2, n.digest[i]); S.tail(message[i]); }
    for (int q = 0, used = 4 * (main_lanes - 16 * (nb - 1)); q < t && used < 64; q++) S.fix(column_call(q, nb - 1), false, used, 64, 0);
    // E6
    if (auto* F = dynamic_cast<Fold*>(&S)) fold_columns(n, *F, o + O_COLUMN);
    else { open_multipliers(n); for (int q = 0; q < t; q++) { SE e; sex(o[O_COLUMN + q], &e); kse(n.opened[q] + nb, &e, &u); kv2aos(&u, W);
        for (int k = 0; k < nb; k++) { kse(n.opened[q] + k, &e, &u); if (k == nb - 1) kmask(&u, ~0ULL >> (64 - 4 * (main_lanes - 16 * k)), &u); S.block(column_call(q, k), &u, k < nb - 1 ? W + 4 * k : 0); } } }
    int ne = (std::max(ng, nz) + 63) / 64; point_weights(n, o + O_COLUMN, ne, om); from_kv(om, ng, W); S.elements(message[1], 0, seed, ng, W);
    for (int e = 0; e < ne; e++) { muly<16>(om + e, &u); om[e] = u; }
    if (slot) { static thread_local KV sum[28];           // the ties on the Y_j: a -> the sum of tie_j a^(1 / 2^j) is one linear map, applied to the X_I(theta)
      static const KV* images = [] { KV* r = alloc<KV>(32); for (int b = 0; b < 128; b++) { K th[16]; roots(beta(b), th); for (int j = 0; j < 16; j++) kset(r + 16 * (b >> 6) + j, b & 63, th[j]); } return r; }();
      SE e[16]; for (int j = 0; j < 16; j++) sex(S.var->tie(0, spare(j)), e + j);
      for (int h = 0; h < 2; h++) dots(images[16 * h].p, 16, e, 1, 16, X[h].p);
      LinearMap M; M.set(X); x_basis(n.theta, K1, 28, X); for (int i = 0; i < 28; i++) M.apply(X + i, sum + i);
      if (mu == 1) for (int e = 0; e < 28; e++) ka(om + e, sum + e);
      from_kv(om, nz, W); if (mu == 2) { static thread_local K t[64 * 28]; from_kv(sum, 64 * 28, t); for (int i = 1; i < nz; i += 2) W[i] ^= t[i / 2]; }
    } else from_kv(om, nz, W);
    S.elements(message[rounds - 1], 0, 1, nz, W);
    // E7: a slot's variables weigh (1), (1) for omega, (2), (3), (4), and the second part of omega
    auto var = [&](int c, int k) { return o[O_SLOT + 6 * c + k]; };
    auto put = [&](const KV* x, K s, int count, K* dst) { SE e; sex(s, &e); for (int i = 0; i < count; i += 64) { kse(x + i / 64, &e, &u); kv2aos(&u, dst + i); } };
    K A[PARTS][64], py = K0; KV a[PARTS]; point_sums(n, A); to_kv(A, 64 * PARTS, a); x_basis(n.xi1, K1, 5, X);
    for (int c = 0; c < f; c++) { K* w = W + at_p1(c); put(X, var(c, 2), 316, w); w[63] ^= var(c, 0); for (int i = 64; i < 316; i++) if (!is0(sum1[i])) w[i] ^= mul(var(c, 0), sum1[i]);
      for (int p = 0; p < PARTS; p++) { KV b; kms(X, mul(var(c, 2), n.xi3[p]), &b);
        for (int i = 0; i < PARTS; i++) { K e[PARTS]; evaluation([&](int i_, int p_) { return i_ == i && p_ == p ? K1 : K0; }, e); kms(a + i, mul(e[0], var(c, 1)) ^ (PARTS == 2 ? mul(e[PARTS - 1], var(c, 5)) : K0), &y); ka(&b, &y); }
        kv2aos(&b, w + 316 + 64 * p); S.constant(mul(var(c, p ? 5 : 1), n.slot[c].omega[p])); }
      py ^= var(c, 0); }
    S.elements(message[2], 0, 8, ROUND3 * f, W);
    for (int k = 0; k < 4; k++) W[k] = mul(py, n.port[k]); S.elements(message[0], port_symbol, 8, 4, W);
    x_basis(n.xi2, K1, (n2 + 63) / 64, X); to_kv(sum2.data(), n2, X + 16);
    for (int c = 0; c < f; c++) { SE e[2]; sex(var(c, 3), e); sex(var(c, 2), e + 1); for (int i = 0; i < n2; i += 64) { dots(X[i / 64].p, 16 * 16, e, 1, 2, u.p); kv2aos(&u, W + n2 * c + i); } }
    S.elements(message[3], 0, 8, n2 * f, W);
    // J, the gates on the vectors, the vectors
    powers(n.xi4, K1, 7, X); K pw[256]; from_kv(X, 256, pw); KV* XT = X + 8; x_basis(n.theta, K1, LANES, XT); KV place; to_kv(S.var->place, 64, &place);
    auto vector_weights = [&](int c, K on_gates, K* w) {
      K g[256]; put(X, on_gates, GATES, g); g[G_ZERO] = K0; if (slot) S.wide_gates(c, g); else memcpy(carried[c], g, 16 * GATES);
      SE e[7]; const KV* src[7]; int k = 0;
      sex(mul(o[O_TRACE], eight() ? K1 : n.mix[c]), e + k); src[k++] = XT;
      if (eight()) for (int i = 0; i < FAMILIES; i++) sex(mul(on_gates, pw[GATES + i]), e + k), src[k++] = n.fixed[i]; else sex(var(c, 3), e + k), src[k++] = n.fixed[KIND[n.slot[c].type]->family];
      for (int l = 0; l < LANES; l++) { KV a[7]; for (int i = 0; i < k; i++) a[i] = src[i][l]; int kk = k;
        if (slot) { a[kk] = place; if (l == 25) kmask(&place, 0x10000f, a + kk); sex(mul(S.var->row[c], S.var->lane[l]), e + kk); kk++; }
        dots(a->p, 16, e, 1, kk, u.p); kv2aos(&u, w + 64 * l); } };
    for (int c = 0; c < f; c++) { K* w = W + at_j(c); put(X, var(c, 4), 2 * m - 1, w); w[m - 1] ^= var(c, 3); if (!eight()) vector_weights(c, mul(var(c, 4), n.slot[c].value), W + at_v(c)); }
    S.elements(message[4], 0, 8, message[4].shape.bytes / 16, W);
    if (eight()) { KV a; x_basis(n.xi5, o[O_CARRY], 1, &a); for (int c = 0; c < f; c++) { x_basis(kfromb(WB[c]), mul(var(c, 4), n.slot[c].value), 1, &y); ka(&a, &y); }
      kv2aos(&a, W); S.elements(message[5], 0, 8, 13, W); vector_weights(0, o[O_CARRY], W); S.elements(message[6], 0, 8, ROW, W); }
    if (trace) *trace = o[O_TRACE];
  }
};

// The columns' share of a native value, without the table of multipliers
inline void NodeType::fold_columns(const NodeRecord& n, Fold& F, const K* lq) const {
  // Block b of column q counts the sum over k < per of LA[t k + q] coef[k][b]
  int len = std::max(chunks, 2 * mu), N = 2 * seed, used = 4 * (main_lanes - 16 * (nb - 1)); auto dots_seed = seed == 4 ? dots8 : dots4;
  static thread_local KV C[3][12], vm[12], vl[12]; K coef[3][16] = {}, w[64]; KV t_, u, acc; k0(&acc);
  for (int b = 0; b < nb; b++) { coef[b % per][b] ^= mul(F.t72, F.LB[4 * (b / per)]); if (b) coef[(b - 1) % per][b] ^= F.LB[4 * ((b - 1) / per) + 3]; }
  for (int k = 0; k < per; k++) { for (int q = 0; q < t; q++) w[q] = mul(lq[q], F.LA[t * k + q]); point_weights(n, w, len, C[k]); }
  // psi: coefficient j is psi'[b][j] psi''[s][j]
  const V* s = seeds(n); const V* second = s + nb * chunks * N; const SE* pw = F.pw_matrices();
  for (int e = 0; e < chunks; e++) { dots_seed(second + e * N, N * chunks, pw, used, vl[e].p); vm[e] = vl[e];
    if (used < 64) dots_seed(second + (used * chunks + e) * N, N * chunks, pw + used, 64 - used, t_.p), ka(vm + e, &t_);
    dots_seed(second + (64 * chunks + e) * N, N * chunks, pw + 64, 4, t_.p); ka(vm + e, &t_); }
  for (int k = 0; k < per; k++) { SE c[16]; for (int b = 0; b < nb; b++) sex(coef[k][b], c + b);
    for (int e = 0; e < chunks; e++) { KV a, b; dots_seed(s + e * N, N * chunks, c, nb - 1, t_.p); km(&t_, vm + e, &a); dots_seed(s + ((nb - 1) * chunks + e) * N, 0, c + nb - 1, 1, t_.p); kma(&t_, vl + e, &a);
      kmask(C[k] + e, r + 1 >= 64 * e + 64 ? ~0ULL : (1ULL << ((r + 1) & 63)) - 1, &b); kma(&a, &b, &acc); } }
  K sum = hs(&acc);
  // psi-hat. A row's gamma is a product, alpha_i s_g, and bin(alpha s) = bin(alpha) bin(s) modulo the minimal polynomial of theta. So the sums over i and over g are
  // taken apart, as polynomials over K, and multiplied. The alpha are the weights LA, or beta_0.. and beta_64.. for the bit rows of wide rows
  KV x[4], high[2], om, A[3][4]; K a[256], iv[128]; LinearMap M; x_basis(n.theta, K1, 4, x); from_kv(x, 128, a); invert_map(a, iv); M.set(iv); M.apply(x + 2, high); M.apply(x + 3, high + 1);
  for (int i = 0; i < 64; i++) w[i] = kb16(F.tp[F.m - 4 + (i >> 4)], DUAL[i & 15]);
  aos2kv(w, &u); muly<16>(&u, &om); aos2kv(n.LA, &u); M.apply(&u, &t_);
  for (int h = 0; h < 3; h++) { k0(x); k0(x + 1); if (h) aos2kv(iv + 64 * (h - 1), &t_); bit_sums(&t_, &om, x); values256(x, A[h]); }
  static thread_local K sc[320], wt[320]; KV bins[5], wide_bin; int rows = grid.bit_groups(), nv = (lanes + 63) / 64;
  for (int c = 0; c < 64; c++) w[c] = c < f * grid.W ? mul(n.mix[c / grid.W], n.LB[grid.wide_cell(c % grid.W)]) : K0;
  aos2kv(w, &u); M.apply(&u, &wide_bin);
  for (int p = 0; p < mu; p++) {
    memset(sc, 0, sizeof sc); for (int l = 0; l < lanes; l++) sc[l] = n.LB[(l * mu + p) % rows], wt[l] = n.mix[(l * mu + p) / rows];
    for (int i = 0; i < nv; i++) { KV y; aos2kv(sc + 64 * i, &u); aos2kv(wt + 64 * i, &y); km(&u, &y, &t_); M.apply(&t_, bins + i); }
    for (int k = 0; k < per; k++) { KV sums[3][2], prod[4];
      for (int l = 0; l < lanes; l++) sc[l] = coef[k][l < main_lanes ? l / 16 : l - main_lanes], wt[l] = F.pw[l < main_lanes ? 4 * (l % 16) + 3 : 67];
      memset((void*)sums, 0, sizeof sums); for (int i = 0; i < nv; i++) { KV y; aos2kv(sc + 64 * i, &u); aos2kv(wt + 64 * i, &y); km(&u, &y, &t_); bit_sums(bins + i, &t_, sums[0]); kv2aos(&t_, wt + 64 * i); }
      values256(sums[0], x); for (int e = 0; e < 4; e++) km(x + e, A[0] + e, prod + e);
      for (int h = 0; h < 2; h++) if (mu == 1 || h == p) { for (int c = 0; c < 64; c++) w[c] = c < f * grid.W ? wt[(c / grid.W * rows + 4 * grid.G + 2 * (c % grid.W) + h) / mu] : K0;
        aos2kv(w, &u); bit_sums(&wide_bin, &u, sums[1 + h]); values256(sums[1 + h], x); for (int e = 0; e < 4; e++) kma(x + e, A[1 + h] + e, prod + e); }
      from_kv(prod, 256, a); transform4(a, 8, 0, true); to_kv(a, 256, prod);
      // the points' weights on X_0 .. X_127, with the dual of X^p, and on X_128 .. X_255 through their remainders
      if (mu == 1) x[0] = C[k][0], x[1] = C[k][1];
      else for (int h = 0; h < 2; h++) for (int e = 0; e < 16; e++) { V l = C[k][2 * h].p[e], g = C[k][2 * h + 1].p[e]; x[h].p[e] = permb2(l, EVEN, g); if (!p) x[h].p[e] ^= permb2(l, ODD, g); }
      LinearMap W; W.set(x); W.apply(high, x + 2); W.apply(high + 1, x + 3); sum ^= kdot(prod, x, 4); } }
  F.sum ^= sum;
}

// The types of Appendix A and Part 5. The type bytes are 0 void, 1 payment, then these
enum { TWO_PAYMENTS = 2, TWO_NODES, ANY_TWO, ANY_ONE, FOUR };
static NodeType* NODE[16]; static Void* VOID_SLOT;
// leaves: the ids of the leaf types
inline void types_init(const Content* payment, const std::vector<Head>& leaves = {}) {
  gates_init(); KIND[0] = FAMILY[0] = VOID_SLOT = new Void; KIND[1] = FAMILY[1] = payment;
  NODE[TWO_PAYMENTS] = new NodeType(TWO_PAYMENTS, "two payments", 2, 23, 1, 20480, 32, 135, 40, {10, GRIND2, 10, 10, 10, 15});
  NODE[TWO_NODES] = new NodeType(TWO_NODES, "two nodes", 2, 24, 2, 20480, 32, 135, 40, {10, GRIND2, 10, 10, 10, 15});
  NODE[ANY_TWO] = new NodeType(ANY_TWO, "any two", 2, 28, 2, 20480, 32, 135, 40, {10, GRIND2, 10, 10, 10, 15});
  NODE[ANY_ONE] = new NodeType(ANY_ONE, "any one", 1, 28, 2, 65536, 21, 192, 32, {10, GRIND2, 10, 10, 10, 18});
  NODE[FOUR] = new NodeType(FOUR, "four slots", 4, 28, 2, 65536, 29, 690, 64, {10, GRIND2, 10, 10, 10, 10, 10, 17});
  FAMILY[2] = NODE[ANY_ONE]; FAMILY[3] = NODE[TWO_NODES];
  Head chain = Query().head(Head{}).num(L_CHAIN, 1).num(SIZED ? SIZE_CAP : SHOWN_CAP, 2).num(SIZED ? HEIGHT_CAP : 0, 1).num(DIGEST, 1).num(payment ? payment->layout.calls : 0, 2).ask();
  for (auto& l : leaves) chain = Query().head(chain).num(L_CHAIN, 1).head(l).ask();
  auto parameters = [](Query& w, NodeType* T) { for (int x : {T->type, T->f, T->grid.G, T->grid.W, T->ell, T->t, T->r, T->subroots, T->m, (int)T->admits}) w.num(x, 4); w.put(T->grind, sizeof T->grind); };
  for (int i = TWO_PAYMENTS; i <= FOUR; i++) { NodeType* T = NODE[i]; KIND[i] = T; }
  for (int i = TWO_PAYMENTS; i <= FOUR; i++) { NodeType* T = NODE[i];
    for (int j = 0; j <= FOUR; j++) if (KIND[j] && KIND[j]->layout.calls <= T->grid.calls() - PHI_CALLS && KIND[j]->wide_rows <= T->grid.W && (i != TWO_PAYMENTS || j < 2) && (i != TWO_NODES || j != 1)) T->admits |= 1 << j;
    Query w; w.head(chain).num(L_CHAIN, 1); parameters(w, T); chain = w.ask(); }
  for (int i = TWO_PAYMENTS; i <= FOUR; i++) { Query w; w.head(chain).num(L_ID, 1); parameters(w, NODE[i]); NODE[i]->id = w.ask(); }
}
