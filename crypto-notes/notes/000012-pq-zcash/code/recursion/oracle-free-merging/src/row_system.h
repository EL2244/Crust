// row_system.h: the row proof (Section D of cross-prover-batching) in the formats of Parts 6 and 8: shapes, challenges and the weights of the last round.
#pragma once
#include "leaf_kernels.h"
#include "slot.h"

constexpr int SALT_SYMBOLS = 16, MASKS = 6, LEAF_ROUNDS = 4, MAX_ROWS = 2048;
enum { N1, N2, M1, M2, M3, M_READ };            // the last six rows

struct RowShape {
  int step, m, r, t, columns, rows, lanes, slots, packs, ports, gates; int grind[LEAF_ROUNDS];
  int digest[LEAF_ROUNDS] = {DIGEST, DIGEST, DIGEST, DIGEST};      // bytes of each digest; the rest of its DIGEST bytes are zero
  int heap = 0;                                                    // the strata are the nodes t .. 2t - 1 of a tree on 2^16 columns
  int k() const { return step * m; }
  int words() const { return (m + 63) / 64; }                 // of a component
  int g_len() const { return k() + r; }
  int z_len() const { return k() + 128 * step; }
  int p_len() const { return 2 * m - 1; }
  int depth(int q = 0) const { return heap ? __builtin_clz(t + q) - 16 : __builtin_ctz(columns / (2 * t)); }
  int first(int q) const { return heap ? ((t + q) << (depth(q) + 1)) - columns : columns / t * q; }
  int steps(int q) const { int n = 0; for (int i = 0; i < q; i++) n += depth(i); return n; }      // of the paths before q
  int subroot(int q, int position) const { return ports + 2 * q + (position >> depth(q) & 1); }
  int symbols() const { return SALT_SYMBOLS + rows + 4 + 1; }       // salt, rows, the mask U_0, the position
  int mask(int i) const { return rows - MASKS + i; }
  StringShape column() const { return {2 * symbols(), T_LEAF_COLUMN}; }
  StringShape top() const { return {64 * (ports + 2 * t), T_LEAF_TOP, true}; }
  StringShape message(int i) const { return {i == 0 ? 8 * g_len() : i == 1 ? 16 * p_len() : 6 * z_len(), T_LEAF_MESSAGE + i}; }
  int calls() const { return t * column().calls() + steps(t) + top().calls() + message(0).calls() + message(1).calls() + message(2).calls() + LEAF_ROUNDS; }
};
// Component u + 16 p of a row is bit u (on the leaf's basis of B) of its coefficients of X^(step j + p)
struct Gate { int a, b, pack, place; };          // A and B are single components; the gate weighs kappa^(pack + 1) beta_place

// The bits of all rows
struct Rows {
  int per, words; std::vector<u64> w;
  explicit Rows(const RowShape& s) : per(16 * s.step), words(s.words()), w((size_t)s.rows * per * words) {}
  u64* at(int row, int c) { return &w[((size_t)row * per + c) * words]; }
  const u64* at(int row, int c) const { return &w[((size_t)row * per + c) * words]; }
};

// The weights Omega(xi) of the third combination, in parts. General: value[n i + v] weighs component comp[i] of the rows in lanes 64 v .. of the part; vectors
// whose bit in live[i] is clear are zero. Product: component comp[i] of row first + j weighs scale[j] factor[i], and value[2 i ..] holds factor[i] beta_0 .. beta_127.
// other: the scale of the same components and factors in the phase before. The lanes from "count" on stand for the rows from first2 on.
// A product part may also have terms in which component c has the factor f beta_u. They need only the images of f beta_0 .. f beta_127, since
// beta_(16A + a) beta_u is a sum of beta_(16A + b): mix[phase][b] holds, in lane a, the sum of the dual basis elements of the terms in which b occurs.
struct Mixed { V mix[2][16][2]; bool phase0 = false;
  void add(int c, u16 dual, int u) { phase0 |= c < 16; for (int a = 0; a < 64; a++) { u16 y = b16(1 << (a & 15), 1 << u); for (int b = 0; b < 16; b++) if (y >> b & 1) ((u8*)mix[c / 16][b])[a] ^= dual, ((u8*)mix[c / 16][b])[64 + a] ^= dual >> 8; } } };
struct WeightPart { int first, count; bool product; std::vector<int> comp; const KV *value, *scale, *other = 0; const u32* live = 0; int first2 = 0, count2 = 0;
  std::vector<std::pair<const Mixed*, const KV*>> mixed; };      // the images are those of f = 1 if null
struct Weights {
  std::vector<WeightPart> parts;
  K pub;                                          // without the ports
  struct PortRun { int port, from, n; K c, v; };  // bit from + i of the port weighs c v^i, or, if v is 0, c beta_i
  std::vector<PortRun> ports;
  KV* store = 0; int used = 0, room = 0;
  KV* take(int n) { if (!store) store = alloc<KV>(room); assert(used + n <= room); used += n; return store + used - n; }
  ~Weights() { free(store); }
};

struct RowSystem;
struct LeafCoins {                               // statement, stub and challenges
  const RowSystem* sys; Bytes x; u8 d[LEAF_ROUNDS][DIGEST]; Head link[LEAF_ROUNDS];
  alignas(64) u64 y[128], alpha[128]; K zeta, tau, kappa, gamma, v[5], xi, theta[2]; int pos[32];
};
struct LeafRecord : LeafCoins {                  // and what follows from the second and third challenges
  KV lagrange[16], bin[2][2]; K vanish, top[2], kappa_g[32], gamma_c[32];      // L_l(zeta); [beta_i] at theta_a; Z(zeta); theta_a^128
  Weights weights;
};

struct RowSystem {
  RowShape s; Head id; std::vector<Gate> gates; std::vector<int> read;      // read: the components that some A reads, in the order of gamma's powers
  u16 basis[16], dual[16]; BM dual_maps[16]; bool plain_basis;
  KV lane_points[16] = {}, lane_scale[16] = {};   // eta_l and 1 / Z'(eta_l), zero past the last lane
  virtual ~RowSystem() {}
  virtual int point(int position) const = 0;      // the number of the point in WB
  virtual bool valid_points(const int* pos) const { return true; }
  virtual bool may_open(const int* pos) const { return true; }      // the prover's own test
  virtual void weigh(LeafRecord&) const = 0;      // fills weights
  virtual std::pair<int, int> quotient_place(int pack, int slot, int bit) const = 0;
  virtual std::pair<int, int> pad_place(int pad, int a) const = 0;      // a < pad_count
  virtual int pad_count() const = 0;
  virtual bool tail(int c) const = 0;
  // For the prover: C_g on lane l, and the part of P that comes from the glue and the C_g
  virtual void gate_rest(const Rows&, int l, int g, u64* out) const = 0;
  struct Pair { KV u[4], v[4]; };                 // the term U(Y) V(1/Y)
  virtual void linear_part(const Rows&, const LeafRecord&, const KV (*own)[4], std::vector<Pair>& pairs, struct Correlation& loose) const = 0;

  void init(const char* name, const void* extra, size_t n) {
    u8 c[4][8]; for (int h = 0; h < 2; h++) for (int u = 0; u < 8; u++) c[h][u] = basis[8 * h + u], c[2 + h][u] = basis[8 * h + u] >> 8;
    for (int i = 0; i < 4; i++) from_m[i] = mcols(c[i]);
    for (int x = 1; x < 65536; x++) { int k = 0; for (int u = 0; u < 16; u++) k |= TRACE[b16(x, basis[u])] << u; if (!(k & (k - 1))) dual[__builtin_ctz(k)] = x; }
    for (int u = 0; u < 16; u++) dual_maps[u] = bm(dual[u]);
    for (int b = 0; b < 16; b++) { int k = 0; for (int u = 0; u < 16; u++) k |= TRACE[b16(1 << b, dual[u])] << u; c[b >> 3][b & 7] = k; c[2 + (b >> 3)][b & 7] = k >> 8; }
    for (int i = 0; i < 4; i++) to_m[i] = mcols(c[i]);
    for (int l = 0; l < s.lanes; l++) { u16 d = 1; for (int j = 0; j < s.lanes; j++) if (j != l) d = b16(d, WB[l ^ j]); kset(lane_points + l / 64, l & 63, kfromb(WB[l])); kset(lane_scale + l / 64, l & 63, kfromb(binv(d))); }
    Sha256 h; h.fill(name, strlen(name)); h.fill(&s, sizeof s); h.fill(extra, n); h.finish(id.b);
  }
  u64 from_m[4], to_m[4];
  INLINE static void map(const u64* m, V& lo, V& hi) { V a = vx(af(lo, m[0]), af(hi, m[1])); hi = vx(af(lo, m[2]), af(hi, m[3])); lo = a; }

  // ---- the queries: SHA-256 of id, the length of x, x, the earlier digests and links (each filled to a block), and a last block d_i, i, counter
  Sha256 prefix(const LeafCoins& r, int i) const {
    Sha256 h; u8 b[64] = {}; memcpy(b, id.b, 32); u32 n = r.x.size(); memcpy(b + 32, &n, 4); h.block(b); h.fill(r.x.data(), n);
    for (int j = 0; j < i; j++) h.fill(r.d[j], DIGEST), h.fill(r.link[j].b, 32);
    return h;
  }
  static void answer(Sha256 h, const u8* d, int i, int counter, void* out32) { u8 b[64]; memcpy(b, d, DIGEST); b[62] = i + 1; b[63] = counter; h.block(b); h.finish(out32); }
  // The answers for the counters 1 .. count, sixteen at a time
  static void answers(const Sha256& h, const u8* d, int i, int count, u8* out) { u32 b[16]; memcpy(b, d, DIGEST); ((u8*)b)[62] = i + 1; ((u8*)b)[63] = 0;
    for (int c = 0; c < count; c += 16) { V s[16] = {}, w[16], t[16]; for (int k = 0; k < 8; k++) s[k] = _mm512_set1_epi32(h.h[k]);
      for (int k = 0; k < 16; k++) w[k] = _mm512_set1_epi32(__builtin_bswap32(b[k])); w[15] |= _mm512_add_epi32(IOTA16, _mm512_set1_epi32(c + 1)); sha_block16<false>(s, w);
      for (int k = 0; k < 16; k++) w[k] = _mm512_set1_epi32(k == 0 ? 0x80000000 : k == 15 ? 512 * (h.blocks + 1) : 0); sha_block16<false>(s, w);
      for (int k = 0; k < 8; k++) s[k] = _mm512_shuffle_epi8(s[k], _mm512_set4_epi32(0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203));
      b3t16((u8*)s, 64, t); for (int k = 0; k < 16 && c + k < count; k++) memcpy(out + 32 * (c + k), t + k, 32); } }
  // Asks round i (from 0). False if the grinding bits do not vanish or the challenge is not valid
  bool ask(LeafCoins& r, int i, const Sha256& h) const {
    answer(h, r.d[i], i, 0, r.link[i].b); u32 g; memcpy(&g, r.link[i].b, 4); if (g & ((1u << s.grind[i]) - 1)) return false;
    alignas(16) u8 a[64 * 32]; int n = i == 0 ? 16 * (s.r + 1) : i == 1 ? 144 : i == 2 ? 16 : 2 * s.t;
    if (n > 160) answers(h, r.d[i], i, (n + 31) / 32, a); else for (int c = 0; 32 * c < n; c++) answer(h, r.d[i], i, c + 1, a + 32 * c);
    return take(r, i, a);
  }
  // The challenge of round i from the bytes of its answer; false if it is not valid. An element has degree 128 unless it lies in K'
  bool take(LeafCoins& r, int i, const u8* a) const {
    if (i == 0) { memset(r.y, 0, sizeof r.y); memset(r.alpha, 0, sizeof r.alpha); for (int j = 0; j <= s.r; j++) memcpy(r.y + j, a + 16 * j, 8), memcpy(r.alpha + j, a + 16 * j + 8, 8); return true; }
    if (i == 1) { const K* k = (const K*)a; r.zeta = k[0]; r.tau = k[1]; r.kappa = k[2]; r.gamma = k[3]; memcpy(r.v, k + 4, 80); return !is0(r.tau) && (r.zeta[1] || (u64)r.zeta[0] >> 16); }
    if (i == 2) { r.xi = kload(a); r.theta[0] = mul(r.tau, r.xi); if (in_k64(r.xi) || in_k64(r.theta[0])) return false; r.theta[1] = fast_inv(r.xi); return true; }
    for (int q = 0; q < s.t; q++) r.pos[q] = s.first(q) + (((const u16*)a)[q] & ((2 << s.depth(q)) - 1));
    return valid_points(r.pos);
  }
  void after_second(LeafRecord& r) const {
    int n = (s.lanes + 63) / 64; KV z, t, u, all, inverse; kb(r.zeta, &z);
    for (int i = 0; i < n; i++) { t = lane_points[i]; ka(&t, &z); kinv(&t, &inverse); km(&inverse, lane_scale + i, r.lagrange + i);
      if (64 * i + 64 > s.lanes) { u64 m = (1ULL << (s.lanes & 63)) - 1; kmask(&t, m, &t); t.p[0] = vx(t.p[0], bits_to_bytes(~m)); }
      if (i) u = all, km(&u, &t, &all); else all = t; }
    for (int w = 32; w; w /= 2) { kperm(&all, ~0ULL, ROT[w], &t); u = all; km(&u, &t, &all); }
    r.vanish = kget(&all, 0); SE e; sex(r.vanish, &e); for (int i = 0; i < n; i++) t = r.lagrange[i], kse(&t, &e, r.lagrange + i);
    K kp[2] = {r.kappa, sq(r.kappa)}; for (size_t g = 0; g < gates.size(); g++) r.kappa_g[g] = mul(kp[gates[g].pack], beta(gates[g].place));
    K c = K1; for (int comp : read) r.gamma_c[comp] = c = mul(c, r.gamma);
  }
  void after_third(LeafRecord& r) const {
    for (int a = 0; a < 2; a++) { KV p[2]; powers(r.theta[a], K1, 2, p); invert_images(p, r.bin[a]); r.top[a] = mul(kget(p + 1, 63), r.theta[a]); }
    weigh(r);
  }
  // Derive: all challenges from the stub
  bool derive(LeafCoins& r) const {
    r.sys = this; Sha256 h = prefix(r, 0);
    for (int i = 0; i < LEAF_ROUNDS; i++) { if (!ask(r, i, h)) return false; h.fill(r.d[i], DIGEST); h.fill(r.link[i].b, 32); }
    return true;
  }
  void expand(LeafRecord& r) const { after_second(r); after_third(r); }

  // x^j for j < 64 n at up to 64 points given by their numbers, as planes
  struct Powers { u16 x[64]; V p[64][12][2];
    void set(const int* number, int count, int n) { alignas(64) u16 t[64] = {}; for (int q = 0; q < count; q++) t[q] = x[q] = WB[number[q]];
      V a[2], c[64][2]; split_symbols(t, a[0], a[1]); c[0][0] = _mm512_set1_epi8(1); c[0][1] = ZV; c[1][0] = a[0]; c[1][1] = a[1];
      for (int j = 2; j < 64; j++) mul<2>(c[j / 2], c[j - j / 2], c[j]);
      t64(c[0], 2, p[0][0], 24); t64(c[0] + 1, 2, p[0][0] + 1, 24); mul<2>(c[32], c[32], a); join_symbols(a[0], a[1], top);
      for (int q = 0; q < count; q++) { BM m = bm(top[q]); for (int i = 1; i < n; i++) { p[q][i][0] = p[q][i][1] = ZV; bma(p[q][i - 1][0], p[q][i - 1][1], m, p[q][i][0], p[q][i][1]); } } }
    alignas(64) u16 top[64]; };
  int power_vectors() const { return (std::max(s.g_len(), s.z_len()) + 63) / 64; }
  void opened_powers(const LeafCoins& r, Powers& o) const { int n[32]; for (int q = 0; q < s.t; q++) n[q] = point(r.pos[q]); o.set(n, s.t, power_vectors()); }
  // ---- the multipliers of z_1, z_2, z_3 at the point x: planes out[a][0 low, 1 high][row]
  typedef u8 Planes[3][2][MAX_ROWS + 192];
  void multipliers(const LeafRecord& r, const Powers& at, int q, Planes& out) const {
    u16 x = at.x[q]; const V (*pw)[2] = at.p[q]; V lo[2], hi[2]; ToSymbol eval, bin[2];
    for (int h = 0; h < 2; h++) if (s.step == 1) lo[h] = pw[h][0], hi[h] = pw[h][1]; else lo[h] = permb2(pw[2 * h][0], EVEN, pw[2 * h + 1][0]), hi[h] = permb2(pw[2 * h][1], EVEN, pw[2 * h + 1][1]);
    u16 t128 = ((u8*)pw[2 * s.step])[0] | ((u8*)pw[2 * s.step])[64] << 8; eval.set(lo, hi);
    for (int a = 0; a < 2; a++) { for (int h = 0; h < 2; h++) eval.apply(r.bin[a] + h, lo[h], hi[h]); bin[a].set(lo, hi); }
    V plain[2][2] = {{lo[0], hi[0]}, {lo[1], hi[1]}}; BM by_x = bm(x);
    for (int i = 0; i < 6; i++) memset(out[i / 2][i & 1], 0, (s.rows + 191) & ~63);
    KV e; K g[64] = {r.vanish, r.top[0], r.top[1]}; aos2kv(g, &e);
    for (int a = 0; a < 2; a++) {
      for (int i = 0; 64 * i < s.lanes; i++) { V l, h; bin[a].apply(r.lagrange + i, l, h); VS(out[a][0] + 64 * i, l); VS(out[a][1] + 64 * i, h); }
      V l, h; bin[a].apply(&e, l, h); auto put = [&](int z, int row, u16 y) { out[z][0][row] = y; out[z][1][row] = y >> 8; };
      u16 minimal = t128 ^ (((u8*)&l)[1 + a] | ((u8*)&h)[1 + a] << 8);
      put(a, s.mask(N1 + a), ((u8*)&l)[0] | ((u8*)&h)[0] << 8); put(a, s.mask(M1 + a), minimal);
      if (a) put(2, s.mask(M3), minimal), put(2, s.mask(M_READ), 1);
    }
    BM shifted[32]; const BM* unit = dual_maps; if (s.step == 2) { for (int c = 0; c < 16; c++) shifted[c] = bm(b16(x, dual[c])), shifted[16 + c] = dual_maps[c]; unit = shifted; }
    auto add = [&](int row, int n, V l, V h) { u64 m = n >= 64 ? ~0ULL : (1ULL << n) - 1; u8 *p = out[2][0] + row, *q = out[2][1] + row;
      VS(p, vx(VL(p), _mm512_maskz_mov_epi8(m, l))); VS(q, vx(VL(q), _mm512_maskz_mov_epi8(m, h))); };
    for (auto& p : r.weights.parts) { int n = p.product ? 2 : (p.count + p.count2 + 63) / 64, c = p.comp.size();
      for (int v = 0; v < n; v++) { V a = ZV, b = ZV;
        for (int i = 0; i < c; i++) if (!p.live || p.live[i] >> v & 1) { V l, h; bin[1].apply(p.value + n * i + v, l, h); bma(l, h, unit[p.comp[i]], a, b); }
        int k = p.count - 64 * v;
        if (p.product) lo[v] = a, hi[v] = b; else if (k >= 64 || !p.count2) add(p.first + 64 * v, k, a, b); else if (k <= 0) add(p.first2 - k, p.count2 + k, a, b);
        else add(p.first + 64 * v, k, a, b), add(p.first2, std::min(p.count2, 64 - k), turn(a, 64 - k), turn(b, 64 - k)); }
      if (!p.product) continue;
      for (auto [t, f] : p.mixed) { V im[2][2]; for (int h = 0; h < 2; h++) if (f) bin[1].apply(f + h, im[h][0], im[h][1]); else im[h][0] = plain[h][0], im[h][1] = plain[h][1];
        for (int b = 0; b < 16; b++) { V l = t->mix[1][b][0], h = t->mix[1][b][1], i = _mm512_set1_epi8(b); if (t->phase0) bma(t->mix[0][b][0], t->mix[0][b][1], by_x, l, h);
          V z = vx(l, gm(h, VB0)); UN for (int v = 0; v < 2; v++) { V c = _mm512_shuffle_epi8(im[v][0], i), d = _mm512_shuffle_epi8(im[v][1], i); lo[v] = vx3(lo[v], gm(c, l), gm(d, h)); hi[v] = vx3(hi[v], gm(c, h), gm(d, z)); } } }
      ToSymbol m; m.set(lo, hi);
      for (int v = 0; 64 * v < p.count; v++) { V l, h, c, d; m.apply(p.scale + v, l, h); if (p.other) m.apply(p.other + v, c, d), bma(c, d, by_x, l, h); add(p.first + 64 * v, p.count - 64 * v, l, h); } }
  }
  // The coefficients y_j alpha_j^i of the multipliers of g, for rows 64 v .. 64 v + 63: c[(v (r + 1) + j) 8 + plane]
  void pin(const LeafCoins& r, V* c) const {
    int n = (s.rows + 63) / 64;
    for (int j = 0; j <= s.r; j++) { KV p; K a = k64(r.alpha[j]); powers(a, k64(r.y[j]), 1, &p); K step = frob(a, 6); V b[8];
      for (int i = 0; i < 8; i++) b[i] = _mm512_set1_epi8(((u8*)&step)[i]);
      V* o = c + 8 * j; memcpy(o, p.p, 512);
      for (int v = 1; v < n; v++, o += 8 * (s.r + 1)) mul<8>(o, b, o + 8 * (s.r + 1)); }
  }
  // The components of z_a at theta: out[c]; z has z_len symbols
  void components(const u16* z, K theta, K* out) const {
    int n = s.z_len() / s.step; KV pw[6]; powers(theta, K1, (n + 63) / 64, pw); BitSums sum[4]; alignas(64) u16 t[128];
    for (int p = 0; p < s.step; p++) for (int j = 0; j < n; j += 64) {
      for (int i = 0; i < 64; i++) t[i] = j + i < n ? z[s.step * (j + i) + p] : 0;
      V lo, hi; split_symbols(t, lo, hi); map(to_m, lo, hi); sum[2 * p].add(lo, pw + j / 64); sum[2 * p + 1].add(hi, pw + j / 64); }
    for (int i = 0; i < 2 * s.step; i++) sum[i].read(out + 8 * i);
  }
  // The weights xi^e on the coefficients of P as sent: e = 1 - m .. -1, 1 .. m
  void p_weights(const LeafRecord& r, K c, K* w) const {
    KV p[8]; powers(r.xi, mul(c, kpow(r.theta[1], s.m - 1)), (2 * s.m + 63) / 64, p); K t[512]; from_kv(p, 2 * s.m, t);
    memcpy(w, t, 16 * (s.m - 1)); memcpy(w + s.m - 1, t + s.m, 16 * s.m);
  }
  static K port_terms(const Weights& w, const u8* ports) {
    K s = K0; for (auto& p : w.ports) { const u8* b = ports + 64 * p.port; K c = p.c;
      if (is0(p.v)) { s ^= mul(c, kload(b + p.from / 8)); continue; }
      KV pw[8]; powers(p.v, c, (p.n + 63) / 64, pw); KV acc, t; k0(&acc);
      for (int i = 0; i < p.n; i += 64) { u64 m = 0; for (int j = 0; j < 64 && i + j < p.n; j++) m |= (u64)(b[(p.from + i + j) >> 3] >> ((p.from + i + j) & 7) & 1) << j; kmask(pw + i / 64, m, &t); ka(&acc, &t); }
      s ^= hs(&acc); }
    return s;
  }
};
