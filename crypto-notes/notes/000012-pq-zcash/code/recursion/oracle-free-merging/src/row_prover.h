// row_prover.h: the prover of the row proof. It is not constant-time, and makes one proof at a time in a thread.
#pragma once
#include "row_check.h"

// All of a prover's randomness: keyed BLAKE3 on the seed key, 32 fresh bytes, the prover's tag, id, x and the witness
struct Tape { Blake::Answer a; u64 at = 0;
  Tape(const u8* seed32, const u8* fresh32, const RowSystem& y, const Bytes& x, const Rows& w) {
    static const Blake g("oracle-free merging: prover tape, version 1"); Bytes b(seed32, seed32 + 32); b.insert(b.end(), fresh32, fresh32 + 32); b.insert(b.end(), y.id.b, y.id.b + 32);
    Head hx = g.head(x.data(), x.size()), hw = g.head(w.w.data(), 8 * w.w.size()); b.insert(b.end(), hx.b, hx.b + 32); b.insert(b.end(), hw.b, hw.b + 32); a = g.ask(b.data(), b.size()); }
  void read(void* o, size_t n) { a.read(at, o, n); at += (n + 1023) / 1024 * 16; }
};
// out = sum over rows first + i, i < count, of weight i times component c
inline void fold_rows(const Rows& w, int first, int count, const KV* weight, int c, KV* out) {
  V stride = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(w.per * w.words));
  static thread_local u64 m[16][16][8];
  for (int v = 0; 64 * v < count; v++) for (int p = 0; p < 16; p++) VS(m[v][p], LinearMap::matrices(weight[v].p[p]));
  for (int k = 0; k < w.words; k++) { V a[16] = {};
    for (int i = 0; i < count; i += 8) { u8 live = count - i >= 8 ? 255 : (1 << (count - i)) - 1;
      V x = l2p(_mm512_mask_i64gather_epi64(ZV, live, stride, w.at(first + i, c) + k, 8));
      UN for (int p = 0; p < 16; p++) a[p] = vx(a[p], af(x, m[i >> 6][p][i >> 3 & 7])); }
    memcpy(out[k].p, a, 1024); }
}
// The sum of terms Omega(Y) f(1/Y) with f binary, by carry-less products on the 128 bit planes of Omega
struct Correlation { int words; V acc[16][2][8] = {};
  // 64 weights at the places 64 q .. of a component f
  void add(int q, const KV* w, const u64* f) { V r[4]; const V rev = _mm512_set1_epi64(0x8040201008040201ULL);
    for (int k = 0; k < words; k++) r[k] = _mm512_set1_epi64(__builtin_bswap64(GA(_mm512_set1_epi64(f[words - 1 - k]), rev)[0]));
    for (int p = 0; p < 16; p++) { V x = p2l(w->p[p]);
      for (int k = 0; k < words; k++) acc[p][0][q + k] = vx(acc[p][0][q + k], _mm512_clmulepi64_epi128(x, r[k], 0)), acc[p][1][q + k] = vx(acc[p][1][q + k], _mm512_clmulepi64_epi128(x, r[k], 1)); } }
  // out[e + 64 words - 1] is the coefficient of Y^e
  void read(K* out) const { for (int k = 0; k < 2 * words; k++) { KV t;
      for (int p = 0; p < 16; p++) { V x; for (int u = 0; u < 8; u++) x[u] = (k < 2 * words - 1 ? acc[p][u & 1][k][u & 6] : 0) ^ (k ? acc[p][u & 1][k - 1][u | 1] : 0); t.p[p] = l2p(x); }
      kv2aos(&t, out + 64 * k); } }
};

struct RowProver {
  const RowSystem& y; const RowShape& s; int calls, groups, room, lg, low_points;
  V *coef, *values, *state, *mid, *tree, *salts, *work; u8* low; double time[8]; u64 tries;
  enum { LOW = MAX_ROWS + 128 };
  explicit RowProver(const RowSystem& y_) : y(y_), s(y_.s) {
    calls = s.column().calls(); groups = calls + (calls - 1 + 15) / 16; lg = s.step == 2 ? 9 : 7; room = 2 << lg; low_points = (s.z_len() + (1 << lg) - 1) >> lg << lg;
    assert((s.symbols() - 1) / 68 == calls - 1 && (s.symbols() - 1) % 68 < 64);
    coef = (V*)big(128L * room * groups); values = alloc<V>(2 << lg); state = alloc<V>(25 << (lg - 3)); mid = alloc<V>(32 << (lg - 3)); tree = (V*)big(128L * s.columns);
    salts = (V*)big(32L * s.columns + 1024); low = (u8*)big(2L * LOW * low_points); work = (V*)big(64L * 2048 * 64);
  }
  int symbol(int group, int lane) const { int e = 64 * (group - calls) + lane; return group < calls ? 68 * group + lane : e < 4 * (calls - 1) ? 68 * (e / 4) + 64 + e % 4 : 1 << 20; }
  V* level(int d) const { return tree + 2 * s.columns - (2 * s.columns >> d); }
  int length(int group) const { for (int i = 0; i < 4; i++) { int n = SALT_SYMBOLS + s.rows + i; if (group == (n % 68 < 64 ? n / 68 : calls + n / 68 / 16)) return s.g_len(); } return s.k(); }

  void randomize(Rows& w, Tape& t, u64* u0) {
    std::vector<u64> r((size_t)s.rows * w.per * w.words / 4 + 8192); t.read(r.data(), 8 * r.size()); size_t at = 0; u64 last = s.m & 63 ? (1ULL << (s.m & 63)) - 1 : ~0ULL;
    auto draw = [&](int row, int c) { u64* p = w.at(row, c); for (int k = 0; k < w.words; k++) p[k] = r.at(at++); p[w.words - 1] &= last; };
    for (int row = 0; row < s.rows; row++) for (int c = 0; c < w.per; c++) if (row >= s.mask(0) || y.tail(c)) draw(row, c);
    for (int h = 0; h < 2; h++) for (int a = 0; a < y.pad_count(); a++) { auto [row, c] = y.pad_place(h, a); draw(row, c); if (!h) w.at(row, c)[0] &= ~1ULL; }
    // M' lies in the kernel of rd: the components of the last phase whose basis element has trace 1 sum to zero
    int top = 16 * (s.step - 1), f = -1; for (int u = 0; u < 16; u++) if (TRACE[y.basis[u]] && f < 0) f = u;
    for (int k = 0; k < w.words; k++) { u64 x = 0; for (int u = 0; u < 16; u++) if (TRACE[y.basis[u]]) x ^= w.at(s.mask(M_READ), top + u)[k]; w.at(s.mask(M_READ), top + f)[k] ^= x; }
    t.read(u0, 8 * s.g_len()); t.read(salts, 32L * s.columns);
  }
  std::vector<u16> z; std::vector<BM> zi;      // Z and 1 / Z on the coset
  // The quotients Q_oj, from their values on a coset that holds no lane
  void quotients(Rows& w) {
    int l = 32 - __builtin_clz(s.lanes), n = 1 << l; V *e = work, *c = work + 2 * n * 32, *scratch = c + 2 * n; static thread_local std::vector<u64> rest; rest.resize((size_t)s.lanes * y.gates.size() * w.words);
    for (int i = 0; i < s.lanes; i++) for (size_t g = 0; g < y.gates.size(); g++) y.gate_rest(w, i, g, &rest[(i * y.gates.size() + g) * w.words]);
    if (z.empty()) for (int x = 0; x < n; x++) { int d = 0; for (int i = 0; i < s.lanes; i++) d += LG[WB[(n + x) ^ i]]; d %= 65535; z.push_back(EX[d]); zi.push_back(bm(EX[65535 - d])); }
    auto extend = [&](V* a) { pair_interpolate(a, s.lanes, 0, scratch); memset(a + 2 * s.lanes, 0, 128 * (n - s.lanes)); pair_fft(a, l, n, false); };
    u32 used = 0; for (auto& g : y.gates) used |= 1u << g.a | 1u << g.b;
    for (int k = 0; k < w.words; k++) {
      for (int comp = 0; comp < w.per; comp++) if (used >> comp & 1) { V* a = e + 2 * n * comp; for (int i = 0; i < s.lanes; i++) a[2 * i] = bits_to_bytes(w.at(i, comp)[k]), a[2 * i + 1] = ZV; extend(a); }
      for (int o = 0; o < s.packs; o++) {
        for (int i = 0; i < s.lanes; i++) { V x[2] = {}; for (size_t g = 0; g < y.gates.size(); g++) if (y.gates[g].pack == o) x[y.gates[g].place >> 3][y.gates[g].place & 7] = rest[(i * y.gates.size() + g) * w.words + k];
          c[2 * i] = l2p(x[0]); c[2 * i + 1] = l2p(x[1]); }
        extend(c);
        for (auto& g : y.gates) if (g.pack == o) { u64 n1 = w.at(s.mask(N1), g.a)[k], n2 = w.at(s.mask(N2), g.b)[k]; BM b = bm(1 << g.place); const V *A = e + 2 * n * g.a, *B = e + 2 * n * g.b;
          V m1 = _mm512_movm_epi8(n1), m2 = _mm512_movm_epi8(n2);
          for (int x = 0; x < n; x++) { V p[2], q[2], t[2];
            UN for (int h = 0; h < 2; h++) { V v = _mm512_set1_epi8(z[x] >> 8 * h); p[h] = _mm512_ternarylogic_epi64(A[2 * x + h], m1, v, 0x78); q[h] = _mm512_ternarylogic_epi64(B[2 * x + h], m2, v, 0x78); }
            mul<2>(p, q, t); bma(t[0], t[1], b, c[2 * x], c[2 * x + 1]); } }
        for (int x = 0; x < n; x++) { V a = ZV, b = ZV; bma(c[2 * x], c[2 * x + 1], zi[x], a, b); c[2 * x] = a; c[2 * x + 1] = b; }
        pair_fft(c, l, n, true);
        for (int i = 0; i < s.slots; i++) for (int h = 0; h < 2; h++) { V x = i < n ? p2l(c[2 * i + h]) : ZV; for (int u = 0; u < 8; u++) { auto [row, comp] = y.quotient_place(o, i, 8 * h + u); w.at(row, comp)[k] = x[u]; } }
      } }
  }
  void coefficients(const Rows& w, const u64* u0) {
    V stride = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(w.words));
    for (int g = 0; g < groups; g++) { V* c = coef + 2L * room * g; int n = length(g) > room / 2 ? room : room / 2; memset(c, 0, 128 * n);
      for (int k = 0; k < w.words; k++) for (int h = 0; h < 2 * s.step; h++) { V in[64];
        for (int i = 0; i < 64; i++) { int row = symbol(g, i) - SALT_SYMBOLS; in[i] = row >= 0 && row < s.rows ? l2p(_mm512_i64gather_epi64(stride, w.at(row, 8 * h) + k, 8)) : ZV; }
        t64(in, 1, c + 2 * (s.step * 64 * k + h / 2) + (h & 1), 2 * s.step); }
      if (!y.plain_basis) for (int i = 0; i < s.k(); i++) RowSystem::map(y.from_m, c[2 * i], c[2 * i + 1]);
      for (int i = 0; i < 64; i++) { int e = symbol(g, i) - SALT_SYMBOLS - s.rows; if (e >= 0 && e < 4) for (int j = 0; j < s.g_len(); j++) ((u8*)(c + 2 * j))[i] = u0[j] >> 16 * e, ((u8*)(c + 2 * j + 1))[i] = u0[j] >> (16 * e + 8); }
      to_graded(c, n, 2); }
  }
  // 64 symbols at each of eight points, to 16 lanes of eight columns
  INLINE static void to_lanes(const V* c, V* w) { UN for (int h = 0; h < 2; h++) { V t[8], o[8];
    UN for (int u = 0; u < 8; u++) t[u] = h ? _mm512_unpackhi_epi8(c[2 * u], c[2 * u + 1]) : _mm512_unpacklo_epi8(c[2 * u], c[2 * u + 1]);
    tq8(t, o); UN for (int q = 0; q < 8; q++) w[4 * (q >> 1) + (q & 1) + 2 * h] = o[q]; } }
  __attribute__((noinline)) void absorb8(int b, int i, int column) { V A[25], *st = state + 25 * i; to_lanes(values + 16 * i, A); bool last = b == calls - 1;
    A[16] = last ? _mm512_set1_epi64(pad_lane(T_LEAF_COLUMN)) : mid[32 * i + b];
    if (last) { int p = (s.symbols() - 1) % 68; A[p / 4] = vx(A[p / 4], _mm512_slli_epi64(_mm512_add_epi64(_mm512_set1_epi64(column), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)), 16 * (p % 4))); }
    if (b) { UN for (int l = 0; l < 25; l++) A[l] = l < 17 ? vx(A[l], st[l]) : st[l]; }
    else { UN for (int l = 0; l < 4; l++) A[l] = vx(A[l], salts[column / 2 + l]); UN for (int l = 17; l < 25; l++) A[l] = ZV; }
    kp8(A); if (last) tq8(A, level(0) + column); else { UN for (int l = 0; l < 25; l++) st[l] = A[l]; } }
  void commit(LeafBody& b) { int n = 1 << lg;
    for (int c = 0; c < s.columns; c += n) for (int k = 0; k < groups; k++) { int g = (k + calls) % groups; gnt(coef + 2L * room * g, length(g), lg, values, y.point(c));
      for (int i = 0; i < n / 8; i++) if (g >= calls) to_lanes(values + 16 * i, mid + 32 * i + 16 * (g - calls)); else absorb8(g, i, c + 8 * i); }
    for (int d = 1; d <= s.depth(); d++) { int m = s.columns >> d, i = 0; for (; i + 8 <= m; i += 8) hash_pairs8(T_LEAF_NODE, level(d - 1) + 2 * i, level(d) + i);
      for (; i < m; i++) hash_pair(T_LEAF_NODE, level(d - 1) + 2 * i, level(d - 1) + 2 * i + 1, (u8*)(level(d) + i)); }
    for (int q = 0; q < s.t; q++) memcpy(&b.top[64 * (s.ports + 2 * q)], level(s.depth(q)) + (s.first(q) >> s.depth(q)), 128);
    // all rows at the first points of B, in the order of the column: low[point][plane][symbol]
    for (int c = 0; c < low_points; c += n) for (int g = groups; g--;) { gnt(coef + 2L * room * g, length(g), lg, values, c);
      for (int x = 0; x < 2 * n; x++) { u8* o = low + (2L * c + x) * LOW;
        if (g < calls) VS(o + 68 * g, values[x]); else for (int e = 0; e < 16 && 16 * (g - calls) + e < calls - 1; e++) memcpy(o + 68 * (16 * (g - calls) + e) + 64, (u8*)(values + x) + 4 * e, 4); } }
  }
  void open(const LeafRecord& r, LeafBody& b) { int bytes = s.column().bytes; static thread_local u16 X[1024]; static thread_local BM m[1024];
    for (int q = 0; q < s.t; q++) { int x = r.pos[q]; u8* o = &b.columns[(size_t)q * bytes]; x_basis_b(y.point(x), s.g_len(), X); for (int i = 0; i < s.g_len(); i++) m[i] = bm(X[i]);
      for (int g = 0; g < groups; g++) { const V* c = coef + 2L * room * g; V l = ZV, h = ZV; for (int i = 0, n = length(g); i < n; i++) bma(c[2 * i], c[2 * i + 1], m[i], l, h);
        alignas(64) u16 t[64]; join_symbols(l, h, t); for (int i = 0; i < 64; i++) if (symbol(g, i) < s.symbols()) memcpy(o + 2 * symbol(g, i), t + i, 2); }
      for (int l = 0; l < 4; l++) { u64 v = salts[x / 8 * 4 + l][x & 7]; memcpy(o + 8 * l, &v, 8); }
      u16 p = x; memcpy(o + bytes - 2, &p, 2);
      for (int d = 0; d < s.depth(q); d++) memcpy(&b.siblings[64 * (s.steps(q) + d)], level(d) + ((x >> d) ^ 1), 64); }
  }
  // g at the first points, then its coefficients
  void second(const LeafRecord& r, LeafBody& b) { int per = (s.rows + 63) / 64, n = (s.g_len() + 127) & ~127; V *c = work, *acc = c + 32 * 128 * 8, t[256], u[256]; y.pin(r, c); memset(acc, 0, 512L * n);
    for (int v = 0; v < per; v++) for (int i = 0; i < 8; i += 2) { u64 k = s.rows - 64 * v >= 64 ? ~0ULL : (1ULL << (s.rows & 63)) - 1; memset(t, 0, sizeof t);
      for (int j = 0; j <= s.r; j++) for (int h = 0; h < 2; h++) t[2 * j + h] = _mm512_maskz_mov_epi8(k, c[8 * ((s.r + 1) * v + j) + i + h]);
      to_graded(t, 128, 2);
      for (int x0 = 0; x0 < n; x0 += 128) { pn128<0>(t, u, 2, x0);
        for (int x = 0; x < 128; x++) { const u8* f = low + 2L * (x0 + x) * LOW + SALT_SYMBOLS + 64 * v; V a[2] = {VL(f), VL(f + LOW)}, o[2], *d = acc + 8 * (x0 + x) + i; mul<2>(a, u + 2 * x, o); d[0] = vx(d[0], o[0]); d[1] = vx(d[1], o[1]); } } }
    Ks g(1024); KV e; k0(&e);
    for (int x = 0; x < s.g_len(); x++) { memcpy(e.p, acc + 8 * x, 512); const u8* f = low + 2L * x * LOW + SALT_SYMBOLS + s.rows; u64 u0 = 0; for (int i = 0; i < 4; i++) u0 |= (u64)(f[i] | f[LOW + i] << 8) << 16 * i; g[x] = hs(&e) ^ k64(u0); }
    interpolate(g.data(), s.g_len()); to_monomial(g.data(), 1024); for (int j = 0; j < s.g_len(); j++) memcpy(&b.message[0][8 * j], &g[j], 8);
  }
  void third(const Rows& w, const LeafRecord& r, LeafBody& b) { int W = w.words, m = s.m; static thread_local KV own[32][4], A[32][4], B[32][4]; KV tp[4], t, z; powers(r.tau, K1, W, tp); kb(r.vanish, &z);
    u32 used = 0; for (auto& g : y.gates) used |= 1u << g.a | 1u << g.b;
    for (int c = 0; c < w.per; c++) if (used >> c & 1) { fold_rows(w, 0, s.lanes, r.lagrange, c, own[c]);
      for (int k = 0; k < W; k++) { kmask(&z, w.at(s.mask(N1), c)[k], &t); ka(&t, own[c] + k); km(&t, tp + k, A[c] + k); kmask(&z, w.at(s.mask(N2), c)[k], B[c] + k); ka(B[c] + k, own[c] + k); } }
    static thread_local std::vector<RowSystem::Pair> pairs; pairs.clear(); pairs.reserve(64); Correlation* loose = new (alloc<Correlation>(1)) Correlation; loose->words = W;
    for (size_t g = 0; g < y.gates.size(); g++) { pairs.emplace_back(); for (int k = 0; k < W; k++) kms(A[y.gates[g].a] + k, r.kappa_g[g], pairs.back().u + k), pairs.back().v[k] = B[y.gates[g].b][k]; }
    y.linear_part(w, r, own, pairs, *loose); assert(pairs.size() <= 64);
    // the products of all pairs at 512 points
    K* flat = (K*)work; V* side[2] = {work + 8192, work + 8192 + 8 * 1024}; K g[64] = {}, p[512];
    for (int h = 0; h < 2; h++) { for (size_t i = 0; i < pairs.size(); i++) from_kv(h ? pairs[i].v : pairs[i].u, 64 * W, flat + 256 * i);
      memset(side[h], 0, 64 * 8192);
      for (int j = 0; j < m; j++) { for (size_t i = 0; i < pairs.size(); i++) g[i] = flat[256 * i + (h ? m - 1 - j : j)]; aos2kv(g, &t); for (int q = 0; q < 16; q++) side[h][1024 * (q / 2) + 2 * j + (q & 1)] = t.p[q]; }
      for (int q = 0; q < 8; q++) to_graded(side[h] + 1024 * q, 256, 2), pair_fft(side[h] + 1024 * q, 9, 0, false); }
    for (int x = 0; x < 512; x++) { KV a, c; for (int q = 0; q < 16; q++) a.p[q] = side[0][1024 * (q / 2) + 2 * x + (q & 1)], c.p[q] = side[1][1024 * (q / 2) + 2 * x + (q & 1)]; p[x] = kdot(&a, &c, 1); }
    knb(p, 9, 0, 1); to_monomial(p, 512);           // p[e + m - 1] is the coefficient of Y^e
    K c[512], a[256]; loose->read(c); free(loose); for (int i = 0; i < 2 * m - 1; i++) p[i] ^= c[i + 64 * W - m];
    KV sum[4] = {}; for (int comp : y.read) for (int k = 0; k < W; k++) kms(A[comp] + k, r.gamma_c[comp], &t), ka(sum + k, &t);
    from_kv(sum, m, a); for (int j = 0; j < m; j++) p[m + j] ^= a[j];
    for (int h = 0; h < 2; h++) { KV e[4] = {}; for (int i = 0; i < y.pad_count(); i++) { auto [row, comp] = y.pad_place(h, i); kb(beta(i & 127), &z); for (int k = 0; k < W; k++) kmask(&z, w.at(row, comp)[k], &t), ka(e + k, &t); }
      from_kv(e, m, a); for (int j = 0; j < m; j++) p[m - 1 - j + h * m] ^= a[j]; }
    memcpy(b.message[1].data(), p, 16 * (m - 1)); memcpy(&b.message[1][16 * (m - 1)], p + m, 16 * m);
  }
  void fourth(const LeafRecord& r, LeafBody& b) { static thread_local RowSystem::Planes m; Ks v(1024); int per = (s.rows + 63) / 64;
    static thread_local RowSystem::Powers at;
    for (int x = 0; x < s.z_len(); x++) { if (!(x & 63)) { int n[64]; for (int i = 0; i < 64; i++) n[i] = x + i; at.set(n, 64, 2 * s.step + 1); }
      y.multipliers(r, at, x & 63, m); KV e; k0(&e); const u8* f = low + 2L * x * LOW + SALT_SYMBOLS;
      for (int i = 0; i < per; i++) { V l = VL(f + 64 * i), h = VL(f + LOW + 64 * i), t = vx(l, gm(h, VB0));
        UN for (int a = 0; a < 3; a++) { V c = VL(m[a][0] + 64 * i), d = VL(m[a][1] + 64 * i); e.p[2 * a] = vx3(e.p[2 * a], gm(c, l), gm(d, h)); e.p[2 * a + 1] = vx3(e.p[2 * a + 1], gm(c, h), gm(d, t)); } }
      v[x] = hs(&e); }
    interpolate(v.data(), s.z_len()); to_monomial(v.data(), 1024); u16* z = (u16*)b.message[2].data();
    for (int j = 0; j < s.z_len(); j++) for (int a = 0; a < 3; a++) z[a * s.z_len() + j] = (u64)v[j][0] >> 16 * a;
  }
  // The least nonce that grinds and gives a valid challenge; c moves along the chain
  bool grind(LeafRecord& r, int i, Sha256& h, u8* c, const u8* rt, u64& nonce) { State st; chain_input(st, c, rt, 0); u32 mask = __builtin_bswap32((1u << s.grind[i]) - 1), padding[64]; sha_padding_words(h.blocks + 1, padding);
    const V swap = _mm512_set4_epi32(0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203), even = _mm512_slli_epi32(IOTA16, 1), odd = _mm512_add_epi32(even, _mm512_set1_epi32(1));
    for (u64 n = 0; n < 1ULL << (s.grind[i] + 8); n += 16) { V A[2][25], w[16], g[8];
      UN for (int k = 0; k < 2; k++) { UN for (int l = 0; l < 25; l++) A[k][l] = _mm512_set1_epi64(st.lane[l]); A[k][16] = vx(A[k][16], _mm512_add_epi64(_mm512_set1_epi64(n + 8 * k), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7))); kp8(A[k]); }
      UN for (int l = 0; l < 8; l++) w[2 * l] = _mm512_shuffle_epi8(_mm512_permutex2var_epi32(A[0][l], even, A[1][l]), swap), w[2 * l + 1] = _mm512_shuffle_epi8(_mm512_permutex2var_epi32(A[0][l], odd, A[1][l]), swap);
      for (int l = s.digest[i] / 4; l < 16; l++) w[l] = _mm512_and_si512(w[l], _mm512_set1_epi32(4 * l < s.digest[i] && s.digest[i] & 3 ? ~0u << (32 - 8 * (s.digest[i] & 3)) : 0));
      w[15] = _mm512_ternarylogic_epi32(w[15], _mm512_set1_epi32(0xffff0000), _mm512_set1_epi32((i + 1) << 8), 0xea);
      UN for (int l = 0; l < 8; l++) g[l] = _mm512_set1_epi32(h.h[l]);
      sha_block16<false>(g, w); sha_block16<true>(g, w, padding);
      for (u32 hit = _mm512_testn_epi32_mask(g[0], _mm512_set1_epi32(mask)); hit; hit &= hit - 1) { State t; chain_input(t, c, rt, nonce = n + __builtin_ctz(hit)); kp(t.lane); memset(r.d[i], 0, DIGEST); memcpy(r.d[i], t.lane, s.digest[i]);
        if (y.ask(r, i, h) && (i < 3 || y.may_open(r.pos))) { memcpy(c, t.lane, 64); h.fill(r.d[i], DIGEST); h.fill(r.link[i].b, 32); return true; } } }
    return false;
  }
  // Proves on the rows w, whose witness is laid. r.x is the statement. The prover does not test the witness; callers run Check
  bool prove(Rows& w, const u8* ports, const u8* seed32, const u8* fresh32, LeafRecord& r, LeafBody& b) {
    double t0 = now(); int lap = 0; auto tick = [&] { double t = now(); time[lap++] = t - t0; t0 = t; };
    r.sys = &y; b.size(s); memcpy(b.top.data(), ports, 64 * s.ports); Tape t(seed32, fresh32, y, r.x, w); alignas(64) u64 u0[1024]; t.read(b.first, 32); randomize(w, t, u0); tick();
    quotients(w); tick(); coefficients(w, u0); commit(b); tick();
    u8 c[64], rt[64]; memcpy(c, b.first, 32); memcpy(c + 32, y.id.b, 32); Sha256 h = y.prefix(r, 0); double ground = 0;
    for (int i = 0; i < LEAF_ROUNDS; i++) {
      if (i == 1) second(r, b); if (i == 2) y.after_second(r), third(w, r, b); if (i == 3) y.after_third(r), fourth(r, b);
      StringShape f = i ? s.message(i - 1) : s.top(); hash(f.tag, i ? b.message[i - 1].data() : b.top.data(), f.bytes, rt, 0, f.aligned); if (i) tick();
      double g = now(); tries = i ? tries : 0; if (!grind(r, i, h, c, rt, b.nonce[i])) return false; tries += b.nonce[i] + 1; g = now() - g; ground += g; t0 += g; }
    open(r, b); tick(); time[7] = ground; return true;
  }
};
