// node_prover.h: Merge
#pragma once
#include <functional>
#include "node.h"

// What the merger holds of a slot
struct Held { const Record* record; const Body* body; const State* in; /* the inputs of its calls, from Check */ Local local; };

struct NodeProver {
  const NodeType* Tp; NodeRecord* n; NodeBody* B;
  V* rows;            // [group][lane][8]: byte z, bit u of vector o is entry 64 lane + z of row 8 o + u
  V* coeff;           // [vector][z][plane][lane]: coefficient 64 mu lane + z of 64 polynomials
  V* first;           // the first 2048 mu columns
  V *tree, *mult, *sponge, *slab, *mid;
  u64 (*io)[2][32];   // input and output of each call
  KV (*wide)[2][LANES];
  Table table[4]; FixedWeights fw[4]; RoundTwo x;
  KQ *folded, *far;   // the rows folded at xi1: [slot][point of Pi_2][lane], and at the further points
  GateValues (*weight)[128];
  KV v[4][LANES]; K gamma[4][256];
  double clock[10];
  std::function<void(int)> lie;      // for tests: called with -1 once the rows are laid, and with i before message i is sent
  V* row(int g, int l) { return rows + ((long)g * LANES + l) * 8; }
  V* co(int b, int z, int h) { return coeff + (((long)b * 64 * Tp->mu + z) * 2 + h) * LANES; }
  V* level(int d) { return tree + 2 * Tp->ell - (2 * Tp->ell >> d); }
  NodeProver() {
    rows = (V*)big(464L * 208 * 64); coeff = (V*)big(15L * 256 * 26 * 64 + 4096); first = (V*)big(15L * 4096 * 128); tree = (V*)big(65536L * 128 + 4096); mult = (V*)big(5L * 16 * 712 * 128);
    sponge = (V*)big(256 * 25 * 64); slab = (V*)big(16 * 258 * 64); mid = (V*)big(256 * 16 * 64); io = (u64(*)[2][32])big(4L * MAX_CALLS * 512); wide = (KV(*)[2][LANES])big(4 * 2 * 26 * 1024);
    folded = (KQ*)big(4L * 128 * 26 * sizeof(KQ)); far = (KQ*)big(512L * 26 * sizeof(KQ)); weight = (GateValues(*)[128])big(4L * 128 * sizeof(GateValues)); row_matrices();
  }

  // ------------------------------------------------------------ the rows
  NI void run_calls(u64 (*c)[2][32], V* p) {
    V S[32], t[8]; UN for (int h = 0; h < 4; h++) { UN for (int u = 0; u < 8; u++) t[u] = VL(c[u][0] + 8 * h); tq8(t, S + 8 * h); }
    for (int r = 0; r < 12; r++) { rd8(S); if (r % 3 == 0) { UN for (int l = 0; l < 25; l++) p[8 * l] = l2p(S[l]); p[200] = _mm512_movm_epi8(1ULL << r / 3); p += 208; } S[0] = vx(S[0], _mm512_set1_epi64(RCi(r))); }
    UN for (int h = 0; h < 4; h++) { tq8(S + 8 * h, t); UN for (int u = 0; u < 8; u++) VS(c[u][1] + 8 * h, t[u]); }
  }
  void witness(const Held* held) { auto& T = *Tp; auto& g = T.grid;
    for (int c = 0; c < T.f; c++) { auto* q = io + MAX_CALLS * c; const Content* k = held[c].record->kind; int g0 = c * g.bit_groups();
      for (int i = 0; i < g.calls(); i++) { memset(q[i][0], 0, 256); if (i < k->layout.calls) memcpy(q[i][0], held[c].in + i, 200); }
      for (int j = 1; j <= 16; j++) memcpy(q[g.phi(j)][0], held[c].local.s[j - 1], 128), q[g.phi(j)][0][16] = pad_lane(phi_tag(j));
      for (int i = 0; i < 8 * g.G; i++) run_calls(q + 8 * i, row(g0 + 4 * (i / 8), 0) + (i & 7));
      for (int j = 0; j < 16; j++) ((u8*)(row(g0 + 4 * (g.G - 1), 25) + 6 + j / 8))[20] |= held[c].local.bit[j] << (j & 7);
      memset((void*)wide[c], 0, sizeof wide[0]); k->wide(*held[c].record, *held[c].body, wide[c]);
      for (int w = 0; w < 2 * g.W; w++) for (int l = 0; l < LANES; l++) for (int o = 0; o < 8; o++) row(g0 + 4 * g.G + w, l)[o] = wide[c][w >> 1][l].p[8 * (w & 1) + o];
    } }
  void coefficients() { auto& T = *Tp;
    for (int b = 0; b < T.vectors; b++) for (int h = 0; h < 2; h++) for (int p = 0; p < T.mu; p++) for (int l = 0; l < LANES; l++) { V in[64];
      for (int k = 0; k < 16; k++) { int u = T.lane_at(b, k); UN for (int i = 0; i < 4; i++) in[4 * k + i] = u < 0 ? ZV : row(u * T.mu + p, l)[2 * i + h]; }
      t64(in, 1, co(b, p, h) + l, 2 * LANES * T.mu); } }

  // ------------------------------------------------------------ round 1: encode and hash, 1024 mu points at a time
  // The upper layers, on the 26 lanes of one plane; the lowest Skip of them have constants outside GF(256) and are left for later
  template <int Skip> NI void upper(const V* __restrict s, V* __restrict o, long so, const u64* m) {
    V r[16]; UN for (int i = 0; i < 16; i++) r[i] = i < 10 ? vx(s[i], af(s[i + 16], m[0])) : s[i];
    UN for (int i = 0; i < 8; i++) BF(r[i], r[i + 8], m[1])
    UN for (int h = 0; h < 2; h++) UN for (int i = 0; i < 4; i++) BF(r[8 * h + i], r[8 * h + i + 4], m[2 + h])
    if (Skip < 2) { UN for (int h = 0; h < 4; h++) UN for (int i = 0; i < 2; i++) BF(r[4 * h + i], r[4 * h + i + 2], m[4 + h]) }
    if (Skip < 1) { UN for (int h = 0; h < 8; h++) BF(r[2 * h], r[2 * h + 1], m[8 + h]) }
    UN for (int i = 0; i < 16; i++) o[i * so] = r[i];
  }
  // 64 symbols of eight columns, from planes to sixteen vectors of lanes
  AI void to_lanes(const V* c, V* w) { UN for (int h = 0; h < 2; h++) { V t[8], o[8]; UN for (int u = 0; u < 8; u++) t[u] = h ? _mm512_unpackhi_epi8(c[2 * u], c[2 * u + 1]) : _mm512_unpacklo_epi8(c[2 * u], c[2 * u + 1]);
    tq8(t, o); UN for (int q = 0; q < 8; q++) w[4 * (q >> 1) + (q & 1) + 2 * h] = o[q]; } }
  template <int Stage> NI void absorb8(const V* __restrict c, V* __restrict s, V lane16, V* __restrict out) {       // 0 first block, 1 middle, 2 last
    V A[25]; to_lanes(c, A); A[16] = lane16; UN for (int i = 0; i < 25; i++) A[i] = i < 17 ? (Stage ? vx(A[i], s[i]) : A[i]) : Stage ? s[i] : ZV;
    kp8(A); if (Stage == 2) { V t[8]; tq8(A, t); UN for (int u = 0; u < 8; u++) out[u] = t[u]; } else { UN for (int i = 0; i < 25; i++) s[i] = A[i]; }
  }
  void commit() { auto& T = *Tp; int nz = 128 * T.mu, N = 8 * nz, lm = T.mu - 1; long so = nz + 2;
    for (int c = 0; c < T.ell / N; c++) { u64 m[16]; int q = 16 * c; m[0] = MM[WB[q >> 4]]; m[1] = MM[WB[q >> 3]];
      for (int i = 0; i < 8; i++) { if (i < 2) m[2 + i] = MM[WB[(q >> 2) + 2 * i]]; if (i < 4) m[4 + i] = MM[WB[(q >> 1) + 2 * i] & 255]; m[8 + i] = MM[WB[q + 2 * i] & 255]; }
      for (int k = 0; k < T.vectors; k++) { int b = (k + T.nb) % T.vectors;       // the vector of lanes 16 comes first
        for (int z = 0; z < nz; z++) { const V* s = co(b, 0, 0) + LANES * z; if (c < 16) upper<0>(s, slab + z, so, m); else if (c < 32) upper<1>(s, slab + z, so, m); else upper<2>(s, slab + z, so, m); }
        if (c >= 16) for (int e = c >= 32; e >= 0; e--) for (int l = 0; l < 16; l++) if (!(l >> e & 1)) { BM w = TW[(q + l) >> (e + 1)]; V *a = slab + l * so, *y = a + (so << e);
          for (int z = 0; z < nz; z += 2) { bma(y[z], y[z + 1], w, a[z], a[z + 1]); y[z] = vx(y[z], a[z]); y[z + 1] = vx(y[z + 1], a[z + 1]); } }
        for (int l = 0; l < 16 * T.mu; l++) { int p = N * c + 64 * l; V t[128], u[128], *o = c > 1 ? t : first + ((long)b * 2 * N + p) * 2, *y = slab + (l >> lm) * so + 128 * (l & lm);
          if (lm && !(l & 1)) lay2(y, 128, 6, p);
          mid8x(y, u, p); lo8x<0>(u, o, 2, p, 8);
          for (int i = 0; i < 8; i++) { V *s = sponge + (8 * l + i) * 25, *e = mid + (8 * l + i) * 16;
            if (b == T.nb) to_lanes(o + 16 * i, e); else if (b == 0) absorb8<0>(o + 16 * i, s, e[0], 0); else if (b < T.nb - 1) absorb8<1>(o + 16 * i, s, e[b], 0);
            else absorb8<2>(o + 16 * i, s, _mm512_set1_epi64(pad_lane(T_COLUMN)), level(0) + p + 8 * i); } } }
      for (int d = 1; d < 8; d++) for (int i = N * c >> d; i < N * (c + 1) >> d; i += 8) hash_pairs8(T_NODE, level(d - 1) + 2 * i, level(d) + i); }
    for (int d = 8; d <= T.depth; d++) for (int i = 0; i < T.ell >> d; i += 8) hash_pairs8(T_NODE, level(d - 1) + 2 * i, level(d) + i);
    memcpy(B->message[0].data(), level(T.depth), 64 * T.subroots);
  }
  // The sum of multiplier times row, for H pairs of multipliers from h0 on with nc coefficients; n coefficients go out, H symbols each
  template <int H> __attribute__((noinline)) void combine(int h0, int nc, u16* out, int n) { auto& T = *Tp; static V E[H][2050], acc[1024][2 * H]; static u16 r[H][4096];
    int lg = 7; while (2 << lg <= nc) lg++; int N = 1 << lg;
    for (int k = 0; k < 2048 * T.mu; k += N) {
      for (int b = 0; b < T.vectors; b++) { for (int h = 0; h < H; h++) { V* z = T.Z(mult, h0 + h, b, 0); if (lg > 7) gnt(z, nc, lg, E[h], k); else coset128(z, nc, k, E[h]); }
        const V* c = first + ((long)b * 2048 * T.mu + k) * 2;
        for (int y = 0; y < N; y++) { V l = c[2 * y], g = c[2 * y + 1], m = vx(l, gm(g, VB0));
          UN for (int h = 0; h < H; h++) { V a = E[h][2 * y], e = E[h][2 * y + 1], p = b ? acc[y][2 * h] : ZV, q = b ? acc[y][2 * h + 1] : ZV; acc[y][2 * h] = vx3(p, gm(a, l), gm(e, g)); acc[y][2 * h + 1] = vx3(q, gm(a, g), gm(e, m)); } } }
      for (int i = 0; i < N * H; i += 8) { alignas(16) u16 s[8]; _mm_store_si128((K*)s, l4(h16(&acc[0][0] + 2 * i))); for (int e = 0; e < 8; e++) r[(i + e) % H][k + (i + e) / H] = s[e]; } }
    for (int h = 0; h < H; h++) { bi(r[h], 10 + T.mu); for (int e = 0; e < n; e++) out[H * e + h] = r[h][e]; }
  }

  // ------------------------------------------------------------ round 3: P_1 and P'
  // A row polynomial has bits at the 64 points of Pi_1. Point x + 8 k weighs rows 8 o .. 8 o + 7 as point x weighs those of o + k, so the values at the eight points
  // are a convolution on three bits. After summing over supersets, on both sides, it has 27 products
  static inline u64 at_point[256][8];
  template <class T> AI void supersets(T* a) { UN for (int b = 1; b < 8; b *= 2) UN for (int i = 0; i < 8; i++) if (!(i & b)) a[i] ^= a[i | b]; }
  void row_matrices() { for (int y = 64; y < 256; y++) { for (int o = 0; o < 8; o++) { u8 c[8]; for (int u = 0; u < 8; u++) { c[u] = 1; for (int b = 0; b < 6; b++) c[u] = GM[c[u]][WB[(y ^ (8 * o + u)) >> b] ^ 1]; } at_point[y][o] = mcols(c); } supersets(at_point[y]); } }
  NI void row_at(const V* __restrict p, int y, V (*__restrict o)[LANES], int n) { V m[8]; UN for (int i = 0; i < 8; i++) m[i] = _mm512_set1_epi64(at_point[y][i]);
    for (int l = 0; l < n; l++, p += 8) { V a[8], r[8]; UN for (int i = 0; i < 8; i++) a[i] = p[i]; supersets(a);
      UN for (int u = 0; u < 8; u++) { r[u] = GA(a[u], m[0]); UN for (int t = 1; t < 8; t++) if (!(t & ~u)) r[u] ^= GA(a[u ^ t], m[t]); }
      supersets(r); UN for (int k = 0; k < 8; k++) o[k][l] = r[k]; } }
  // s has values at 256 points. On each coset c of Pi_1 it agrees with a polynomial of degree below 64, whose values at the points below 128 go to e[128 c ..]
  NI void pieces(const V* s, long ss, V* __restrict e, long es) { for (int c = 0; c < 4; c++) { V k[64]; intt64(s + 64 * c * ss, ss, k, 64 * c);
    for (int h = 0; h < 2; h++) { V* o = e + (128 * c + 64 * h) * es; if (h != c) ntt64(k, o, es, 64 * h); else for (int a = 0; a < 64; a++) o[a * es] = s[(64 * c + a) * ss]; } } }
  static void second_coset(const KQ* t, KQ* o) { for (int p = 0; p < 16; p++) { V k[64]; intt64(t->p + p, 17, k, 0); ntt64(k, o->p + p, 17, 64); } }
  // acc[128 c + y] += w(y) s_c(y), for symbols s with planes lo, hi at 256 points and weights w at 64
  void weighted(const V* lo, const V* hi, const KQ* w, KV* acc) { static V e[2][512]; static KQ w2[64]; pieces(lo, 1, e[0], 1); pieces(hi, 1, e[1], 1); second_coset(w, w2);
    for (int y = 0; y < 128; y++) { const V* u = y < 64 ? w[y].p : w2[y - 64].p;
      for (int c = 0; c < 4; c += 2) { V k[2][3], *d[2]; UN for (int h = 0; h < 2; h++) { V a = e[0][128 * (c + h) + y], b = e[1][128 * (c + h) + y]; k[h][0] = b; k[h][1] = vx(a, b); k[h][2] = vx(a, gm(b, _mm512_set1_epi8(B0 ^ 1))); d[h] = acc[128 * (c + h) + y].p; }
        UN for (int p = 0; p < 16; p += 2) { V a = u[p], b = u[p + 1], t = vx(a, b); UN for (int h = 0; h < 2; h++) { V s = gm(t, k[h][0]); d[h][p] = vx3(d[h][p], s, gm(a, k[h][1])); d[h][p + 1] = vx3(d[h][p + 1], s, gm(b, k[h][2])); } } } } }
  // The junctions of two points, 8 apart, against their weights
  NI void junctions(const KV* __restrict w, const V (*__restrict J)[12], KV* __restrict o) { V e[2][10];
    UN for (int h = 0; h < 2; h++) { UN for (int i = 0; i < 9; i++) e[h][i] = J[h][i / 3 * 4 + i % 3];
      e[h][9] = _mm512_mask_blend_epi8(0x0404040404040404ULL, _mm512_mask_blend_epi8(0x0202020202020202ULL, J[h][3], _mm512_slli_epi64(J[h][7], 8)), _mm512_slli_epi64(J[h][11], 16)); }
    for (int p = 0; p < 16; p++) { V a = o[0].p[p], b = o[8].p[p];
      UN for (int i = 0; i < 10; i += 2) { V u = w[i].p[p], v = w[i + 1].p[p]; a = vx3(a, gm(e[0][i], u), gm(e[0][i + 1], v)); b = vx3(b, gm(e[1][i], u), gm(e[1][i + 1], v)); }
      o[0].p[p] = a; o[8].p[p] = b; } }
  // The sum of lane[l] place[z] times entry 64 l + z. Entries from 1,621 on are zero
  SE lane_var[LANES]; KV place_var;
  K tie_sum(const V* v, long stride) { KV s; dots(v, stride, lane_var, 1, LANES, s.p); return kdot(&s, &place_var, 1); }
  void round3(int c, K* P) { auto& T = *Tp; auto& g = T.grid; Table& S = table[c]; const Variables& var = x.v; int g0 = c * g.bit_groups(); auto* q = io + MAX_CALLS * c;
    static KV acc[512], join[256], u0[10], w[10]; static KQ small[64], capv[256], cape[512]; static V side[2][256][4], lo[256], hi[256], elo[256], ehi[256], slo[256], shi[256]; static K caps[256][64];
    KV t, u, capw; K a[128]; V rc[12]; for (int i = 0; i < 12; i++) rc[i] = bits_to_bytes(RCi(i));
    // weights of the junctions on bytes: for each of three, lanes 0-7, 8-15 and the capacity; then lane 16 of all three
    for (int f = 0; f < 10; f++) { for (int z = 0; z < 64; z++) a[z] = f < 9 ? var.c[C_JOIN + 13 * (f / 3) + (f % 3 == 2 ? 9 : 4 * (f % 3)) + (z >> 4)] : (z & 7) < 3 ? mul(var.c[C_JOIN + 13 * (z & 7) + 8], beta(z & 56)) : K0;
      aos2kv(a, &t); if (f < 9) km(&t, &TAU16, u0 + f); else u0[f] = t; }
    for (int z = 0; z < 64; z++) a[z] = var.c[C_CAPACITY + (z >> 4)]; aos2kv(a, &t); km(&t, &TAU16, &capw);
    memset((void*)acc, 0, sizeof acc); memset((void*)join, 0, sizeof join); memset(caps, 0, sizeof caps);
    for (int j = 0; j < g.G; j++) { bool last = j == g.G - 1;
      { SE e; sex(var.b[j], &e); for (int f = 0; f < 10; f++) kse(u0 + f, &e, w + f); }
      for (int y0 = 64; y0 < 256; y0 += y0 % 8 == 7 ? 57 : 1) { V r[8][LANES], f[8][25], J[8][12];
        for (int s = 0; s < 4; s++) { row_at(row(g0 + 4 * j + s, 0), y0, r, last && !s ? 26 : 25);
          for (int k = 0, y = y0; k < 8; k++, y += 8) {
            if (s) back8<true>(r[k], f[k], J[k] + 4 * s - 4); else { back8<false>(r[k], 0, side[0][y]); if (last) slo[y] = gm(vx(side[0][y][0], side[0][y][1]), permb(_mm512_set1_epi8(20), r[k][25])); }
            forward8(r[k], rc + 3 * s, f[k]); if (s == 3) pack_out(f[k], side[1][y]); } }
        for (int k = 0; k < 8; k += 2) junctions(w, J + k, join + y0 + 8 * k); }
      for (int y = 0; y < 64; y++) for (int e = 0; e < 2; e++) { u64* s = q[64 * j + y][e]; V* o = side[e][y]; o[0] = VL(s); o[1] = VL(s + 8); o[2] = VL(s + 17); o[3] = _mm512_cvtepu8_epi64(k64(s[16]));
        if (last && !e) slo[y] = ((u8*)(row(g0 + 4 * j, 25) + y / 8))[20] >> (y & 7) & 1 ? vx(o[0], o[1]) : ZV; }
      for (int e = 0; e < 2; e++) { int z = 2 * (j & 7) + e;
        for (int y = 0; y < 256; y++) { const V* o = side[e][y]; lo[y] = permb2(o[0], EVEN, o[1]); hi[y] = permb2(o[0], ODD, o[1]);
          elo[y] = _mm512_mask_permutexvar_epi8(elo[y], 15ULL << 4 * z, EVERY16, o[3]); ehi[y] = _mm512_mask_permutexvar_epi8(ehi[y], 15ULL << 4 * z, EVERY16, _mm512_bsrli_epi128(o[3], 8));
          UN for (int p = 0; p < 16; p++) t.p[p] = gm(capw.p[p], o[2]); caps[y][2 * j + e] = hs(&t); }
        if (S.used[2 * j + e]) weighted(lo, hi, S.main + 64 * (2 * j + e), acc); }
      if ((j & 7) == 7 || last) {            // symbols 64-67 of eight groups
        for (int i = 0; i < 64; i++) { K b[64] = {}; for (int k = j & ~7; k <= j; k++) memcpy(b + 8 * (k & 7), S.extra[64 * k + i], 128); aos2kv(b, (KV*)(small + i)); }
        weighted(elo, ehi, small, acc); }
    }
    // the selector gates, as 32 symbols
    for (int y = 0; y < 256; y++) { V s = slo[y]; slo[y] = permb2(s, EVEN, ZV); shi[y] = permb2(s, ODD, ZV); }
    for (int i = 0; i < 64; i++) { for (int z = 0; z < 64; z++) a[z] = S.selector[i][z >> 3 & 3]; aos2kv(a, &t); km(&t, &BETA16, (KV*)(small + i)); }
    weighted(slo, shi, small, acc);
    // the capacities: one element for each call and side
    for (int y = 0; y < 256; y++) aos2kv(caps[y], (KV*)(capv + y)); for (int p = 0; p < 16; p++) pieces(capv->p + p, 17, cape->p + p, 17);
    for (int i = 0; i < 64; i++) { K b[64] = {}; for (int j = 0; j < g.G; j++) memcpy(b + 2 * j, S.capacity[64 * j + i], 32); aos2kv(b, (KV*)(small + i)); }
    second_coset(small, capv); for (int y = 0; y < 512; y++) kma((KV*)(cape + y), (KV*)((y & 127) < 64 ? small + (y & 63) : capv + (y & 63)), acc + y);
    // fixed weights on the bit rows of wide rows
    static K D[4][320], R[320], J[320], A[320]; memset(R, 0, sizeof R);
    for (auto* b : fw[c].bits) if (b->w < g.W) for (int h = 0; h < 2; h++) { V e[128], k[64], *p = row(g0 + 4 * g.G + 2 * b->w + h, b->lane);
      for (int i = 0; i < 64; i++) b->weight(64 * h + i, (KV*)(small + i)), e[i] = bits_to_bytes(_mm512_test_epi8_mask(p[i >> 3], _mm512_set1_epi8(1 << (i & 7))));
      second_coset(small, capv); intt64(e, 1, k, 0); ntt64(k, e + 64, 1, 64);
      for (int y = 0; y < 128; y++) { k0(&t); kv8((KV*)(y < 64 ? small + y : capv + y - 64), e[y], &t); R[y] ^= hs(&t); } }
    // cell (0, 0) holds the constant, and the wide cells count at pi_1 = 0 only
    K y0 = S.one ^ mul(sum_a(var), round_constant(var, g.G)), gv[256];
    for (int i = 0; i < g.W; i++) { gates(wide[c][i], gv); y0 ^= dot(gv, S.wide[i], GATES); if (i < fw[c].tied) y0 ^= mul(var.row[i], tie_sum(wide[c][i]->p, 16)); }
    R[0] ^= y0; { K l0[128] = {}; l0[0] = y0; extend(l0, 64, 128); for (int y = 64; y < 128; y++) R[y] ^= l0[y]; }
    extend(R, 128, 320);
    for (int y = 0; y < 256; y++) J[y] = y < 64 ? K0 : hs(join + y); extend(J, 256, 320); K kappa = round_constant(var, g.G); for (int y = 0; y < 320; y++) J[y] ^= kappa;
    memcpy(A, var.a, 1024); extend(A, 64, 320); for (int y = 0; y < 320; y += 64) { aos2kv(J + y, &t); KV b; aos2kv(A + y, &b); km(&t, &b, &u); kv2aos(&u, J + y); }
    for (int k = 0; k < 4; k++) { for (int y = 0; y < 128; y++) D[k][y] = hs(acc + 128 * k + y); extend(D[k], 128, 320); }
    for (int y = 0; y < 320; y++) { J[y] ^= R[y]; if (y < 256) J[y] ^= D[y >> 6][y]; else for (int k = 0; k < 4; k++) { u16 l = 1; for (int i = 0; i < 4; i++) if (i != k) l = b16(l, b16(WB[4 ^ i], binv(WB[k ^ i]))); J[y] ^= kb16(D[k][y], l); } }
    interpolate(J, 320); memcpy(P, J, 16 * 316);
    // P': the word times a'
    KV part[PARTS]; memset((void*)part, 0, sizeof part); for (int j = 0; j < g.G; j++) { static KV e[13]; SE se[13];
      for (int l = 0; l < 25; l++) { V b[8], *p = row(g0 + 4 * j, l); UN for (int o = 0; o < 8; o++) b[o] = t8(p[o]); tq8(b, e[l >> 1].p + 8 * (l & 1)); }
      u64 s = 0; for (int o = 0; o < 8; o++) s |= (u64)((u8*)(row(g0 + 4 * j, 25) + o))[20] << 8 * o; e[12].p[8] = bits_to_bytes(s);
      for (int p = 0; p < PARTS; p++) { for (int k = 0; k < 13; k++) sex(x.pack(p, j, k), se + k); dots(e->p, 16, se, 1, 13, t.p); ka(part + p, &t); } }
    from_kv(part, 64 * PARTS, a); evaluation([&](int i, int p) { return dot(x.a[i], a + 64 * p, 64); }, n->slot[c].omega);
    for (int p = 0; p < PARTS; p++) interpolate(a + 64 * p, 64); memcpy(P + 316, a, 1024 * PARTS);
  }

  // ------------------------------------------------------------ round 4: P_2
  KQ* at(int c, int y) { return y < 128 ? folded + ((long)c * 128 + y) * LANES : far + (long)y * LANES; }
  void round4(int c, K* P) { auto& T = *Tp; auto& g = T.grid; Table& S = table[c]; const Variables& var = x.v; int m = T.side, d4 = 4 * m - 3, d3 = 3 * m - 2, d2 = 2 * m - 1, N = T.n2, g0 = c * g.bit_groups();
    SE la[64]; for (int i = 0; i < 64; i++) sex(n->LA[i], la + i); K l0 = n->LA[0], wa = dot(var.a, n->LA, 64), a[64]; KV t, u;
    // the gate weights at (xi1, y) for y in Pi_2
    GateValues* A = weight[c]; memset((void*)A, 0, sizeof(GateValues) * m); static K small[128][64]; memset(small, 0, sizeof small);
    KV jm[3]; K js[3][8]; for (int i = 0; i < 3; i++) { for (int z = 0; z < 64; z++) a[z] = var.c[C_JOIN + 13 * i + (z >> 3)]; aos2kv(a, &t); km(&t, &BETA16, jm + i);
      for (int k = 0; k < 4; k++) js[i][k] = mul(var.c[C_JOIN + 13 * i + 8], beta(16 * k)), js[i][4 + k] = var.c[C_JOIN + 13 * i + 9 + k]; }
    static KV gather[64];
    for (int j = 0; j < g.G; j++) { K wj = mul(wa, var.b[j]);
      if (S.used[2 * j]) dots(S.main[128 * j].p, 17, la, 1, 64, A[4 * j].bk.p); if (S.used[2 * j + 1]) dots(S.main[128 * j + 64].p, 17, la, 1, 64, A[4 * j + 3].fw.p);
      for (int i = 0; i < 3; i++) { kms(jm + i, wj, &A[4 * j + i].fw); A[4 * j + i + 1].bk = A[4 * j + i].fw; for (int k = 0; k < 8; k++) small[4 * j + i][S_FW + k] = small[4 * j + i + 1][S_BK + k] = mul(js[i][k], wj); }
      if (j % 6 == 5 || j == g.G - 1) { int j0 = j - j % 6;           // ten small weights a call, six groups at a time; then the selectors
        for (int i = 0; i < 64; i++) { K b[64] = {}; for (int k = j0; k <= j; k++) memcpy(b + 10 * (k - j0), S.extra[64 * k + i], 128), memcpy(b + 10 * (k - j0) + 8, S.capacity[64 * k + i], 32); memcpy(b + 60, S.selector[i], 64); aos2kv(b, gather + i); }
        dots(gather->p, 16, la, 1, 64, t.p); kv2aos(&t, a);
        for (int k = j0; k <= j; k++) for (int e = 0; e < 2; e++) { K* o = small[4 * k + 3 * e] + (e ? S_FW : S_BK); for (int i = 0; i < 4; i++) o[i] = a[10 * (k - j0) + 4 * e + i], o[4 + i] = mul(a[10 * (k - j0) + 8 + e], var.c[C_CAPACITY + i]); }
        if (j == g.G - 1) memcpy(small[4 * j] + S_SELECT, a + 60, 64); } }
    small[0][S_ONE] = mul(l0, S.one ^ mul(sum_a(var), round_constant(var, g.G)));
    for (int y = 0; y < 4 * g.G; y++) aos2kv(small[y], &A[y].small);
    bool products = false; for (int w = 0; w < g.W; w++) { GateValues s, &o = A[g.wide_cell(w)]; from_list(S.wide[w], s); kms(&s.bk, l0, &o.bk); kms(&s.fw, l0, &o.fw); kms(&s.small, l0, &o.small); kms(&s.product, l0, &o.product);
      for (int i = 0; i < 46; i++) products |= !is0(S.wide[w][G_PRODUCT + i]); }
    // the rows at (xi1, y), for d4 points y
    alignas(64) u64 M[16][8]; aos2kv(n->LA, &t); for (int p = 0; p < 16; p++) VS(M[p], LinearMap::matrices(t.p[p]));
    for (int l = 0; l < LANES; l++) for (int p = 0; p < 16; p += 2) { V c0[512], e[256], k[16]; UN for (int o = 0; o < 8; o++) k[o] = _mm512_set1_epi64(M[p][o]), k[8 + o] = _mm512_set1_epi64(M[p + 1][o]);
      const V* s = row(g0, l); for (int y = 0; y < g.bit_groups(); y++, s += 208) { V i = ZV, j = ZV; UN for (int o = 0; o < 8; o += 2) i = vx3(i, GA(s[o], k[o]), GA(s[o + 1], k[o + 1])), j = vx3(j, GA(s[o], k[8 + o]), GA(s[o + 1], k[9 + o])); c0[2 * y] = i; c0[2 * y + 1] = j; }
      for (int w = 0; w < g.W; w++) c0[2 * g.wide_cell(w)] = wide[c][w][l].p[p], c0[2 * g.wide_cell(w) + 1] = wide[c][w][l].p[p + 1];
      for (int y = 0; y < m; y++) { V* o = at(c, y)[l].p + p; _mm512_stream_si512(o, c0[2 * y]); _mm512_stream_si512(o + 1, c0[2 * y + 1]); }
      interpolate(c0, m);
      for (int b = 0; b < d4; b += 128) { coset128(c0, m, b, e); for (int y = std::max(b, m), end = std::min(d4, b + 128); y < end; y++) { V* o = at(c, y)[l].p + p; _mm512_stream_si512(o, e[2 * (y - b)]); _mm512_stream_si512(o + 1, e[2 * (y - b) + 1]); } } }
    _mm_sfence();
    // gates at those points, extended to N points, against the weights
    static KQ s[3][640], w[3][640]; static K E[640], lin[640], pr[2][640];
    for (int y = 0; y < d4; y++) { KQ* r = at(c, y); KV* sm_ = (KV*)(s[2] + y); k0(sm_); AHEAD = (const char*)at(c, y + 1); forward_wide(r, (KV*)(s[1] + y), sm_);
      if (y < d3) { k0(&u); back_wide(r, (KV*)(s[0] + y), &u); *(KV*)(w[2] + y) = u; } }
    AHEAD = 0; extend_kv(s[0], d3, N); extend_kv(w[2], d3, d4);
    for (int y = 0; y < d4; y++) { KV* sm_ = (KV*)(s[2] + y); ka(sm_, (KV*)(w[2] + y)); select_wide((KV*)(s[0] + y), kget((KV*)(at(c, y) + 25), 20), sm_); kset(sm_, S_ONE, K1); }
    extend_kv(s[1], d4, N); extend_kv(s[2], d4, N);
    for (int y = 0; y < m; y++) *(KV*)(w[0] + y) = A[y].bk, *(KV*)(w[1] + y) = A[y].fw, *(KV*)(w[2] + y) = A[y].small;
    for (int i = 0; i < 3; i++) extend_kv(w[i], m, N);
    for (int y = 0; y < N; y++) { km((KV*)(s[0] + y), (KV*)(w[0] + y), &t); kma((KV*)(s[1] + y), (KV*)(w[1] + y), &t); kma((KV*)(s[2] + y), (KV*)(w[2] + y), &t); E[y] = hs(&t); }
    // terms of lower degree. Linear forms of the row, one a lane: 13 packs, 4 round bits, ties, bit rows
    KV fold[16], conj[2]; FixedWeights::fold_conjugates(n->LA, conj); int lane_of[16], cell_of[16], nf = 0;
    for (auto* b : fw[c].bits) if (b->w < g.W) for (int h = 0; h < 2; h++) { assert(nf < 16); km(conj + h, &b->coef, fold + nf); lane_of[nf] = b->lane; cell_of[nf++] = 4 * g.G + 2 * b->w + h; }
    for (int y = 0; y < m; y++) { alignas(64) K f[64] = {}, k[64] = {}; KQ* r = at(c, y); KV pk[3];
      for (int p = 0; p < 16; p++) UN for (int h = 0; h < 3; h++) { V z[8]; UN for (int i = 0; i < 8; i++) z[i] = r[8 * h + i].p[p]; pk[h].p[p] = pack8(z); }
      for (int h = 0; h < 3; h++) { km(pk + h, &TAU16, &t); VS(f + 4 * h, h16(t.p)); }
      kv2aos((KV*)(r + 25), a); f[12] = kdot(BETA, (KV*)(r + 24), 1) ^ mul(a[20], beta(64)); memcpy(f + 13, a, 64);
      f[17] = tie_sum(r->p, 17); for (int i = 0; i < std::min(g.W, fw[c].tied); i++) if (y == g.wide_cell(i)) k[17] = mul(l0, var.row[i]);
      for (int i = 0; i < nf; i++) { f[19 + i] = kdot(fold + i, (KV*)(r + lane_of[i]), 1); if (y == cell_of[i]) k[19 + i] = K1; }
      if (y < 4 * g.G) { if (!(y & 3)) for (int i = 0; i < 13; i++) for (int p = 0; p < PARTS; p++) k[i] ^= mul(n->xi3[p], x.pack(p, y / 4, i)); K e0 = mul(mul(wa, var.b[y / 4]), var.c[C_ROUND + (y & 3)]); for (int i = 0; i < 4; i++) k[13 + i] = mul(e0, beta(i)); }
      aos2kv(f, (KV*)(s[0] + y)); aos2kv(k, (KV*)(w[0] + y)); }
    extend_kv(s[0], m, d2); extend_kv(w[0], m, d2); for (int y = 0; y < d2; y++) lin[y] = kdot((KV*)(s[0] + y), (KV*)(w[0] + y), 1);
    interpolate(lin, d2);
    if (products) { for (int i = 0; i < g.W; i++) { for (int y = 0; y < d2; y++) { km((KV*)at(c, y), (KV*)(at(c, y) + 1), &t); pr[0][y] = kdot(&t, &A[g.wide_cell(i)].product, 1); }
        extend(pr[0], d2, N); memset(pr[1], 0, 16 * m); pr[1][g.wide_cell(i)] = K1; extend(pr[1], m, N); for (int y = 0; y < N; y++) E[y] ^= mul(pr[0][y], pr[1][y]); } }
    interpolate(E, N); for (int y = 0; y < d2; y++) E[y] ^= lin[y]; memcpy(P, E, 16 * N);
  }

  // ------------------------------------------------------------ round 5 on
  void round5(int c, K* J) { auto& T = *Tp; int m = T.side; SE lb[128]; for (int y = 0; y < m; y++) sex(n->LB[y], lb + y);
    for (int l = 0; l < LANES; l++) dots(at(c, 0)[l].p, 17 * LANES, lb, 1, m, v[c][l].p);
    GateValues w; dots(weight[c][0].bk.p, 64, lb, 1, m, w.bk.p); dots(weight[c][0].fw.p, 64, lb, 1, m, w.fw.p); dots(weight[c][0].small.p, 64, lb, 1, m, w.small.p); dots(weight[c][0].product.p, 64, lb, 1, m, w.product.p);
    K *A = gamma[c], S[256] = {}; memset(A, 0, 4096); to_list(w, A); A[G_ZERO] = n->slot[c].mask; gates(v[c], S);
    if (T.eight()) { A[GATES + n->slot[c].child->kind->family] = K1; for (int i = 0; i < FAMILIES; i++) S[GATES + i] = kdot(v[c], n->fixed[i], LANES); }
    KV s[4], t; to_kv(S, 256, s); static u8 h[16][576]; memset(h, 0, sizeof h);
    for (int p = 0; p < T.m; p++) { SE e; sex(A[p], &e); for (int i = 0; 64 * i < T.m; i++) { kse(s + i, &e, &t); UN for (int k = 0; k < 16; k++) { u8* o = h[k] + T.m - 1 - p + 64 * i; VS(o, vx(VL(o), t.p[k])); } } }
    K o[448]; for (int i = 0; i < 7; i++) { for (int k = 0; k < 16; k++) t.p[k] = VL(h[k] + 64 * i); kv2aos(&t, o + 64 * i); } memcpy(J, o, 16 * (2 * T.m - 1));
  }
  void vector_at(K z, KV* o) { K l[4]; SE e[4]; lagrange(z, 4, l); for (int c = 0; c < 4; c++) sex(l[c], e + c); for (int i = 0; i < LANES; i++) dots(v[0][i].p, 16 * LANES, e, 1, 4, o[i].p); }
  // The opened columns again from the coefficients. All constants on the lanes but that of the lowest bit lie in GF(256)
  void open() { auto& T = *Tp; int nz = 64 * T.mu, lm = T.mu - 1; static BM X[32][128], odd[32]; static u64 hi[32][13], extra[32][16]; bool small = T.ell >> (7 + lm) <= 256;
    for (int q = 0; q < T.t; q++) { int p = n->pos[q]; u16 x[128]; x_basis_b(p, nz, x); for (int z = 0; z < nz; z++) X[q][z] = bm(x[z]);
      x_basis_b(p >> (6 + lm), 32, x); odd[q] = bm(x[1]); for (int i = 0; i < 13; i++) hi[q][i] = MM[x[2 * i] & 255];
      for (int d = 0; d < T.depth; d++) memcpy(&B->paths[64 * (q * T.depth + d)], level(d) + ((p >> d) ^ 1), 64); }
    for (int k = 0; k < T.vectors; k++) { int b = (k + T.nb) % T.vectors;
      for (int q = 0; q < T.t; q++) { V l = ZV, h = ZV;
        if (small) { V m[13], a[2][2] = {}; UN for (int i = 0; i < 13; i++) m[i] = _mm512_set1_epi64(hi[q][i]);
          for (int z = 0; z < nz; z++) { V s[2][2]; UN for (int e = 0; e < 2; e++) { const V* c = co(b, z, e); UN for (int o = 0; o < 2; o++) { V y = c[o]; UN for (int i = 1; i < 13; i += 2) y = vx3(y, GA(c[2 * i + o], m[i]), GA(c[2 * i + 2 + o], m[i + 1])); s[o][e] = y; } }
            UN for (int o = 0; o < 2; o++) bma(s[o][0], s[o][1], X[q][z], a[o][0], a[o][1]); }
          l = a[0][0]; h = a[0][1]; bma(a[1][0], a[1][1], odd[q], l, h); }
        else { u16 x[32]; x_basis_b(n->pos[q] >> 6, 32, x);      // one more bit lies outside
          for (int r = 0; r < 4; r++) { V a = ZV, e = ZV, m[7]; UN for (int i = 0; i < 7; i++) m[i] = _mm512_set1_epi64(MM[x[4 * i] & 255]);
            for (int z = 0; z < nz; z++) { V s[2]; UN for (int g = 0; g < 2; g++) { const V* c = co(b, z, g) + r; V y = c[0]; UN for (int i = 1; i < 6; i++) y = vx(y, GA(c[4 * i], m[i])); s[g] = r < 2 ? vx(y, GA(c[24], m[6])) : y; } bma(s[0], s[1], X[q][z], a, e); }
            bma(a, e, bm(x[r]), l, h); } }
        alignas(64) u8 o[136]; VS(o, permb2(l, ZIP_LO, h)); VS(o + 64, permb2(l, ZIP_HI, h));
        if (b == T.nb) memcpy(extra[q], o, 128); else { memcpy(o + 128, extra[q] + b, 8); memcpy(&B->columns[q * T.column.bytes + 136 * b], o, std::min(136, T.column.bytes - 136 * b)); } } }
  }

  // Merge. The record must name type and height; children are taken from held; port is the merge's anchor
  bool prove(const NodeType& T, NodeRecord& rec, NodeBody& body, const Held* held, const u8* port) {
    Tp = &T; n = &rec; B = &body; for (int c = 0; c < T.f; c++) rec.slot[c].live = true, rec.slot[c].child = held[c].record;
    if (!T.header(rec)) return false;
    for (int i = 0; i < T.rounds; i++) body.message[i].assign(T.message[i].shape.bytes, 0);
    body.columns.resize(T.t * T.column.bytes); body.paths.resize(64 * T.t * T.depth);
    State st = {}; bool ok = true; int lap = 0; double t0 = now();
    auto send = [&](int i) { if (lie) lie(i); absorb(st, T.message[i].shape, body.message[i].data()); memset(rec.digest[i], 0, 64); memcpy(rec.digest[i], st.lane, DIGEST); ok &= T.ask(rec, i, true); double t = now(); clock[lap++] = t - t0; t0 = t; };
    auto msg = [&](int i) { return (K*)body.message[i].data(); };
    witness(held); if (lie) lie(-1); coefficients(); commit(); memcpy(&body.message[0][64 * T.subroots], port, 64); send(0);
    T.psi(rec, mult); if (T.seed == 4) combine<4>(0, T.r + 1, (u16*)msg(1), T.ng); else combine<2>(0, T.r + 1, (u16*)msg(1), T.ng); send(1);
    T.round_two(rec, x); for (int l = 0; l < LANES; l++) sex(x.v.lane[l], lane_var + l); aos2kv(x.v.place, &place_var);
    for (int c = 0; c < T.f; c++) { table[c].run(&x.v, T.grid, *held[c].record); fw[c].clear(); held[c].record->kind->fixed(x.v, fw[c]); round3(c, msg(2) + T.at_p1(c)); } send(2);
    for (int c = 0; c < T.f; c++) round4(c, msg(3) + T.n2 * c); send(3);
    T.shared_weights(rec, x); T.fixed_weights(rec, x);
    for (int c = 0; c < T.f; c++) { round5(c, msg(4) + T.at_j(c)); if (!T.eight()) from_kv(v[c], ROW, msg(4) + T.at_v(c)); } send(4);
    KV p[4]; K pw[256], rev[256]; powers(rec.xi4, K1, 4, p); from_kv(p, 256, pw); for (int i = 0; i < T.m; i++) rev[i] = pw[T.m - 1 - i];
    for (int c = 0; c < T.f; c++) rec.slot[c].value = dot(gamma[c], rev, T.m);
    if (T.eight()) { static KV u[LANES]; K y[16]; for (int e = 0; e < 13; e++) vector_at(kfromb(WB[e]), u), y[e] = T.gate_sum(rec, u, pw); interpolate(y, 13); memcpy(msg(5), y, 208); send(5);
      vector_at(rec.xi5, u); from_kv(u, ROW, msg(6)); send(6); }
    T.psi_hat(rec, mult); combine<1>(4, 128 * T.mu, (u16*)msg(T.rounds - 1), T.nz); send(T.rounds - 1);
    open(); T.name_node(rec); clock[lap] = now() - t0; return ok;
  }
};
