// row_check.h: the body of a row proof, its wire form and Check (Part 8 of the instance page).
#pragma once
#include "row_system.h"

struct LeafBody {
  u8 first[32]; u64 nonce[LEAF_ROUNDS];
  Bytes top, message[3], columns, siblings;       // top: ports, then the 2t subroots
  void size(const RowShape& s) { top.assign(s.top().bytes, 0); for (int i = 0; i < 3; i++) message[i].assign(s.message(i).bytes + 128, 0);
    columns.assign((size_t)s.t * s.column().bytes + 128, 0); siblings.assign(64 * s.steps(s.t), 0); }
  const u8* ports() const { return top.data(); }
};
// The calls of Check, in order: columns with their paths, the strings of rt_1 .. rt_4, the chain
struct LeafCalls {
  int per_column, column, top, message[3], chain, end, at[33];      // per_column: for equal strata
  LeafCalls(const RowShape& s, int first) { column = first; per_column = s.column().calls() + s.depth(); for (int q = 0; q <= s.t; q++) at[q] = first + q * s.column().calls() + s.steps(q);
    top = at[s.t]; int c = top + s.top().calls();
    for (int i = 0; i < 3; i++) message[i] = c, c += s.message(i).calls();
    chain = c; end = c + LEAF_ROUNDS; }
};
enum { BAD_PATH = 1, BAD_DIGEST = 2, BAD_G = 4, BAD_Z = 8, BAD_V0 = 16, BAD_FORM = 32, BAD_TIE = 64 };

// The weights of (V2) on the rows of the opened columns: g in planes 0-7, z_1 .. z_3 in planes 8-13
struct ColumnWeights {
  KV* w = 0; int per, room = 0; RowSystem::Powers* at = alloc<RowSystem::Powers>(1);
  ~ColumnWeights() { free(w); free(at); }
  void compute(const LeafRecord& r) {
    const RowSystem& y = *r.sys; const RowShape& s = y.s; per = (s.rows + 63) / 64; if (room < per * s.t) free(w), w = alloc<KV>(room = per * s.t);
    static thread_local V* c = alloc<V>(32 * 128 * 8); y.pin(r, c); static thread_local RowSystem::Planes m; y.opened_powers(r, *at);
    for (int q = 0; q < s.t; q++) { BM pw[128]; for (int j = 0; j <= s.r; j++) { const u8* p = (u8*)at->p[q][j >> 6] + (j & 63); pw[j] = bm(p[0] | p[64] << 8); }
      y.multipliers(r, *at, q, m);
      for (int v = 0; v < per; v++) { V a[8] = {}; const V* e = c + 8 * (s.r + 1) * v;
        for (int j = 0; j <= s.r; j++, e += 8) UN for (int i = 0; i < 8; i += 2) bma(e[i], e[i + 1], pw[j], a[i], a[i + 1]);
        KV& o = w[per * q + v]; u64 k = s.rows - 64 * v >= 64 ? ~0ULL : (1ULL << (s.rows & 63)) - 1;
        UN for (int i = 0; i < 8; i++) o.p[i] = _mm512_maskz_mov_epi8(k, a[i]);
        UN for (int i = 0; i < 6; i++) o.p[8 + i] = VL(m[i / 2][i & 1] + 64 * v);
        o.p[14] = o.p[15] = ZV; } }
  }
};

inline void chain_input(State& st, const u8* before, const u8* rt, u64 nonce) { st = {}; memcpy(st.lane, before, 64); memcpy(st.lane + 8, rt, 64); st.lane[16] = chain_lane(nonce); }

// The quadratic and gamma terms of (V0), from the components of z_1 and z_2
inline K gate_terms(const LeafRecord& r, const K* z1, const K* z2) { const RowSystem& y = *r.sys; K s = K0, g = K0;
  for (size_t i = 0; i < y.gates.size(); i++) s ^= mul(r.kappa_g[i], mul(z1[y.gates[i].a], z2[y.gates[i].b]));
  for (int c : y.read) g ^= mul(r.gamma_c[c], z1[c]);
  return s ^ mul(g, r.xi); }

// The hashes of the opened columns and their paths, eight at a time
inline void climb_columns(const LeafCoins& r, const LeafBody& b, State* in, V* roots) { const RowShape& s = r.sys->s; LeafCalls at(s, 0); StringShape col = s.column(); int n = col.calls();
  for (int q0 = 0, m; q0 < s.t; q0 += m) { int depth = s.depth(q0); V A[25] = {}; for (m = 1; m < 8 && q0 + m < s.t && s.depth(q0 + m) == depth;) m++;
    auto run = [&](int call) { if (!in) return kp8(A); alignas(64) u64 t[25][8]; memcpy(t, A, sizeof t); for (int u = 0; u < m; u++) for (int l = 0; l < 25; l++) in[at.at[q0 + u] + call].lane[l] = t[l][u]; kp8(A); };
    for (int k = 0; k < n; k++) { for (int u = 0; u < m; u++) { u64 w[17]; col.block(&b.columns[(size_t)(q0 + u) * col.bytes], k, w); for (int l = 0; l < 17; l++) A[l][u] ^= w[l]; } run(k); }
    for (int d = 0; d < depth; d++) { V t[8] = {}, w[8]; u8 side = 0;
      for (int u = 0; u < m; u++) t[u] = VL(&b.siblings[64 * (s.steps(q0 + u) + d)]), side |= (r.pos[q0 + u] >> d & 1) << u;
      tq8(t, w); for (int i = 0; i < 8; i++) { V h = A[i]; A[i] = _mm512_mask_blend_epi64(side, h, w[i]); A[8 + i] = _mm512_mask_blend_epi64(side, w[i], h); A[17 + i] = ZV; }
      A[16] = _mm512_set1_epi64(pad_lane(T_LEAF_NODE)); run(n + d); }
    tq8(A, roots + q0); }
}
// Check. Writes the inputs of its calls to in, if given. weights: those of this record, if already computed
inline int leaf_check(const LeafRecord& r, const LeafBody& b, State* in, const ColumnWeights* weights = 0) {
  const RowSystem& y = *r.sys; const RowShape& s = y.s; LeafCalls at(s, 0); StringShape col = s.column(); int bad = 0;
  static thread_local State scratch[1024]; if (!in) in = scratch;
  V roots[40]; climb_columns(r, b, in, roots);
  for (int q = 0; q < s.t; q++) { bad |= memcmp(roots + q, &b.top[64 * s.subroot(q, r.pos[q])], 64) ? BAD_PATH : 0;
    u16 p; memcpy(&p, &b.columns[(size_t)(q + 1) * col.bytes - 2], 2); bad |= p != r.pos[q] ? BAD_FORM : 0; }
  u8 c[64], rt[64]; memcpy(c, b.first, 32); memcpy(c + 32, y.id.b, 32);
  for (int i = 0; i < LEAF_ROUNDS; i++) { State st = {};
    if (i) absorb(st, s.message(i - 1), b.message[i - 1].data(), in + at.message[i - 1]); else absorb(st, s.top(), b.top.data(), in + at.top);
    memcpy(rt, st.lane, 64); bad |= b.nonce[i] >> 48 ? BAD_FORM : 0; chain_input(st, c, rt, b.nonce[i] & 0xffffffffffffULL); in[at.chain + i] = st; kp(st.lane); memcpy(c, st.lane, 64);
    bad |= memcmp(c, r.d[i], s.digest[i]) ? BAD_DIGEST : 0; }
  // (V2)
  static thread_local ColumnWeights own; if (!weights) own.compute(r), weights = &own;
  KV msg[12]; int len = std::max(s.g_len(), s.z_len()), nv = (len + 63) / 64; { K t[768]; const u16* z = (const u16*)b.message[2].data();
    for (int j = 0; j < len; j++) { u64 g = 0, h = 0; if (j < s.g_len()) memcpy(&g, &b.message[0][8 * j], 8); if (j < s.z_len()) for (int a = 0; a < 3; a++) h |= (u64)z[a * s.z_len() + j] << 16 * a; t[j] = _mm_set_epi64x(h, g); }
    to_kv(t, len, msg); }
  for (int q = 0; q < s.t; q++) { const u8* f = &b.columns[(size_t)q * col.bytes + 2 * SALT_SYMBOLS]; KV e; k0(&e); const V (*pw)[2] = weights->at->p[q];
    for (int v = 0; v < nv; v++) mul_symbols(msg + v, pw[v][0], pw[v][1], &e, 14);
    for (int v = 0; v < weights->per; v++) { V lo, hi; split_symbols(f + 128 * v, lo, hi); mul_symbols(weights->w + weights->per * q + v, lo, hi, &e, 14); }
    K d = hs(&e); u64 u0; memcpy(&u0, f + 2 * s.rows, 8); bad |= ((u64)d[0] != u0 ? BAD_G : 0) | (d[1] ? BAD_Z : 0); }
  // (V0)
  const u16* z = (const u16*)b.message[2].data(); K c1[32], c2[32], c3[32], w[512], rd = K0;
  y.components(z, r.theta[0], c1); y.components(z + s.z_len(), r.theta[1], c2); y.components(z + 2 * s.z_len(), r.theta[1], c3);
  for (int u = 0; u < 16; u++) if (TRACE[y.basis[u]]) rd ^= c3[16 * (s.step - 1) + u];
  y.p_weights(r, K1, w);
  if (!is0(dot(w, b.message[1].data(), s.p_len()) ^ r.weights.pub ^ RowSystem::port_terms(r.weights, b.ports()) ^ gate_terms(r, c1, c2) ^ rd)) bad |= BAD_V0;
  return bad;
}

// The wire form leaves out the positions, the subroots that the paths give and, if they are known, the ports
inline Bytes leaf_wire(const LeafCoins& r, const LeafBody& b, bool with_ports) {
  const RowShape& s = r.sys->s; Bytes o; auto put = [&](const void* p, size_t n) { o.insert(o.end(), (const u8*)p, (const u8*)p + n); };
  put(b.first, 32); for (u64 n : b.nonce) put(&n, 6); if (with_ports) put(b.top.data(), 64 * s.ports);
  for (int q = 0; q < s.t; q++) put(&b.top[64 * s.subroot(q, ~r.pos[q])], 64);
  for (int i = 0; i < 3; i++) put(b.message[i].data(), s.message(i).bytes);
  for (int q = 0; q < s.t; q++) put(&b.columns[(size_t)q * s.column().bytes], s.column().bytes - 2);
  put(b.siblings.data(), b.siblings.size()); return o;
}
inline size_t leaf_wire_size(const RowShape& s, bool with_ports) { return 56 + 64 * s.ports * with_ports + 64 * s.t + s.message(0).bytes + s.message(1).bytes + s.message(2).bytes + s.t * (s.column().bytes - 2) + 64 * s.steps(s.t); }
// p has leaf_wire_size bytes; ports: null if they are on the wire
inline void leaf_unwire(const LeafCoins& r, const u8* p, const u8* ports, LeafBody& b) {
  const RowShape& s = r.sys->s; b.size(s); auto get = [&](void* o, size_t n) { memcpy(o, p, n); p += n; }; StringShape col = s.column();
  get(b.first, 32); for (u64& n : b.nonce) n = 0, get(&n, 6); if (ports) memcpy(b.top.data(), ports, 64 * s.ports); else get(b.top.data(), 64 * s.ports);
  for (int q = 0; q < s.t; q++) get(&b.top[64 * s.subroot(q, ~r.pos[q])], 64);
  for (int i = 0; i < 3; i++) get(b.message[i].data(), s.message(i).bytes);
  for (int q = 0; q < s.t; q++) { u8* c = &b.columns[(size_t)q * col.bytes]; get(c, col.bytes - 2); u16 x = r.pos[q]; memcpy(c + col.bytes - 2, &x, 2); }
  get(b.siblings.data(), b.siblings.size());
  V roots[40]; climb_columns(r, b, 0, roots); for (int q = 0; q < s.t; q++) memcpy(&b.top[64 * s.subroot(q, r.pos[q])], roots + q, 64);
}
