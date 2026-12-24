// The prover of a node: one fold of two slots.
#pragma once
#include "fill.h"

struct SlotInput {  // one node, or four leaves; the fold sets a node's symbol and link
  NodeRecord* node = 0;
  const NodeBody* body = 0;
  LeafRecord* leaf[4] = {0, 0, 0, 0};
  const LeafBody* leaf_body[4] = {0, 0, 0, 0};
};
struct FoldStats {
  int retry[3] = {0, 0, 0}, inputs_bad = 0, self_check = 0;
  i64 norms[P];
};
// Test hooks: a cheating prover alters its columns or messages at these points.
struct FoldHooks {
  virtual void entries(KV*, K (*)[27], NodeBody&) {}
  virtual void columns(Columns&, NodeBody&) {}
  virtual bool fix_sum() { return false; }
  virtual bool grinds() { return true; }
};
static void hash_terms(const HashWeights& h, const Powers& p, i16* const* H, vector<Term>& T) {
  auto add = [&](const K* a, const K* b) { T.push_back({{a, 0}, {b, 0}, {0, 0}}); };
  K *at[32], *sum[32], *msg = zero_vector(), *words = zero_vector();
  for (int o = 0; o < 32; o++) at[o] = zero_vector(), sum[o] = zero_vector();
  for (int u = 0; u < NCALLS; u++) {
    K x = p.sg[u], w = h.use[u].word;
    for (int i = 0; i < 32; i++, x += x, w += w) {
      for (int o = 0; o < 32; o++) at[o][32 * u + (i + o) % 32] = x;
      msg[32 * u + i] = i < 16 ? w : w + h.use[u].count;
    }
  }
  vector<int> lanes[32];
  for (int n = CARRY_LANES; n < HL_.lanes; n++) lanes[HL_.offset[n]].push_back(n);
  alignas(32) static u64 w4[512][4];
  for (int n = 0; n < 512; n++) memcpy(w4[n], h.word[n].a, 24);
  for (int i = 0; i < 32 * NCALLS; i++) {
    i16 cell[512];
    for (int c = 0; c < 4; c++) memcpy(cell + D * c, H[c] + i * D, 2 * D);
    for (int o = 0; o < 32; o++) {
      __m256i s = _mm256_setzero_si256();
      for (int n : lanes[o])
        s = _mm256_add_epi64(
            s, _mm256_mullo_epi64(_mm256_load_si256((__m256i*)w4[n]), _mm256_set1_epi64x(cell[n])));
      sum[o][i] = K(fq(s[0]), fq(s[1]), fq(s[2]));
    }
    for (int k = 0; k < 16; k++)
      if (cell[MSG_LANE + k]) words[i] += p.xi[4 * k].s(fq(cell[MSG_LANE + k]));
  }
  for (int o = 0; o < 32; o++)
    if (!lanes[o].empty()) add(at[o], sum[o]);
  add(msg, words);
  for (int j = 0; j < CARRY_LANES + 8; j++) {
    int n = j < CARRY_LANES ? j : HL_.out_lane + j - CARRY_LANES, k = j - CARRY_LANES, off = HL_.offset[n];
    K *w = zero_vector(), *c = zero_vector();
    for (int u = 0; u < NCALLS; u++) {
      K x = k < 0 || u % 2 ? K() : h.link[k] * p.sg[u];
      for (int i = 0; i < 32; i++, x += x) {
        c[32 * u + i] = K(fq(H[n / D][(32 * u + i) * D + n % D]));
        if (k < 0) w[32 * u + i] = h.carry[32 * j + i] * p.sg[u];
        else if (u % 2 == 0) w[32 * u + (i + off) % 32] = x;
        else if (4 * k + i / 8 < DG) w[32 * u + (i + off) % 32] = h.use[u].out[4 * k + i / 8].s(1 << i % 8);
      }
    }
    add(w, c);
  }
}
// f += tau^6 ker(kappa) * (the bit and XOR tests), which vanish on H
static void bit_terms(const Powers& p, i16* const* col, const KV& Lk, K* f) {
  KV L648 = lagrange(p.c.nu, 648), L324 = lagrange(p.c.nu, 324), w2(L324);
  K* g = zero_vector();
  for (auto& x : L648) x *= p.sg[2];
  for (auto& x : w2) x *= p.c.sigma;
  for (int k = 0; k < 4; k++) bitq(col[bit_column(D * k)], &L648[D * k], g);
  static vector<int> a, b, c;
  if (a.empty())
    for (auto& t : HL_.tests) a.push_back(t.a), b.push_back(t.b), c.push_back(t.c);
  quadq(vector<const i16*>(col + 24, col + P), a, b, c, L324.data(), w2.data(), g);
  static FV x(8 * M);
  for (int i = 0; i < M; i++) memcpy(&x[8 * i], g[i].a, 24);
  ntt(x.data(), M, 8, -1);
  K sc = p.tau[eBIT].s(inv(sb(pw(GS, M), 1)));
  u64 s = 1, gi = inv(GS);
  for (int i = 0; i < M; i++, s = mu(s, gi)) g[i] = K(x[8 * i], x[8 * i + 1], x[8 * i + 2]).s(s) * sc;
  static K prod[3 * M];
  polysum({{{g, 1}, {Lk.data(), 0}, {0, 0}}}, prod);
  for (int i = 0; i < 2 * M; i++) f[i + M] += prod[i], f[i] -= prod[i];
}
// the first counter from n.ctr on whose work block vanishes, sixteen at a time
static void grind(NodeRecord& n) {
  u8 in[201];
  query3_input(n, in);
  u32 cv[8], m[16];
  {  // chaining value after the three full blocks
    u32 t[8];
    memcpy(cv, ORACLE_KEY, 32);
    for (int b = 0; b < 3; b++) {
      u32 v[16], w[16];
      memcpy(w, in + 64 * b, 64), memcpy(v, cv, 32), memcpy(v + 8, B3_IV, 16);
      v[12] = v[13] = 0, v[14] = 64, v[15] = 16 | (b == 0);
      for (int r = 0; r < 7; r++) {
        for (int g = 0; g < 8; g++) {
          u32 &a = v[B3_G[g][0]], &x = v[B3_G[g][1]], &c = v[B3_G[g][2]], &d = v[B3_G[g][3]];
          a += x + w[2 * g], d = ror32(d ^ a, 16), c += d, x = ror32(x ^ c, 12);
          a += x + w[2 * g + 1], d = ror32(d ^ a, 8), c += d, x = ror32(x ^ c, 7);
        }
        for (int i = 0; i < 16; i++) m[i] = w[B3_PERM[i]];
        memcpy(w, m, 64);
      }
      for (int i = 0; i < 8; i++) t[i] = v[i] ^ v[i + 8];
      memcpy(cv, t, 32);
    }
  }
  typedef u32 Vec __attribute__((vector_size(64)));
  auto rot = [](Vec x, int k) { return x >> k | x << (32 - k); };
  u32 first, head = in[196] | in[197] << 8;
  memcpy(&first, in + 192, 4);
  for (;; n.ctr += 16) {
    Vec v[16], w[16], t[16], ctr;
    for (int i = 0; i < 16; i++) ctr[i] = n.ctr + i, w[i] = Vec{} + 0;
    w[0] += first, w[1] = (ctr << 16) + head, w[2] = ctr >> 16 & 255;
    for (int i = 0; i < 8; i++) v[i] = Vec{} + cv[i];
    for (int i = 0; i < 4; i++) v[8 + i] = Vec{} + B3_IV[i];
    v[12] = v[13] = Vec{} + 0, v[14] = Vec{} + 9, v[15] = Vec{} + 26;
    for (int r = 0; r < 7; r++) {
      for (int g = 0; g < 8; g++) {
        Vec &a = v[B3_G[g][0]], &x = v[B3_G[g][1]], &c = v[B3_G[g][2]], &d = v[B3_G[g][3]];
        a += x + w[2 * g], d = rot(d ^ a, 16), c += d, x = rot(x ^ c, 12);
        a += x + w[2 * g + 1], d = rot(d ^ a, 8), c += d, x = rot(x ^ c, 7);
      }
      for (int i = 0; i < 16; i++) t[i] = w[B3_PERM[i]];
      for (int i = 0; i < 16; i++) w[i] = t[i];
    }
    Vec o = (v[0] ^ v[8]) & ((1 << WORK_BITS) - 1);
    for (int i = 0; i < 16; i++)
      if (!o[i]) {
        n.ctr += i;
        return;
      }
  }
}
// f = Phi, the polynomial of round 2
static void sum_polynomial(const NodeId& id, const Powers& p, const NodeBody& b, Columns& C, K* f) {
  fresh_vector(true);
  HashWeights hw;
  std::unique_ptr<Expand> ex[3];
  for (int z = 0; z < 2; z++)
    if (node_slot(id.shape, z))
      ex[z].reset(new Expand(p, NROW_N)), node_claims(*ex[z], p, id.child[z], hw.use + 16 * z);
    else if (!ex[2]) ex[2].reset(new Expand(p, NROW_L)), leaf_claims(*ex[2], p, hw.use + 16 * z);
    else std::copy(hw.use, hw.use + 16, hw.use + 16);
  hw.shift_slot(1, p.shift);
  hw.compute(p, lagrange(p.c.nu, 324).data());
  K base[NX];
  base[bXI] = p.c.xi, base[bXINV] = p.xinv;
  for (int k = 0; k < 8; k++) base[NBASE + k] = b.x(x_lane(k / 4), 3 * COPIED[k % 4]);
  Expand* exp_[3] = {ex[0].get(), ex[1].get(), ex[2].get()};
  Poly poly{false, id, p, exp_, &b, base, C.col, C.vals};
  Describe<Poly> desc(poly, id.shape);
  desc.run();
  vector<Term> T;
  poly.gather(desc.tot), poly.terms(T);
  hash_terms(hw, p, C.col + 24, T);
  polysum(T, f);
  bit_terms(p, C.col, (ex[0] ? ex[0] : ex[2])->kappa(), f);
}
static void fold_slots(SlotInput* in, NodeRecord& n, NodeBody& b, FoldStats& st, FoldHooks* hook = 0) {
  static Columns C;
  static NodeFill nf[2];
  static u64 t[P][KA * D];
  static FV cf(16 * M);
  static K X[8][27];
  static Col b0(N), z0(N), z1(N);
  KV I[2];
  n = NodeRecord();
  n.id.shape = (in[0].node != 0) + (in[1].node != 0);
  for (auto& v : b.cf) std::fill(v.begin(), v.end(), 0);
  std::fill(b.mc.begin(), b.mc.end(), 0);
  vector<int> first, second;
  for (int z = 0; z < 2; z++) {
    int j0 = 12 * z;
    if (NodeRecord* c = in[z].node) {
      n.id.child[z] = c->id.shape;
      node_slot_body(C, j0, *c, *in[z].body, nf[z]);
      node_link(*c, symbol(C.col + j0, c->a));
      memcpy(n.tag_in[4 * z], c->tag, TG);
      I[z] = c->I;
      write_node_copy(b.mc.data(), z, c->psi, c->cj);
      memcpy(b.seed[4 * z][0], c->chain[0], 32), memcpy(b.seed[4 * z][1], c->chain[2], 32);
    } else {
      leaf_slot_body(C, j0, in[z].leaf_body);
      for (int k = 0; k < 4; k++) {
        LeafRecord& r = *in[z].leaf[k];
        leaf_scalars(r, X[4 * z + k]);
        memcpy(n.tag_in[4 * z + k], r.tag, TG);
        write_leaf_copy(b.mc.data(), 4 * z + k, r.xs);
        memcpy(b.seed[4 * z + k], r.chain, 64);
        for (int l = 0; l < 4 * D; l++) b.a(x_lane(z, k), x_off(k, 1) + l) = fq(r.c[1][l]);
      }
    }
    for (int j = 0; j < 12; j++) (j < 8 ? first : second).push_back(j0 + j);
  }
  if (hook) hook->entries(I, X, b);
  commit(C.col, first, t);
  u32 zero[32] = {0};
  for (int z = 0; z < 2; z++) {
    int j0 = 12 * z;
    if (NodeRecord* c = in[z].node) {
      std::swap(c->I, I[z]);
      nf[z].nat.run(*c, *in[z].body, nf[z].cfT.data());
      std::swap(c->I, I[z]);
      st.inputs_bad |= nf[z].nat.bad | node_slot_bits(C, j0, *c, *in[z].body, t + j0 + MA, nf[z]);
      for (int x = 0; x < 3 * NX; x++) b.a(x_lane(z), x) = nf[z].nat.base[x / 3].a[x % 3];
      for (int k = 0; k < 8; k++) {
        if (k < 3) write_e_slack(C.col[j0 + B0], nES, k, nf[z].g[k].e);
        hash_pair(C.col + 24, 16 * z + 2 * k, k < 3 ? nf[z].g[k].e : zero);
      }
      node_slot_quotients(*c, *in[z].body, nf[z], cf.data());
      node_slot_wires(C, j0, I[z], nf[z].nat, cf.data());
    } else {
      for (int h = 0; h < 2; h++) {
        memset(C.col[j0 + B0 + h], 0, 2 * N);
        std::fill(cf.begin(), cf.end(), 0);
        for (int k = 2 * h; k < 2 * h + 2; k++) {
          st.inputs_bad |= leaf_slot_rest(C, z, k, *in[z].leaf[k], X[4 * z + k], *in[z].leaf_body[k],
                                          t[j0 + PG + k], cf.data())
                           << 16;
          for (int x = 0; x < 81; x++) b.a(x_lane(z, k), x_off(k, 0) + x) = X[4 * z + k][x / 3].a[x % 3];
        }
        coefs_to_values(cf.data(), C.vals[j0 + U0 + h]);
        digits16(C.vals[j0 + U0 + h], C.col[j0 + U0 + h]);
      }
    }
    auto put_g = [&](int k, const i16* w) {
      i64 g[D];
      acorr(w, g);
      for (int l = 0; l < D; l++) b.a((j0 + k) / 2, g_off(k) + l) = fq(g[l]);
    };
    if (in[z].node)
      for (int k = 0; k < 7; k++) put_g(k, C.col[j0 + k]);
    else {
      put_g(0, C.col[j0]), put_g(1, C.col[j0 + 1]);
      for (int k = 0; k < 4; k++) put_g(4 + k, C.col[j0 + PG + k]);
      for (int k = 0; k < 6; k++) {  // selections of rows
        const i16* src = C.col[j0 + (k < 2 ? ZX : Z2)];
        for (int i = 0; i < M; i++) {
          bool top = i >= ZX_BL ? (i - ZX_BL) % 78 >= 52 : i >= ZX_ERR && (i - ZX_ERR) % 33 >= 22;
          if (k < 2 ? top == k : i % 4 == k - 2) memcpy(&z0[i * D], src + i * D, 2 * D);
          else memset(&z0[i * D], 0, 2 * D);
        }
        put_g(k < 2 ? 2 + k : 6 + k, z0.data());
      }
    }
  }
  if (hook) hook->columns(C, b), second.insert(second.end(), first.begin(), first.end());
  for (int j = 24; j < P; j++) second.push_back(j);
  commit(C.col, second, t);
  for (int j = 0; j < P; j++)
    for (int k = 0; k < 1024; k++) b.a(j, k) = t[j][k];
  // round 1
  NodePages& pg = scratch_pages();
  vector<const i16*> all(C.col, C.col + P);
  Hat hat;
  hats(all, hat);
  i64 page_norm = 0;
  bool in_range = false, short_enough = true;
  const int max_tries = hook ? 8 : 200;  // fresh challenges for a range test, before the fold gives up
  for (int k = 0; k < 3; k++) pg.fill(b, k);
  pg.prehash(0, 3);
  for (int k = 0; k < 2; k++)
    while (!word_test_p(pg.p[k])) st.retry[0]++, b.a(k ? 16 : 12, 1024)++, pg.fill(b, k), pg.prehash(k, 1);
  for (int nonce = 1;; nonce++) {
    if (pg.digest(0, b0.data())) {
      memcpy(n.d[0], pg.g[0].d, DG);
      node_query1(n);
      static i64 v[P][D];
      pins(hat, n.psi[0], n.psi[16], v[0]);
      for (int j = 0; j < P; j++)
        for (int l = 0; l < D; l++) b.m3(j, 384 + l) = fq(v[j][l]);
      in_range = range_bits(n.id.shape, b, z0.data(), z1.data());
      if (!n.degenerate && (in_range || nonce > max_tries)) break;
    }
    st.retry[0]++;
    put_digits(nonce, &b.mc[NONCE_ROW * D]), pg.fill(b, 2), pg.prehash(2, 1);
  }
  // round 2
  Powers p(n.c, tau_count(n.id));
  static K f[3 * M];
  sum_polynomial(n.id, p, b, C, f);
  auto put_f = [&] {
    for (int a = 0; a < 9; a++)
      for (int k = 0; k < M; k++) b.cf[2][16 * k + a] = f[a / 3 * M + k].a[a % 3];
  };
  put_f();
  static Native self;
  static FV cfT(16 * M);
  if (hook && hook->fix_sum()) {  // a cheat makes f sum to C_0, so that only (V4) can fail
    n.r = K(3, 1), n.a = K(5, 1);
    Point x(p, n.r);
    own_values(n, p, x);
    self.run(n, b, cfT.data());
    f[0] -= self.constant.s(inv(M)), put_f();
  }
  for (;; st.retry[1]++, b.cf[2][9]++) {
    pg.fill(b, 3), pg.prehash(3, 1);
    if (!pg.digest(1, b0.data())) continue;
    memcpy(n.d[1], pg.g[1].d, DG);
    node_query2(n);
    if (!n.degenerate) break;
  }
  // round 3
  Point x(p, n.r);
  Halves Lnu(lagrange(p.c.nu, M));
  for (int j = 0; j < P; j++) {
    K y[D];
    yeval(C.col[j], x.L.data(), y);
    for (int l = 0; l < 3 * D; l++) b.m3(j, l) = y[l / 3].a[l % 3];
  }
  for (int z = 0; z < 2; z++)
    if (in[z].node) n.fp[4 * z] = fingerprint_node(n, p, x.L, Lnu, *in[z].node);
    else
      for (int k = 0; k < 4; k++) {
        K Xt[27];
        leaf_scalars(*in[z].leaf[k], Xt);
        n.fp[4 * z + k] = fingerprint_leaf(n, p, Lnu, k, *in[z].leaf[k], Xt);
      }
  for (;; st.retry[2]++, b.cf[3][14]++) {
    pg.fill(b, 4), pg.prehash(4, 1);
    if (pg.digest(2, b0.data())) break;
  }
  memcpy(n.d[2], pg.g[2].d, DG);
  for (int k = 0; k < 5; k++) {
    i64 s = norm2(pg.col[k]);
    page_norm += s, short_enough &= s <= S0;
  }
  for (int tries = 0;; n.ctr++, st.retry[2]++) {
    if (!hook || hook->grinds()) grind(n);
    node_query3(n);
    if (n.degenerate) continue;
    fold(all, n.ch, b.z.data());
    if (z_fits(b.z, z0.data(), z1.data(), page_norm)) break;
    if (++tries > max_tries) {
      short_enough = false;
      break;
    }
  }
  own_values(n, p, x);
  table_page(x.L, cfT.data());
  self.run(n, b, cfT.data());
  st.self_check |= self.bad | (in_range ? 0 : N_RANGE) | (short_enough ? 0 : N_NORM);
  for (int j = 0; j < P; j++) st.norms[j] = norm2(C.col[j]);
}
