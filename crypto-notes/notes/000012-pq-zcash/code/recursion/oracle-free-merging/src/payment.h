// payment.h: the three proofs of a payment, and the slot that holds them (Part 8 of the instance page).
#pragma once
#include "key_proof.h"
#include "ledger.h"
#include "sinks.h"
#include "spend_proof.h"

struct PaymentRecord : Record { LeafCoins leaf[3]; };          // the spend proof and two approval proofs
struct PaymentBody : Body { LeafBody leaf[3]; };
constexpr int PAYMENT_STUB = 3 * LEAF_ROUNDS * DIGEST;

struct Payment : Content {
  SpendProof spend; KeyProof key; Blake names{"oracle-free merging: G"};
  const RowSystem* sys[3]; LeafCalls at[3]; int first_gate[3], first_group[3];
  enum { O_COLUMN = 0 /* P3, 32 a proof */, O_SUM = 96 /* P6 */, O_TIE = 100 /* 4 an approval */, GROUPS = 128 };
  LinearMap root[16]; KV root_images[2][16];      // a^(1/2^i); its values on the beta_b

  static void words(const Bytes& x, u64* p) { Reader r{x.data(), x.data() + x.size()}; Tx::parse(r)->statement().public_words(p); }
  Payment() : spend(spend_relation(), words), sys{&spend, &key, &key}, at{{spend.s, 0}, {key.s, spend.s.calls()}, {key.s, spend.s.calls() + key.s.calls()}} {
    type = family = wide_rows = 1;
    for (int i = 0, g = 0, e = 0; i < 3; i++) { const RowShape& s = sys[i]->s; first_gate[i] = g; g += s.gates; first_group[i] = e; e += 2 * s.step + 1;
      for (int q = 0; q < s.t; q++) { layout.add(s.column()); for (int d = 0; d < s.depth(); d++) layout.add(true, true, pad_lane(T_LEAF_NODE)); }
      layout.add(s.top()); for (int m = 0; m < 3; m++) layout.add(s.message(m));
      for (int c = 0; c < LEAF_ROUNDS; c++) layout.add(true, false, 0);
      assert(layout.calls == at[i].end); }
    QUARTER = byte_vector([](int i) { return i / 4; }); MOD4 = byte_vector([](int i) { return i & 3; });
    port = {spend.s.top(), at[0].top}; port_symbol = 0; list_operands();
    for (int b = 0; b < 128; b++) { K x = beta(b); for (int i = 0; i < 128; i++, x = sq(x)) { if (i > 112 || !i) kset(&root_images[b / 64][(128 - i) & 15], b & 63, x); } }
    for (int i = 0; i < 16; i++) { KV x[2] = {root_images[0][i], root_images[1][i]}; root[i].set(x); }
  }
  int group(int i, int a, int p) const { return GROUPS + 16 * (first_group[i] + sys[i]->s.step * a + p); }       // a = 2: the last group

  // ---- wallet and validator
  // Derive: the record from the transaction and the stub. The verifier refuses a challenge that is not valid, so (V1) holds for every record
  bool derive(const Tx& tx, const u8* stub, PaymentRecord& r) const { r.kind = this; Word id = tx.txid(); Bytes b = {'p'};
    for (int i = 0; i < 3; i++) { LeafCoins& l = r.leaf[i]; if (i) l.x.assign(id.begin(), id.begin() + DIGEST); else l.x = tx.bytes();
      memcpy(l.d, stub + i * sizeof l.d, sizeof l.d); if (!sys[i]->derive(l)) return false;
      b.insert(b.end(), sys[i]->id.b, sys[i]->id.b + 32); b.insert(b.end(), l.link[3].b, l.link[3].b + 32); }
    r.name = names.head(b.data(), b.size()); return true; }
  size_t wire_size() const { return leaf_wire_size(spend.s, true) + 2 * leaf_wire_size(key.s, false); }
  Bytes wire(const PaymentRecord& r, const PaymentBody& b) const { Bytes o; for (int i = 0; i < 3; i++) { Bytes w = leaf_wire(r.leaf[i], b.leaf[i], !i); o.insert(o.end(), w.begin(), w.end()); } return o; }
  void unwire(const PaymentRecord& r, const u8* p, PaymentBody& b) const { for (int i = 0; i < 3; i++) leaf_unwire(r.leaf[i], p, i ? b.leaf[0].ports() + 64 * i : 0, b.leaf[i]), p += leaf_wire_size(sys[i]->s, !i); }
  // The host's proof and a device's proof. They write their part of the stub, and test their own work unless any is set
  bool prove_spend(const Tx& tx, const SpendWitness& w, const u8* seed, const u8* fresh, u8* stub, LeafBody& b, bool any = false) const {
    static thread_local RowProver p(spend); static thread_local LeafRecord r; Assignment a; u8 ports[3][64]; spend_assign(tx.statement(), w, a, ports);
    Rows rows(spend.s); spend.lay(rows, a); r.x = tx.bytes(); if (!p.prove(rows, ports[0], seed, fresh, r, b)) return false;
    memcpy(stub, r.d, sizeof r.d); memcpy(times, p.time, 64); tries = p.tries; return any || !leaf_check(r, b, 0); }
  bool prove_approval(const Approval& a, const u8* seed, const u8* fresh, u8* stub, LeafBody& b) const {
    static thread_local RowProver p(key); static thread_local LeafRecord r; u8 sk[128] = {}, rk[64]; memcpy(sk, a.secret.data(), 64); Rows rows(key.s); key.lay(rows, sk, a.alpha.data(), rk);
    r.x.assign(a.txid.begin(), a.txid.begin() + DIGEST); if (!p.prove(rows, rk, seed, fresh, r, b)) return false;
    memcpy(stub, r.d, sizeof r.d); return !leaf_check(r, b, 0); }
  static inline thread_local double times[8]; static inline thread_local u64 tries;      // of the last spend proof: by stage, the last being the grinding

  // What follows from the challenges is kept for the last few records
  struct Expanded { Head name; bool live = false, columns = false; LeafRecord leaf[3]; ColumnWeights weights[3]; };
  Expanded& expand(const Record& r, bool columns) const { static thread_local Expanded* kept = new Expanded[4]; static thread_local int next; Expanded* e = 0;
    for (int i = 0; i < 4; i++) if (kept[i].live && kept[i].name == r.name) e = kept + i;
    if (!e) { e = kept + next++ % 4; e->name = r.name; e->live = true; e->columns = false; for (int i = 0; i < 3; i++) (LeafCoins&)e->leaf[i] = ((const PaymentRecord&)r).leaf[i], sys[i]->expand(e->leaf[i]); }
    if (columns && !e->columns) { for (int i = 0; i < 3; i++) e->weights[i].compute(e->leaf[i]); e->columns = true; }
    return *e; }

  // ---- the slot
  int check(const Record& r, const Body& b_, State* in) const override { auto& b = (const PaymentBody&)b_; Expanded& e = expand(r, true); int bad = 0;
    for (int i = 0; i < 3; i++) { bad |= leaf_check(e.leaf[i], b.leaf[i], in ? in + at[i].column : 0, e.weights + i) << 8 * i; if (i && memcmp(b.leaf[i].ports(), b.leaf[0].ports() + 64 * i, 64)) bad |= BAD_TIE << 8 * i; }
    return bad; }
  void links(const Record& r, std::vector<Link>& l) const override {
    for (int i = 0; i < 3; i++) { const RowShape& s = sys[i]->s; const LeafCalls& c = at[i]; const int* pos = ((const PaymentRecord&)r).leaf[i].pos; int n = s.column().calls(), depth = s.depth();
      for (int q = 0; q < s.t; q++) for (int d = 0, from = c.column + q * c.per_column + n - 1; d <= depth; d++, from++) { int u = s.ports + (pos[q] >> depth);
        l.push_back(d < depth ? Link{short(from), short(from + 1), u8(pos[q] >> d & 1)} : Link{short(from), short(c.top + u / 2), u8(u & 1)}); }
      for (int k = 0; k < LEAF_ROUNDS; k++) { l.push_back({short((k < 3 ? c.message[k] : c.chain) - 1), short(c.chain + k), 1}); if (k) l.push_back({short(c.chain + k - 1), short(c.chain + k), 0}); } } }
  // The map a -> sum c_i a^(1/2^i)
  void root_sum(const K* c, LinearMap& m) const { SE e[16]; KV x[2]; for (int i = 0; i < 16; i++) sex(c[i], e + i); for (int h = 0; h < 2; h++) dots(root_images[h]->p, 16, e, 1, 16, x[h].p); m.set(x); }
  // h[i][4]: what the entry i of the groups (z_1, p) of the spend proof and z_1 of the approval proofs adds to the entry i of their last group
  void gamma_factors(const LeafRecord* r, K (*h)[4]) const { K g[64] = {}, x[64], d[64] = {};
    for (int i = 0; i < 3; i++) { int o = i ? 16 + 16 * i : 0; for (int c : sys[i]->read) g[o + c] = r[i].gamma_c[c], d[o + c] = kfromb(sys[i]->dual[c & 15]); for (int j = o; j < 32 + 16 * i; j++) x[j] = r[i].xi; }
    KV a, t, u; aos2kv(g, &t); aos2kv(x, &u); km(&t, &u, &a); aos2kv(d, &u);
    for (int i = 0; i < 16; i++) { KV z; root[i].apply(&a, &t); k0(&z); mul_symbols(&t, u.p[0], u.p[1], &z); VS(h[i], h16(z.p)); } }
  void columns_folded(const LeafRecord&, int i, const RowSystem::Powers&, const K* lambda, const KV* packs, Fold&) const;
  // Weights on the symbols of a string, given as planes
  enum { STRIDE = 2304 + 192 };
  static void symbols(Sink& k, Fold* f, const Placed& s, const u8* planes) { int n = s.shape.calls(); static thread_local KV x[40]; SE e[40]; V at = _mm512_mullo_epi32(IOTA16, _mm512_set1_epi32(STRIDE)); KV t, u, acc;
    for (int b = 0; b < n; b++) { UN for (int p = 0; p < 16; p++) x[b].p[p] = VL(planes + p * STRIDE + 68 * b);
      if (f) { sex(f->mu[s.call + b], e + b); continue; }
      alignas(64) K g[4]; VS(g, permb(PB, _mm512_i32gather_epi32(at, planes + 68 * b + 64, 1))); k.block(s.call + b, x + b, b < n - 1 ? g : 0); }
    if (!f) return;
    dots(x->p, 16, e, 1, n, t.p); f->sum ^= kdot(&t, &f->pwv, 1); k0(&acc); KV mu; to_kv(f->mu + s.call, n - 1, &mu);
    for (int b = 0; b < n - 1; b += 16) { for (int p = 0; p < 16; p++) t.p[p] = _mm512_i32gather_epi32(_mm512_min_epi32(_mm512_mullo_epi32(IOTA16, _mm512_set1_epi32(68)), _mm512_set1_epi32(68 * (n - 2 - b))), planes + p * STRIDE + 68 * b + 64, 1);
      kperm(&mu, ~0ULL, _mm512_add_epi8(QUARTER, _mm512_set1_epi8(b)), &u); kma(&t, &u, &acc); }
    to_kv(f->pw + 64, 4, &t); kperm(&t, ~0ULL, MOD4, &u); f->sum ^= kdot(&acc, &u, 1); }
  static inline V QUARTER, MOD4;
  void weigh(const Record& rec, Sink& k) const override { Fold* fold = dynamic_cast<Fold*>(&k); Expanded& e = expand(rec, !fold); const Variables& v = *k.var; K gate[GATES] = {};
    static thread_local K w[2304 + 64], om_[768]; static thread_local u8 planes[16 * STRIDE]; u8 half[128] = {};
    // Sink::fix on whole vectors: symbols lo .. hi - 1 of a block (0) or output (1) are those of the 128 bytes given
    KV packs[2]; for (int o = 0; o < 2; o++) { K g[64]; for (int j = 0; j < 64; j++) g[j] = v.c[(o ? C_OUT : C_BLOCK) + j / 8]; KV x; aos2kv(g, &x); km(&x, &BETA16, packs + o); }
    KV ones = {}, place; K h[16][4], ties[192]; gamma_factors(e.leaf, h); to_kv(v.place, 64, &place); for (int l = 0; l < 3; l++) { KV x; kms(&place, mul(v.row[0], v.lane[2 + l]), &x); kv2aos(&x, ties + 64 * l); }
    auto fix = [&](int call, int o, int lo, int hi, const u8* bytes) { KV x; kms(packs + o, v.at(call), &x); kmask(&x, (hi > 63 ? ~0ULL : (1ULL << hi) - 1) >> lo << lo, &x);
      if (o) k.output(call, &x); else k.block(call, &x, 0);
      if (bytes) { V l, h; split_symbols(bytes, l, h); mul_symbols(&x, l, h, &ones); } };
    auto tail_of = [&](const Placed& p) { int n = p.shape.calls(), used = p.shape.bytes - p.shape.per_block() * (n - 1); assert(used >= 0); if (used < 128) fix(p.call + n - 1, 0, used / 2, 64, 0); };
    for (int i = 0; i < 3; i++) { const LeafRecord& r = e.leaf[i]; const RowSystem& y = *sys[i]; const RowShape& s = y.s; const LeafCalls& c = at[i]; const K* lambda = v.other + O_COLUMN + 32 * i; K sum = v.other[O_SUM + i];
      Placed top{s.top(), c.top}, m[3]; for (int j = 0; j < 3; j++) m[j] = {s.message(j), c.message[j]}, tail_of(m[j]);
      tail_of(top); memcpy(half + 32, y.id.b, 32); fix(c.chain, 0, 16, 32, half);
      for (int j = 0; j < LEAF_ROUNDS; j++) { memcpy(half, r.d[j], DIGEST); fix(c.chain + j, 1, 0, DIGEST / 2, half); K x[4] = {}; x[3] = mul(v.at(c.chain + j), v.c[C_PAD]); k.block(c.chain + j, 0, x); k.constant(kb16(x[3], chain_lane(0) >> 48)); }
      // P3
      int len = std::max(s.g_len(), s.z_len()), nv = (len + 63) / 64; KV om[12] = {}, t, u; static thread_local RowSystem::Powers xs; y.opened_powers(r, xs);
      for (int q = 0; q < s.t; q++) { const V (*pw)[2] = xs.p[q]; kb(lambda[q], &t); for (int j = 0; j < nv; j++) mul_symbols(&t, pw[j][0], pw[j][1], om + j);
        if (fold) continue;
        Placed col{s.column(), c.column + q * c.per_column}; int p = (s.symbols() - 1) % 68; u8 tail[128] = {}; tail[2 * p] = r.pos[q]; tail[2 * p + 1] = r.pos[q] >> 8;
        fix(col.call + col.shape.calls() - 1, 0, p, 64, tail); k.elements(col, SALT_SYMBOLS + s.rows, 4, 1, lambda + q);
        SE l; sex(lambda[q], &l); const ColumnWeights& cw = e.weights[i]; for (int p = 0; p < 16; p++) memset(planes + p * STRIDE, 0, SALT_SYMBOLS), VS(planes + p * STRIDE + SALT_SYMBOLS + 64 * cw.per, ZV);
        for (int j = 0; j < cw.per; j++) { kse(cw.w + cw.per * q + j, &l, &u); UN for (int p = 0; p < 16; p++) VS(planes + p * STRIDE + SALT_SYMBOLS + 64 * j, u.p[p]); }
        symbols(k, 0, col, planes); }
      if (fold) columns_folded(r, i, xs, lambda, packs, *fold);
      from_kv(om, len, om_); k.elements(m[0], 0, 4, s.g_len(), om_);
      // P6, and P4 on z_1, z_2, z_3 and the ports
      y.p_weights(r, sum, w); k.elements(m[1], 0, 8, s.p_len(), w); k.constant(mul(sum, r.weights.pub));
      for (int g = 0; g < s.gates; g++) gate[G_PRODUCT + first_gate[i] + g] = mul(sum, r.kappa_g[g]);
      const K* last = ties + group(i, 2, 0) - GROUPS; int n = (s.z_len() / s.step + 63) / 64; KV pw[6], x[2][6]; LinearMap map;
      for (int a = 0; a < 3; a++) { if (a < 2) powers(r.theta[a], K1, n, pw);
        for (int p = 0; p < s.step; p++) { if (a == 2 && p < s.step - 1) { memset((void*)x[p], 0, sizeof x[p]); continue; }
          K tie[16]; for (int j = 0; j < 16; j++) tie[j] = a == 2 ? last[j] : ties[group(i, a, p) - GROUPS + j] ^ (a ? K0 : mul(last[j], h[j][i ? 1 + i : p]));
          root_sum(tie, map); for (int j = 0; j < n; j++) map.apply(pw + j, x[p] + j); }
        for (int j = 0; 64 * j < s.z_len(); j++) { if (a == 0) muly<16>(om + j, &t), om[j] = t; else if (a == 1) muly<4>(om + j, &t); else muly<8>(om + j, &t);      // times beta_64, beta_80, beta_96
          u64 live = s.z_len() - 64 * j >= 64 ? ~0ULL : (1ULL << (s.z_len() & 63)) - 1;
          UN for (int p = 0; p < 16; p++) VS(planes + p * STRIDE + a * s.z_len() + 64 * j, _mm512_maskz_mov_epi8(live, vx(t.p[p], s.step == 1 ? x[0][j].p[p] : permb2(x[0][j / 2].p[p], j & 1 ? ZIP_HI : ZIP_LO, x[1][j / 2].p[p])))); } }
      for (int p = 0; p < 16; p++) VS(planes + p * STRIDE + 3 * s.z_len(), ZV);
      symbols(k, fold, m[2], planes);
      for (auto& p : r.weights.ports) { int first = 32 * p.port + p.from / 16;
        if (is0(p.v)) { K z = mul(last[0], p.c); k.elements(top, first, 8, 1, &z); continue; }
        KV b[8], d; K g[64]; powers(p.v, p.c, (p.n + 63) / 64, b); for (int j = 0; j < 64; j++) g[j] = kfromb(DUAL[j & 15]); aos2kv(g, &d);
        for (int j = 0; 64 * j < p.n; j++) { map.apply(b + j, &t); k0(&u); mul_symbols(&t, d.p[0], d.p[1], &u); VS(g + 4 * j, h16(u.p)); }
        k.elements(top, first, 1, p.n / 16, g); }
      if (i) { const K* o = v.other + O_TIE + 4 * (i - 1); k.elements(top, 0, 8, 4, o); k.elements(port, 32 * i, 8, 4, o); } }      // P8: the port is blinded key i
    k.constant(hs(&ones)); k.wide_gates(0, gate);
  }
  // P5 and P6. In step k, each group of a lane takes its k-th operand: the tie of that entry, times the conjugates of e_u^*
  struct Operands { V entry, lo, hi; }; std::vector<Operands> operands[3];
  void list_operands() { std::vector<std::pair<int, u16>> of[12];
    for (int i = 0; i < 3; i++) for (int g = 0; g < sys[i]->s.gates; g++) for (int a = 0; a < 2; a++) { int comp = a ? sys[i]->gates[g].b : sys[i]->gates[g].a; of[(group(i, a, comp / 16) - GROUPS) / 16].push_back({64 * a + first_gate[i] + g, sys[i]->dual[comp & 15]}); }
    for (int l = 0; l < 3; l++) for (size_t k = 0;; k++) { alignas(64) u8 e[64] = {}; alignas(64) u16 d[64] = {}; bool any = false;
      for (int q = 0; q < 4; q++) if (k < of[4 * l + q].size()) { any = true; u16 x = of[4 * l + q][k].second; for (int j = 0; j < 16; j++, x = b16(x, x)) e[16 * q + j] = of[4 * l + q][k].first, d[16 * q + j] = x; }
      if (!any) break;
      Operands o; o.entry = VL(e); split_symbols(d, o.lo, o.hi); operands[l].push_back(o); } }
  void fixed(const Variables& v, FixedWeights& f) const override { f.tied = 2; KV place, t[2], x; to_kv(v.place, 64, &place); for (int h = 0; h < 2; h++) kms(&place, mul(v.row[0], v.lane[h]), t + h);
    K c[192] = {}; for (int i = 0; i < 3; i++) for (int j = 0; j < 16; j++) c[group(i, 2, 0) - GROUPS + j] = v.other[O_SUM + i];
    for (int l = 0; l < 3; l++) { KV* o = &f.on_bits(0, 2 + l)->coef; aos2kv(c + 64 * l, o);
      for (auto& e : operands[l]) { UN for (int p = 0; p < 16; p++) x.p[p] = permb2(t[0].p[p], e.entry, t[1].p[p]); mul_symbols(&x, e.lo, e.hi, o); } }
  }
  void wide(const Record& rec, const Body& b_, KV (*rows)[LANES]) const override { auto& b = (const PaymentBody&)b_; Expanded& e = expand(rec, false); K row[384] = {}, h[16][4]; gamma_factors(e.leaf, h);
    for (int i = 0; i < 3; i++) { const LeafRecord& r = e.leaf[i]; const RowSystem& y = *sys[i]; const RowShape& s = y.s; const u16* z = (const u16*)b.leaf[i].message[2].data(); K c[3][64] = {}, g[64];
      for (int a = 0; a < 3; a++) y.components(z + a * s.z_len(), r.theta[a > 0], c[a]);
      for (int j = 0; j < s.gates; j++) row[first_gate[i] + j] = c[0][y.gates[j].a], row[64 + first_gate[i] + j] = c[1][y.gates[j].b];
      KV d, x, t, u; for (int j = 0; j < 64; j++) g[j] = kfromb(y.basis[j & 15]); aos2kv(g, &d); K* last = row + group(i, 2, 0);
      for (int a = 0; a < 3; a++) { aos2kv(c[a], &x);
        for (int j = 0; j < 16; j++) { root[j].apply(&x, &t); k0(&u); mul_symbols(&t, d.p[0], d.p[1], &u); alignas(64) K q[4]; VS(q, h16(u.p));
          if (a == 2) last[j] ^= q[s.step - 1]; else for (int p = 0; p < s.step; p++) { row[group(i, a, p) + j] = q[p]; if (!a) last[j] ^= mul(h[j][i ? 1 + i : p], q[p]); } } }
      for (auto& p : r.weights.ports) { const u8* y0 = b.leaf[i].ports() + 64 * p.port + p.from / 8;
        if (is0(p.v)) { last[0] ^= mul(p.c, kload(y0)); continue; }
        K two[64] = {p.c, p.v}; aos2kv(two, &x);
        for (int j = 0; j < 16; j++) { root[j].apply(&x, &t); K c0 = kget(&t, 0), q = kget(&t, 1), in = K0, out = K0; for (int n = 16; n--;) in = mul(in, q) ^ kfromb(DUAL[n]);
          q = frob(q, 4); for (int n = p.n / 16; n--;) out = mul(out, q) ^ kfromb(y0[2 * n] | y0[2 * n + 1] << 8);
          last[j] ^= mul(c0, mul(in, out)); } } }
    memset((void*)rows[0], 0, LANES * sizeof(KV)); to_kv(row, 320, rows[0]);
  }
};
// o = sum_i s[i ss] v[i sv], for vectors v of symbols
NI void symbol_dots(const V* v, long sv, const SE* s, long ss, int n, KV* o) { V c[16] = {};
  for (; n; n--, v += sv, s += ss) { V l = v[0], h = v[1]; UN for (int i = 0; i < 8; i++) { const u64* m = s->m + 9 * (i >> 2) + 3 * (i >> 1 & 1) + (i & 1); c[2 * i] = vx3(c[2 * i], af(l, m[0]), af(h, m[32])); c[2 * i + 1] = vx3(c[2 * i + 1], af(l, m[32]), af(h, m[64])); } }
  memcpy(o->p, c, 1024); }
// The columns' share of a native value, without their weights one by one. Symbol 68 b + p of a column is row 68 b + p - 16
inline void Payment::columns_folded(const LeafRecord& r, int i, const RowSystem::Powers& xs, const K* lambda, const KV* packs, Fold& f) const {
  const RowSystem& y = *r.sys; const RowShape& s = y.s; const LeafCalls& c = at[i]; int n = s.column().calls(), last = SALT_SYMBOLS + s.rows - 68 * (n - 1);
  static thread_local RowSystem::Planes m; static thread_local SE e[512]; static thread_local KV x[32]; static thread_local K lm[512 + 64]; KV t, u, z; K g[3][64] = {};
  // lm[n q + b] = lambda_q mu[block b of column q]
  for (int j = 0, k = 0, q = 0, b = 0; j < n * s.t; j++) { g[0][k] = lambda[q]; g[1][k++] = f.mu[c.column + q * c.per_column + b]; if (++b == n) b = 0, q++;
    if (k == 64 || j == n * s.t - 1) aos2kv(g[0], &t), aos2kv(g[1], &u), km(&t, &u, &z), kv2aos(&z, lm + j + 1 - k), k = 0; }
  for (int j = 0; j < n * s.t; j++) sex(lm[j], e + j);
  // the mask U_0, the position and the tail
  K masks = K0; memset(g, 0, sizeof g); assert(last + 4 < 64);
  for (int q = 0; q < s.t; q++) { int call = c.column + q * c.per_column + n - 1; masks ^= lm[n * q + n - 1]; g[0][q] = f.rho[call]; g[1][q] = f.mu[call]; g[2][q] = kfromb(r.pos[q]); }
  K u0 = K0; for (int j = 0; j < 4; j++) u0 ^= mul(f.pw[last + j], beta(16 * j));
  kmask(packs, ~0ULL << (last + 4), &t); f.sum ^= mul(masks, u0) ^ mul(dot(g[0], g[1], s.t), kdot(&t, &f.pwv, 1)); f.one ^= mul(dot(g[0], g[2], s.t), kget(packs, last + 4));
  // z_1 .. z_3
  KV main = {}, extra = {}; V at68 = _mm512_mullo_epi32(IOTA16, _mm512_set1_epi32(68));
  for (int q = 0; q < s.t; q++) { y.multipliers(r, xs, q, m);
    for (int b = 0; b < n; b++) { UN for (int p = 0; p < 6; p++) x[b].p[p] = b ? VL(m[p / 2][p & 1] + 68 * b - SALT_SYMBOLS) : _mm512_maskz_permutexvar_epi8(~0ULL << SALT_SYMBOLS, ROT[SALT_SYMBOLS], VL(m[p / 2][p & 1])); x[b].p[6] = x[b].p[7] = ZV; }
    if (n > 2) { dots8(x->p, 16, e + n * q, n, t.p); ka(&main, &t); to_kv(lm + n * q, n - 1, &z);
      for (int b = 0; b < n - 1; b += 16) { V a[8] = {}; for (int p = 0; p < 6; p++) a[p] = _mm512_i32gather_epi32(_mm512_min_epi32(at68, _mm512_set1_epi32(68 * (n - 2 - b))), m[p / 2][p & 1] + 68 * b + 64 - SALT_SYMBOLS, 1);
        kperm(&z, ~0ULL, _mm512_add_epi8(QUARTER, _mm512_set1_epi8(b)), &t); mul<8>(t.p, a, u.p); mul<8>(t.p + 8, a, u.p + 8); ka(&extra, &u); } }
    else { for (int p = 0; p < 6; p++) x[2].p[p] = _mm512_maskz_loadu_epi8(15, m[p / 2][p & 1] + 64 - SALT_SYMBOLS); x[2].p[6] = x[2].p[7] = ZV;
      dots8(x->p, 16, e + 2 * q, 2, t.p); ka(&main, &t); dots8(x[2].p, 16, e + 2 * q, 1, t.p); ka(&extra, &t); } }
  to_kv(f.pw + 64, 4, &t); kperm(&t, ~0ULL, MOD4, &u); f.sum ^= mul(kdot(&main, &f.pwv, 1) ^ kdot(&extra, &u, 1), beta(64));
  // g: the sum over j of y_j (sum_b alpha_j^(68 b - 16) sum_q lm x_q^j) (sum_p pw_p alpha_j^p), with both ends of the rows cut
  static thread_local SE place[68]; static thread_local K placed; if (!eq(placed, f.pw[1])) { placed = f.pw[1]; for (int j = 0; j < 68; j++) sex(f.pw[j], place + j); }
  for (int h = 0; 64 * h <= s.r; h++) { static thread_local KV power[69]; KV a, yv, whole, head, end, sum; for (int j = 0; j < 64; j++) g[0][j] = k64(r.alpha[64 * h + j]), g[1][j] = k64(r.y[64 * h + j]);
    aos2kv(g[0], power + 1); aos2kv(g[1], &yv); kb(K1, power); for (int j = 2; j <= (n > 2 ? 68 : 52); j++) mul<8>(power[j / 2].p, power[j - j / 2].p, power[j].p);
    dots8(power->p, 16, place + SALT_SYMBOLS, 68 - SALT_SYMBOLS, head.p); dots8(power->p, 16, place, last, end.p);
    symbol_dots(xs.p[0][h], 24, e, n, s.t, &t); km(&t, &head, &sum);
    // Horner's rule over the blocks 1 .. n - 1
    symbol_dots(xs.p[0][h], 24, e + n - 1, n, s.t, &t); km(&t, &end, &a);
    if (n > 2) { dots8(power[last].p, 16, place + last, 68 - last, whole.p); ka(&whole, &end); k0(&z);
      for (int b = n - 2; b >= 1; b--) { symbol_dots(xs.p[0][h], 24, e + b, n, s.t, &t); mul<8>(z.p, power[68].p, u.p); mul<8>(z.p + 8, power[68].p, u.p + 8); ka(&t, &u); z = t; }
      V top[8], sqr[8], o[8]; memcpy(top, power[0].p, 512); memcpy(sqr, power[68].p, 512); for (int k = n - 2; k; k >>= 1) { if (k & 1) mul<8>(top, sqr, o), memcpy(top, o, 512); mul<8>(sqr, sqr, o); memcpy(sqr, o, 512); }
      mul<8>(a.p, top, u.p); mul<8>(a.p + 8, top, u.p + 8); km(&z, &whole, &a); ka(&a, &u); }
    mul<8>(a.p, power[52].p, u.p); mul<8>(a.p + 8, power[52].p, u.p + 8); ka(&sum, &u); f.sum ^= kdot(&sum, &yv, 1); }
}
