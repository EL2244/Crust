// payment_test.cpp: the three proofs of a payment, planted faults, and the equations of its slot against Check.
#include "payments.h"
static std::mt19937_64 g(7); static K rk() { return _mm_set_epi64x(g(), g()); }
static int failures; static void expect(bool ok, const char* what) { if (!ok) failures++, printf("FAILED %s\n", what); if (!ok && getenv("STOP")) exit(1); }
// The weighted sum of all equations of the slot but E0, E1 and the predicate, on the calls and wide row given
static K equations(const Payment& y, const Record& r, const State* in, KV (*wide)[LANES], const Variables& v) {
  static Table t; static FixedWeights f; Grid grid{23, -1}; t.start(&v, &y.layout, grid.calls()); std::vector<Link> l; y.links(r, l); t.structure(grid, l); y.weigh(r, t); t.finish(); f.clear(); y.fixed(v, f);
  K s = t.one;
  for (int c = 0; c < y.layout.calls; c++) for (int side = 0; side < 2; side++) { State x = in[c]; if (side) kp(x.lane); const u16* p = (const u16*)x.lane;
    if (t.used[2 * (c >> 6) + side]) { KV e; k0(&e); V lo, hi; split_symbols(p, lo, hi); mul_symbols(t.at(c, side), lo, hi, &e); s ^= hs(&e); }
    for (int i = 0; i < 4; i++) s ^= kb16(t.extra[c][side][i], p[64 + i]) ^ mul(mul(t.capacity[c][side], v.c[C_CAPACITY + i]), kload(p + 68 + 8 * i)); }
  K row[64 * LANES]; from_kv(wide[0], 64 * LANES, row); static KV tie[LANES]; FixedWeights::ties(v, v.row[0], tie); if (f.tied) s ^= kdot(tie, wide[0], LANES);
  for (int i = 0; i < 46; i++) s ^= mul(t.wide[0][G_PRODUCT + i], mul(row[i], row[64 + i]));
  for (auto* b : f.bits) for (int j = 0; j < 128; j++) { KV w; b->weight(j, &w); for (int z = 0; z < 64; z++) if ((u64)row[64 * b->lane + z][j >> 6] >> (j & 63) & 1) s ^= kget(&w, z); }
  return s;
}
int main() { leaf_kernels_init(); gates_init(); static Payment y; Town town(4); static Variables v; for (K* p = (K*)&v; p < (K*)(&v + 1); p++) *p = rk();
  printf("spend proof: rows %d lanes %d slots %d calls %d; approval proof: rows %d calls %d; payment: calls %d, stubs %d bytes, bodies %zu bytes\n", y.spend.s.rows, y.spend.s.lanes, y.spend.s.slots, y.spend.s.calls(), y.key.s.rows, y.key.s.calls(), y.layout.calls, PAYMENT_STUB, y.wire_size());
  static Made m[2]; static State in[1536]; static KV wide[2][LANES];
  for (int two = 0; two < 2; two++) { Made& p = m[two]; town.plan(two, two, p); expect(town.prove(y, p), "honest payment"); fprintf(stderr, "spend %.1f ms approval %.1f ms:", p.spend_ms, p.approval_ms); for (double x : y.times) fprintf(stderr, " %.1f", x); fprintf(stderr, ", %.1f ns a try\n", y.times[7] * 1e6 / y.tries);
    Bytes w = y.wire(p.record, p.body); expect(w.size() == y.wire_size(), "size"); PaymentBody b; y.unwire(p.record, w.data(), b); expect(!y.check(p.record, b, in), "check after the wire");
    y.wide(p.record, b, wide); expect(is0(equations(y, p.record, in, wide, v)), "equations hold"); }
  // the fold against the table
  { static Fold f; static Table t; Grid grid{23, 1}; K la[64], lb[128], x = rk(); for (auto& e : la) e = rk(); for (auto& e : lb) e = rk(); f.prepare(&v, grid, la, lb, x, GATES); K a = f.run(m[1].record);
    t.run(&v, grid, m[1].record); K s = mul(t.one ^ f.common, mul(mul(la[0], lb[0]), f.tp[0])) ^ f.join ^ mul(dot(t.wide[0], f.tp, GATES), mul(la[0], lb[grid.wide_cell(0)]));
    for (int c = 0; c < grid.calls(); c++) for (int side = 0; side < 2; side++) { K e = mul(t.capacity[c][side], f.cap) ^ dot(t.extra[c][side], f.pw + 64, 4); if (t.used[2 * (c >> 6) + side]) e ^= kdot(t.at(c, side), &f.pwv, 1); s ^= mul(e, side ? f.out[c] : f.in[c]); }
    for (int i = 0; i < 64; i++) s ^= mul(dot(t.selector[i], f.tp + G_SELECT, 4), mul(la[i], lb[4 * 22])); expect(eq(a, s), "the fold is that of the table");
    for (int k = 0; k < 3; k++) { static PaymentRecord r; double t0 = now(); for (int i = 0; i < 100; i++) y.derive(m[1].tx, m[1].stub, r); double t1 = now(); for (int i = 0; i < 100; i++) r.name.b[0]++, y.expand(r, false); double t2 = now();
      for (int i = 0; i < 100; i++) f.run(r); double t3 = now(); for (int i = 0; i < 100; i++) r.name.b[0]++, y.check(r, m[1].body, in); double t4 = now(); for (int i = 0; i < 100; i++) t.run(&v, grid, r); double t5 = now();
      fprintf(stderr, "derive %.3f expand %.3f fold %.3f check %.3f table %.3f ms\n", (t1 - t0) / 100, (t2 - t1) / 100, (t3 - t2) / 100, (t4 - t3) / 100, (t5 - t4) / 100); } }
  // flipped bits in a body: Check refuses, and so do the equations on the calls that the altered body gives
  { Made& p = m[1]; Bytes w = y.wire(p.record, p.body); int refused = 0, broken = 0, n = 300;
    for (int i = 0; i < n; i++) { Bytes x = w; size_t at = i < 60 ? i * 5 : g() % x.size(); x[at] ^= 1 << g() % 8; PaymentBody b; y.unwire(p.record, x.data(), b); refused += !!y.check(p.record, b, in); y.wide(p.record, b, wide); broken += !is0(equations(y, p.record, in, wide, v)); }
    printf("flipped bits in the bodies: %d tried, %d refused by Check, %d by the equations\n", n, refused, broken); expect(refused == n && broken == n, "flips"); }
  // one message altered with all hashes and digests made to fit: only the tests on messages can refuse
  { Made& p = m[1]; int refused = 0, broken = 0, n = 0;
    for (int i = 0; i < 3; i++) for (int k = 0; k < 4; k++) for (int j = 0; j < 5; j++, n++) { PaymentBody b = p.body; static PaymentRecord r; r = p.record; LeafBody& l = b.leaf[i]; Bytes& s = k ? l.message[k - 1] : l.top; const RowShape& sh = y.sys[i]->s;
      s[g() % (k ? sh.message(k - 1).bytes : 64 * sh.ports)] ^= 1 << g() % 8; y.check(r, b, in); for (int q = 0; q < 4; q++) { State x = in[y.at[i].chain + q]; kp(x.lane); memcpy(r.leaf[i].d[q], x.lane, DIGEST); }
      r.name.b[1]++; r.name.b[2] = n; int e = y.check(r, b, in); refused += e && !(e & 0x030303); y.wide(r, b, wide); broken += !is0(equations(y, r, in, wide, v)); }
    printf("altered messages and ports under fitting digests: %d tried, %d refused by Check, %d by the equations\n", n, refused, broken); expect(refused == n && broken == n, "messages"); }
  // True runs of h on altered strings: one symbol of a block is altered, and the links, digests, body and wide row follow. The equations must hold
  // exactly if Check passes on the body so read and makes the same calls
  { Made& p = m[1]; static State base[1536], out[1536], again[1536]; y.check(p.record, p.body, base); std::vector<Link> links; y.links(p.record, links); int n = 0, kept = 0; std::set<int> alone;
    for (int c = 0; c < y.layout.calls; c++) out[c] = base[c], kp(out[c].lane);
    for (int c = y.layout.calls; c--;) if (y.layout.prev[c] >= 0) for (int l = 0; l < 25; l++) base[c].lane[l] ^= out[c - 1].lane[l];      // blocks
    auto alter = [&](int call, int symbol, u16 by) { static State block[1536]; static PaymentRecord r; r = p.record; PaymentBody b = p.body; std::vector<u8> fed(y.layout.calls);
      std::vector<std::vector<Link>> into(y.layout.calls); for (auto& l : links) into[l.to].push_back(l);
      for (int c = 0; c < y.layout.calls; c++) { block[c] = base[c]; for (auto& l : into[c]) memcpy(block[c].lane + 8 * l.half, out[l.from].lane, 64);
        if (c == call) ((u16*)block[c].lane)[symbol] ^= by;
        in[c] = block[c]; if (y.layout.prev[c] >= 0) for (int l = 0; l < 25; l++) in[c].lane[l] ^= out[c - 1].lane[l];
        out[c] = in[c]; kp(out[c].lane); }
      for (int i = 0; i < 3; i++) { const RowShape& s = y.sys[i]->s; const LeafCalls& a = y.at[i]; LeafBody& l = b.leaf[i];
        auto read = [&](const StringShape& f, int c, u8* o) { for (int k = 0, w = f.per_block(); k * w < f.bytes; k++) memcpy(o + k * w, block[c + k].lane, std::min(w, f.bytes - k * w)); };
        read(s.top(), a.top, l.top.data()); for (int k = 0; k < 3; k++) read(s.message(k), a.message[k], l.message[k].data());
        for (int q = 0; q < s.t; q++) { read(s.column(), a.at[q], &l.columns[q * s.column().bytes]);
          for (int d = 0; d < s.depth(); d++) memcpy(&l.siblings[64 * (s.steps(q) + d)], block[a.at[q] + s.column().calls() + d].lane + 8 * !(r.leaf[i].pos[q] >> d & 1), 64); }
        memcpy(l.first, block[a.chain].lane, 32); for (int k = 0; k < 4; k++) l.nonce[k] = low(block[a.chain + k].lane[16], 48), memcpy(r.leaf[i].d[k], out[a.chain + k].lane, DIGEST); }
      memcpy(r.name.b, &++n, 4); int e = y.check(r, b, again); bool same = !memcmp(in, again, y.layout.calls * sizeof(State)); y.wide(r, b, wide);
      expect(is0(equations(y, r, in, wide, v)) == (!e && same), "equations against Check"); kept += !e && same; if (same) alone.insert(e); return e; };
    for (int i = 0; i < 3; i++) { const RowShape& s = y.sys[i]->s; const LeafCalls& a = y.at[i]; int k = s.column().calls(), e = s.z_len();
      std::set<int> calls = {a.at[1], a.at[1] + k - 1, a.at[1] + k, a.at[2] - 1, a.top, a.top + 1, a.top + 2, a.chain, a.chain + 1, a.chain + 3};
      for (int j : {a.message[0], a.message[1], a.message[2], a.chain}) calls.insert(j - 1), calls.insert(j);
      for (int c : calls) for (int j = 0; j < 100; j += j < 68 ? 1 : 5) alter(c, j, 1 << g() % 16);
      // a component of z_1, z_2, z_3 that (V0) does not read
      for (int z = 0; z < 3; z++) expect(alter(a.message[2] + (z * e + 4) / 68, (z * e + 4) % 68, y.sys[i]->basis[i ? 1 : 15]) == BAD_Z << 8 * i, "z alone"); }
    printf("true runs on altered strings: %d tried, %d in free places pass, verdicts of Check on the same calls:", n, kept); for (int e : alone) printf(" %x", e); printf("\n"); }
  // tests on bodies in memory and on stubs
  { Made& p = m[1]; int refused = 0, n = 0; static PaymentRecord r;
    for (int i = 0; i < 3; i++) { const RowShape& s = y.sys[i]->s; auto body = [&](int flag, auto f) { PaymentBody b = p.body; f(b.leaf[i]); n++; refused += y.check(p.record, b, in) == flag << 8 * i; };
      body(BAD_PATH, [&](LeafBody& l) { l.siblings[70] ^= 1; }); body(BAD_FORM, [&](LeafBody& l) { l.nonce[2] |= 1ULL << 48; }); body(BAD_DIGEST, [&](LeafBody& l) { l.nonce[3] ^= 1; });
      // an honest prover that does not grind in round k
      if (i < 2) for (int k = 0; k < 4; k++) { static Made q; q = p; int& bits = const_cast<RowShape&>(s).grind[k], keep = bits; bits = 1; bool ok = town.prove(y, q) && !y.check(q.record, q.body, in); bits = keep;
        n++; refused += ok && !y.derive(q.tx, q.stub, r); }
      // challenges that are not valid
      static LeafCoins c; alignas(16) K a[16]; auto coins = [&](int round, bool valid, auto f) { for (K& x : a) x = rk(); c.tau = rk(); f(); n++; refused += y.sys[i]->take(c, round, (u8*)a) == valid; };
      coins(1, true, [&] {}); coins(1, false, [&] { a[0] = kfromb(g()); }); coins(1, true, [&] { a[0] = k64(1 << 16); }); coins(1, false, [&] { a[1] = K0; });
      coins(2, true, [&] {}); coins(2, false, [&] { a[0] ^= frob(a[0], 64); }); coins(2, false, [&] { a[0] = mul(inv(c.tau), a[0] ^ frob(a[0], 64)); });
      coins(3, i, [&] { ((u16*)a)[0] = 255; });
      // the query of the last round, written out
      const LeafCoins& l = p.record.leaf[i]; Bytes q(y.sys[i]->id.b, y.sys[i]->id.b + 32); auto put = [&](const void* x, size_t k) { q.insert(q.end(), (u8*)x, (u8*)x + k); q.resize((q.size() + 63) & ~63); };
      u32 size = l.x.size(); put(&size, 4); put(l.x.data(), size); for (int k = 0; k < 3; k++) put(l.d[k], DIGEST), put(l.link[k].b, 32);
      put(l.d[3], DIGEST); q.end()[-2] = 4; Sha256 h; h.fill(q.data(), q.size()); Head link; h.finish(link.b); n++; refused += link == l.link[3]; }
    // the name reads all three proofs
    for (int k = 0; k < 2; k++) { static Made q; q = p; u8 seed[32] = {9}; y.prove_approval(q.a[k], seed, seed, q.stub + PAYMENT_STUB / 3 * (1 + k), q.body.leaf[1 + k]); n++; refused += y.derive(q.tx, q.stub, r) && !(r.name == p.record.name); }
    { Tx t = p.tx; t.fee++; n++; refused += t.txid() == p.tx.txid() && !y.derive(t, p.stub, r); }      // the spend proof's queries read all of the transaction
    // points of the spend proof: degree 16, and no two conjugate
    std::vector<int> number(65536); for (int x = 0; x < 65536; x++) number[WB[x]] = x;
    for (int k = 0; k < 20000; k++) { int pos[16]; bool valid = true; for (int q = 0; q < 16; q++) pos[q] = 4096 * q + g() % 4096;
      if (k & 1) { u16 x = WB[pos[g() % 16]]; for (int j = g() % 15 + 1; j--;) x = b16(x, x); pos[number[x] / 4096] = number[x]; }
      for (int q = 0; q < 16; q++) { u16 x = WB[pos[q]]; for (int j = 1; j < 16; j++) { x = b16(x, x); for (int u = 0; u < 16; u++) valid &= x != WB[pos[u]]; } }
      expect(y.spend.valid_points(pos) == valid, "points"); }
    printf("paths, nonces, digests, grinding, challenges, queries and names: %d tried, %d as expected\n", n, refused); expect(refused == n, "single tests"); }
  // The spend proof on random bits that meet the gates: the error in (V0) is the weighted sum of the errors of all glue equations. Then one gate is broken
  { static RowProver prover(y.spend); static LeafRecord r; const Relation& rel = spend_relation(); const RowShape& s = y.spend.s; Assignment a; u8 ports[3][64], seed[32] = {}; LeafBody b;
    spend_assign(m[1].tx.statement(), m[1].w, a, ports); Assignment honest = a; r.x = m[1].tx.bytes(); u64 pub[SpendStatement::P_COUNT]; y.words(r.x, pub);
    for (auto& x : a.in) for (u64& l : x.lane) l = g();
    for (auto& c : a.spare) for (auto& w : c) { for (u64& x : w) x = g(); w[SPARE_PRODUCT] = w[SPARE_A] & w[SPARE_B]; }
    { Rows w(s); y.spend.lay(w, a); prover.prove(w, ports[0], seed, seed, r, b); }
    const u16* z = (const u16*)b.message[2].data(); K c[3][32], w[512], error = r.weights.pub ^ RowSystem::port_terms(r.weights, ports[0]), sum = K0;
    for (int i = 0; i < 3; i++) y.spend.components(z + i * s.z_len(), r.theta[i > 0], c[i]);
    for (int u = 0; u < 16; u++) if (TRACE[1 << u]) error ^= c[2][16 + u];
    y.spend.p_weights(r, K1, w); error ^= dot(w, b.message[1].data(), s.p_len());
    for (int i = 0; i < 26; i++) { const Gate& x = y.spend.gates[i]; error ^= mul(mul(kpow(r.kappa, i / 16 + 1), beta(i % 16)), mul(c[0][x.a], c[1][x.b])) ^ mul(mul(r.xi, kpow(r.gamma, i + 1)), c[0][y.spend.comp(i)]); }
    std::vector<State> out(a.in); for (auto& x : out) kp(x.lane);
    for (size_t e = 0; e < rel.glue.size(); e++) { Bits512 x = evaluate(rel.glue[e], a, out.data(), ports, pub); K t = K0; for (int i = 512; i--;) t = mul(t, r.v[4]) ^ (x.bit(i) ? K1 : K0);
      t = mul(t, r.v[0]); for (int i = 0; i < 4; i++) t = mul(t, kpow(r.v[i], e >> 3 * i & 7)); sum ^= t; }
    expect(eq(error, sum) && leaf_check(r, b, 0) == BAD_V0, "the weights of the glue");
    int refused = 0; for (int k = 0; k <= 26; k++) { Rows w(s); y.spend.lay(w, honest);      // a bit of the last call's output, or an unused product
      if (k < 25) w.at(y.spend.OUTPUT + 75, y.spend.comp(k))[3] ^= 1ULL << 63; else if (k == 25) w.at(s.lanes - 1, y.spend.comp(27))[3] ^= 1;
      prover.prove(w, ports[0], seed, seed, r, b); refused += !!leaf_check(r, b, 0); }
    printf("the error in (V0) is that of the glue; broken gates: 26 tried, %d refused\n", refused); expect(refused == 26, "gates (the last is a control, which passes)"); }
  // altered entries of the wide row, and altered inputs of calls
  { Made& p = m[0]; y.check(p.record, p.body, in); y.wide(p.record, p.body, wide); int broken = 0, n = 0;
    for (int e = 0; e < ROW; e += e < 320 ? 3 : 97, n++) { K old = kget(wide[0] + e / 64, e & 63); kset(wide[0] + e / 64, e & 63, old ^ beta(g() & 127)); broken += !is0(equations(y, p.record, in, wide, v)); kset(wide[0] + e / 64, e & 63, old); }
    for (int c = 0; c < y.layout.calls; c += 7, n++) { int b = g() % 1600; in[c].lane[b / 64] ^= 1ULL << (b & 63); broken += !is0(equations(y, p.record, in, wide, v)); in[c].lane[b / 64] ^= 1ULL << (b & 63); }
    printf("altered wide entries and inputs of calls: %d tried, %d refused by the equations\n", n, broken); expect(broken == n, "cells"); }
  // the honest prover on false witnesses and statements
  { int refused = 0, broken = 0, n = 0, e = 0; static Made p; auto tryit = [&](auto f) { p = m[1]; f(); n++; if (!town.prove(y, p, true)) return (void)(refused++, broken++);
      refused += !!(e = y.check(p.record, p.body, in));
      y.wide(p.record, p.body, wide); broken += !is0(equations(y, p.record, in, wide, v)); };
    tryit([&] { p.w.pos[0].v++; }); tryit([&] { p.tx.fee++; }); tryit([&] { p.tx.pair[0][0][3] ^= 1; }); tryit([&] { p.w.pos[1].path[17][9] ^= 4; }); tryit([&] { p.w.read[0].lo = p.w.read[0].hi; });
    tryit([&] { p.w.seat[1] = p.w.seat[0]; p.a[1] = p.a[0]; }); tryit([&] { p.a[1].secret[0] ^= 1; }); expect(e == BAD_TIE << 16, "tie alone"); tryit([&] { p.a[0].alpha[63] ^= 1; }); expect(e == BAD_TIE << 8, "tie alone"); tryit([&] { p.a[0].txid[0] ^= 1; }); tryit([&] {  });
    printf("false witnesses and statements: %d tried, %d refused by Check, %d by the equations\n", n - 1, refused, broken); expect(refused == n - 1 && broken == n - 1, "witnesses (the last is a control, which passes)"); }
  printf(failures ? "FAILED\n" : "all passed\n"); return failures;
}
