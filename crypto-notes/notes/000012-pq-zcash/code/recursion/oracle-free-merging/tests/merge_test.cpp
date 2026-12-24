// merge_test.cpp: merges, lifts and cuts of real payments, and planted faults in logs, bodies and witnesses
#include <utility>
#include "../src/block.h"
#include "payments.h"
static std::mt19937_64 g(11);
static int failures; static void expect(bool ok, const char* what) { if (ok) return; failures++; printf("FAILED %s\n", what); if (getenv("STOP")) exit(1); }
static Town* town; static NodeProver* P;
static Object upload(int i, int back) { static Made m; town->plan(i / 2, i & 1, m, back); expect(town->prove(*PAYMENT, m), "payment");
  Object o; o.anchor = town->chain.height() - back; o.top = std::make_shared<Occurrence>(); o.top->type = 1; o.top->tx = m.tx; memcpy(o.top->stub, m.stub, STUB);
  o.top->record = std::make_shared<PaymentRecord>(m.record); o.body = std::make_shared<PaymentBody>(m.body); return o; }
// What a stranger does on receipt: V on the bytes
static std::optional<Object> receive(const Bytes& log, const Bytes& body) { auto o = Object::derive(log); if (!o || o->check(body, town->chain)) return {}; return o; }
static Object pass(const Object& o) { auto x = receive(o.log(), o.body_wire()); expect(!!x, "an honest object is accepted"); return *x; }
static Object join(std::vector<const Object*> c, int f, u32 anchor) { auto o = merge(*P, town->chain, c, f, anchor); expect(!!o, "merge"); return pass(*o); }
// The weighted sum of all equations of a slot but E0, E1 and the predicate, on the calls and wide rows given
static K equations(const Record& r, const State* in, KV (*wide)[LANES], const Variables& v) {
  static Table t; static FixedWeights f; auto& y = *r.kind; Grid grid{28, -1}; t.start(&v, &y.layout, grid.calls()); std::vector<Link> l; y.links(r, l); t.structure(grid, l); y.weigh(r, t); t.finish(); f.clear(); y.fixed(v, f);
  K s = t.one, gv[256], row[64 * LANES]; static KV tie[LANES];
  for (int c = 0; c < y.layout.calls; c++) for (int side = 0; side < 2; side++) { State x = in[c]; if (side) kp(x.lane); const u16* p = (const u16*)x.lane;
    if (t.used[2 * (c >> 6) + side]) { KV e; k0(&e); V lo, hi; split_symbols(p, lo, hi); mul_symbols(t.at(c, side), lo, hi, &e); s ^= hs(&e); }
    for (int i = 0; i < 4; i++) s ^= kb16(t.extra[c][side][i], p[64 + i]) ^ mul(mul(t.capacity[c][side], v.c[C_CAPACITY + i]), kload(p + 68 + 8 * i)); }
  for (int w = 0; w < y.wide_rows; w++) gates(wide[w], gv), FixedWeights::ties(v, v.row[w], tie), s ^= dot(gv, t.wide[w], GATES) ^ kdot(tie, wide[w], LANES);
  for (auto* b : f.bits) { from_kv(wide[b->w], 64 * LANES, row); for (int j = 0; j < 128; j++) { KV w; b->weight(j, &w); for (int z = 0; z < 64; z++) if ((u64)row[64 * b->lane + z][j >> 6] >> (j & 63) & 1) s ^= kget(&w, z); } }
  return s;
}
int main() { system_init(); town = new Town(8); P = new NodeProver; u32 now_ = town->chain.height();
  for (int i = TWO_PAYMENTS; i <= FOUR; i++) { auto& T = *NODE[i]; int log = 2 + SIZED + DIGEST * T.rounds + 16 * PARTS * T.f; for (int k = 0; k < T.rounds; k++) log += T.nonce_bytes(k);
    printf("%s: Check %d calls, room %d, log %d bytes, body %zu bytes if all paths end apart, admits", T.name, T.layout.calls, T.grid.calls() - PHI_CALLS, log, T.body_bytes() - 64 * T.t); for (int j = 0; j <= FOUR; j++) if (T.admits >> j & 1) printf(" %d", j); puts(""); }
  std::vector<Object> p; for (int i = 0; i < 8; i++) p.push_back(pass(upload(i, i % 3 * 5)));
  printf("payment: log %zu bytes with its anchor, bodies %zu bytes\n", p[0].log().size(), p[0].body_wire().size());
  Object a = join({&p[0], &p[1]}, 2, now_), b = join({&p[2], &p[5]}, 2, now_ - 4), c = join({&a, &b}, 2, now_), d = join({&c, &p[3]}, 2, now_), e = join({&p[4]}, 1, now_ - 2), f = join({&p[6]}, 2, now_),
    h = join({&d, &e, &f, &p[7]}, 4, now_), k = join({&h, &c}, 2, now_), l = join({&h, &h, &k}, 4, now_);
  for (auto* o : {&a, &c, &d, &e, &f, &h, &k, &l}) { std::vector<const Tx*> t; o->top->payments(t); printf("%s: height %d, size %d, %zu payments, %d merges, log %zu bytes\n", NODE[o->top->type]->name, o->top->record->height, o->top->record->slots, t.size(), o->top->nodes(), o->log().size()); }
  expect(!merge(*P, town->chain, {&a, &b}, 2, now_ - 4), "no lift to an older anchor");
  // every cut of eight payments verifies under the same body, and merges again
  { int ok = 0; Bytes w = h.body_wire(); for (int m = 1; m < 256; m++) { auto x = h.cut([&](const Tx& t) { for (int i = 0; i < 8; i++) if (t.txid() == p[i].top->tx.txid()) return bool(m >> i & 1); return false; }); auto y = receive(x->log(), w); ok += y && y->top->record->name == h.top->record->name; }
    printf("cuts of a merge of eight payments: 255 tried, %d accepted\n", ok); expect(ok == 255, "cuts"); expect(!h.cut([](const Tx&) { return false; }), "an empty top");
    auto x = c.cut([&](const Tx& t) { return t.txid() == p[0].top->tx.txid(); }); size_t saved = a.log().size() - a.cut([&](const Tx& t) { return t.txid() == p[0].top->tx.txid(); })->log().size(), left = p[0].log().size() - 4 - saved;      // 4 bytes of anchor
    printf("cutting a payment saves %zu bytes and leaves %zu\n", saved, left); expect(left == 49 + 2 * SIZED, "bytes left by a cut");
    Object y = pass(*x), z = join({&y, &p[7]}, 2, now_); }
  // formats: one fault each
  { Bytes log = f.log(), w = f.body_wire(); int n = 0, refused = 0; auto no = [&](const Bytes& x, const Bytes& y) { n++; refused += !receive(x, y); }; auto with = [](Bytes x, size_t i, int m) { x[i] ^= m; return x; };
    for (int m : {4, 8, 64, 128}) no(with(log, 5 + SIZED, m), w);      // marks of slots that the type lacks
    { Bytes x = a.cut([&](const Tx& t) { return t.txid() == p[0].top->tx.txid(); })->log(); no(with(x, 5 + SIZED, 32), a.body_wire()); }      // dead and void
    for (int k : {-1, 1}) { Bytes x = log, y = w, u = p[0].body_wire(); x.resize(x.size() + k); y.resize(y.size() + k); u.resize(u.size() + k); no(x, w); no(log, y); no(p[0].log(), u); }
    for (u32 at : {now_ - 1, now_ + 1, ~0u}) { Bytes x = log; memcpy(x.data(), &at, 4); no(x, w); }
    for (int t : {0, 7, 255}) { Bytes x = log; x[4] = t; no(x, w); }
    { Bytes one = e.log(), x(one.begin(), one.begin() + 4); size_t k = one.size() - p[4].log().size(); for (int i = 0; i < 1000000; i++) x.insert(x.end(), one.begin() + 4, one.begin() + 4 + k); no(x, w); }      // a million levels
    printf("logs and bodies with one fault of format: %d tried, %d refused\n", n, refused); expect(n == refused, "formats"); }
  // flipped bits in cut logs
  for (auto* o : {&c, &h}) { auto x = o->cut([&](const Tx& t) { return t.txid() != p[1].top->tx.txid() && t.txid() != p[4].top->tx.txid(); }); Bytes log = x->log(), w = o->body_wire(); int n = 0, refused = 0;
    for (size_t i = 0; i < log.size(); i += 3, n++) { Bytes y = log; y[i] ^= 1 << g() % 8; refused += !receive(y, w); }
    printf("flipped bits in a log under %s: %d tried, %d refused\n", NODE[o->top->type]->name, n, refused); expect(n == refused, "log flips"); }
  // flipped bits in bodies
  for (auto* o : {&a, &c, &d, &e, &h}) { Bytes w = o->body_wire(); int n = 200, refused = 0; Object x = *o; for (int i = 0; i < n; i++) { Bytes y = w; y[g() % y.size()] ^= 1 << g() % 8; refused += !!x.check(y, town->chain); }
    printf("flipped bits in a body of %s: %d tried, %d refused\n", NODE[o->top->type]->name, n, refused); expect(n == refused, "body flips"); }
  // one message altered, the digest check masked and challenges kept: each of the checks (1) to (6) refuses
  for (auto* o : {&c, &e, &h}) { auto& T = *NODE[o->top->type]; int seen = 0, n = 0, refused = 0;
    for (int i = 0; i < T.rounds; i++) for (int j = 0; j < 12; j++, n++) { NodeBody y = (NodeBody&)*o->body; auto& m = y.message[i]; size_t at = i ? g() % m.size() : m.size() - 64 + g() % 62; m[at] ^= 1 << g() % 8; int bad = T.check(*o->top->record, y, 0) & ~2; refused += !!bad; seen |= bad; }
    printf("altered messages of %s, digests aside: %d tried, %d refused, checks seen %x\n", T.name, n, refused, seen); expect(n == refused && seen == 252, "messages"); }
  // the equations of a slot against Check, with no prover
  for (auto* o : {&a, &c, &d, &e, &h}) { auto& T = *NODE[o->top->type]; static Variables v; static KV wide[2][LANES]; for (K* q = (K*)&v; q < (K*)(&v + 1); q++) *q = _mm_set_epi64x(g(), g());
    auto& r0 = o->top->node(); auto& b0 = (NodeBody&)*o->body; std::vector<State> in = o->in; T.wide(r0, b0, wide); expect(is0(equations(r0, in.data(), wide, v)), "equations hold"); int n = 0, broken = 0;
    for (int i = 0; i < 60; i++, n++) { int x = g() % in.size(), l = g() % 25; u64 m = 1ULL << g() % 64; in[x].lane[l] ^= m; broken += !is0(equations(r0, in.data(), wide, v)); in[x].lane[l] ^= m; }
    for (int w = 0; w < T.vecs; w++) for (int i = 0; i < 40; i++, n++) { int x = i < 21 ? 1600 + i : g() % 1600; K old = kget(wide[w] + x / 64, x & 63); kset(wide[w] + x / 64, x & 63, old ^ beta(g() & 127)); broken += !is0(equations(r0, in.data(), wide, v)); kset(wide[w] + x / 64, x & 63, old); }
    for (int i = 0; i < 20 * T.rounds; i++, n++) { NodeBody z = b0; int k = i % T.rounds; auto& m = z.message[k]; m[k ? g() % m.size() : m.size() - 1 - g() % 64] ^= 1 << g() % 8; NodeRecord r = r0; r.fixed = 0; r.opened = 0;
      State st = {}; for (int q = 0; q < T.rounds; q++) absorb(st, T.message[q].shape, z.message[q].data()), memcpy(r.digest[q], st.lane, DIGEST);
      int bad = T.check(r, z, in.data()); T.wide(r, z, wide); broken += bad && !is0(equations(r, in.data(), wide, v)); }
    printf("equations of a slot over %s, on altered calls, wide entries and messages: %d tried, %d broken\n", T.name, n, broken); expect(n == broken, "equations"); }
  // the honest merger on a false child: the merge is made, and V refuses it. The child's record is kept, so only the slot's equations can see the fault
  auto false_child = [&](const char* what, Object& x, const Object& other, int f, int n, auto alter) { int refused = 0;
    for (int i = 0; i < n; i++) { Object y = x; alter(y, i); auto o = merge(*P, town->chain, {&y, &other}, f, now_); refused += o && !receive(o->log(), o->body_wire()); }
    printf("merges over %s: %d tried, %d refused\n", what, n, refused); expect(n == refused, what); };
  for (auto* o : {&c, &e, &h}) { auto& T = *NODE[o->top->type];
    false_child("a node with an altered body", *o, p[7], o == &h ? 4 : 2, T.rounds + 2, [&](Object& y, int i) { auto z = std::make_shared<NodeBody>((NodeBody&)*y.body); Bytes& m = i < T.rounds ? z->message[i] : i == T.rounds ? z->columns : z->paths; m[g() % m.size()] ^= 1 << g() % 8; y.body = z; prepare(y); });
    // digests made to fit in the record that prover and slot read
    int refused = 0, n = 0; for (int i = 1; i < T.rounds; i++, n++) { auto z = std::make_shared<NodeBody>((NodeBody&)*o->body); z->message[i][g() % z->message[i].size()] ^= 1 << g() % 8;
      NodeRecord r = o->top->node(); r.fixed = 0; r.opened = 0; State st = {}; for (int q = 0; q < T.rounds; q++) absorb(st, T.message[q].shape, z->message[q].data()), memcpy(r.digest[q], st.lane, DIGEST);
      std::vector<State> in(T.layout.calls); T.check(r, *z, in.data()); Held held[2] = {{&r, z.get(), in.data()}, {&VOID_SLOT->record, z.get(), 0}}; town->chain.local(o->anchor, now_, held[0].local); town->chain.local(now_, now_, held[1].local);
      NodeRecord q; NodeBody body; q.height = r.height + 1; refused += P->prove(*NODE[ANY_TWO], q, body, held, town->chain.anchor(now_).data()) && NODE[ANY_TWO]->check(q, body, 0); }
    printf("merges over %s with an altered message under fitting digests: %d tried, %d refused\n", T.name, n, refused); expect(n == refused, "fitting digests"); }
  false_child("a node with an altered call", c, a, 2, 6, [&](Object& y, int) { y.in[g() % y.in.size()].lane[g() % 25] ^= 1ULL << g() % 64; });
  false_child("a payment with an altered call", p[0], p[1], 2, 6, [&](Object& y, int) { y.in[g() % y.in.size()].lane[g() % 25] ^= 1ULL << g() % 64; });
  false_child("a child that names another anchor", p[2], p[1], 2, 2, [&](Object& y, int i) { y.anchor += i ? 1 : -1; });
  // false local data
  { int n = 0, refused = 0; for (int j = 0; j < 32; j++, n++) { Held held[2]; for (int i = 0; i < 2; i++) held[i] = {p[1 + i].top->record.get(), p[1 + i].body.get(), p[1 + i].in.data()}, town->chain.local(p[1 + i].anchor, now_, held[i].local);
      if (j < 16) held[0].local.s[j][g() % 128] ^= 1 << g() % 8; else if (j != 30) held[1].local.bit[j - 16] ^= 1; else held[1].local.s[15][63] ^= 1;
      NodeRecord q; NodeBody body; q.height = 1; refused += P->prove(*NODE[TWO_PAYMENTS], q, body, held, town->chain.anchor(now_).data()) && NODE[TWO_PAYMENTS]->check(q, body, 0); }
    printf("false paths between anchors: %d tried, %d refused\n", n, refused); expect(n == refused, "paths"); }
  // blocks
  { auto* F = new FinalProof(true); Sealed s = *seal(*F, town->chain, {&h}); expect(!!validate(s.bytes(), town->chain), "a block"); int ok = 0, n = 0, refused = 0;
    for (int i = 0; i < 8; i++) { Sealed t = s; t.logs[0] = h.cut([&](const Tx& x) { return x.txid() != p[i].top->tx.txid(); })->log(); auto b = validate(t.bytes(), town->chain); ok += b && b->txs.size() == 7; }
    Bytes y = s.bytes(); for (size_t i = 0; i < y.size(); i += 211, n++) { Bytes z = y; z[i] ^= 1 << g() % 8; refused += !validate(z, town->chain); }
    printf("blocks: 8 cuts after the final proof, %d accepted; %d flipped bits, %d refused\n", ok, n, refused); expect(ok == 8 && n == refused, "blocks");
    { Sealed t = s; t.logs = {}; expect(!validate(t.bytes(), town->chain), "no tops"); t.logs = {p[0].log()}; expect(!validate(t.bytes(), town->chain), "a payment as a top");
      for (u32 at : {now_ + 1, ~0u}) { t = s; memcpy(t.logs[0].data(), &at, 4); expect(!validate(t.bytes(), town->chain), "a later anchor"); } }
    expect(!!validate(seal(*F, town->chain, {&a, &b, &e})->bytes(), town->chain), "three tops"); expect(!validate(seal(*F, town->chain, {&k})->bytes(), town->chain), "a payment shown twice");
    Ledger next = town->chain; next.add(*validate(seal(*F, town->chain, {&a})->bytes(), town->chain)); expect(!validate(y, next), "a spent note");
    s.logs[0] = h.cut([&](const Tx& x) { return x.txid() != p[0].top->tx.txid() && x.txid() != p[1].top->tx.txid(); })->log(); expect(!!validate(s.bytes(), next), "the rest, once the rival's payments are cut");
    puts("three tops are accepted; a payment shown twice and a spent note are refused; cutting the mined payments saves the rest"); }
  // the caps
  if (!SIZED) { Object x = a; int size = 0; while (auto y = merge(*P, town->chain, {&x, &x}, 2, now_)) { x = *y; prepare(x); size = x.top->record->slots; } printf("doubling stops at %d slots shown\n", size);
    Object z = pass(*x.cut([&, first = true](const Tx&) mutable { return std::exchange(first, false); })); join({&z, &z}, 2, now_); puts("a cut gives the room back"); }
  else { Object x = e; int top = x.top->record->height; while (auto y = merge(*P, town->chain, {&x}, 1, now_)) { x = *y; prepare(x); top = x.top->record->height; } printf("lifts stop at height %d\n", top); expect(top == HEIGHT_CAP, "height"); pass(x);
    x = a; int size = 0; while (auto y = merge(*P, town->chain, {&x, &x}, 2, now_)) { x = *y; prepare(x); size = x.top->record->slots; } printf("doubling stops at size %d\n", size); expect(size == SIZE_CAP, "size");
    auto only = [&](const Object& o, int i) { return pass(*o.cut([&, first = true](const Tx& t) mutable { return t.txid() == p[i].top->tx.txid() && std::exchange(first, false); })); };
    Object u = only(x, 0), v = only(x, 1), w = only(h, 7); auto* F = new FinalProof(true);
    expect(!!validate(seal(*F, town->chain, {&u, &v})->bytes(), town->chain), "two full tops"); expect(!validate(seal(*F, town->chain, {&u, &v, &w})->bytes(), town->chain), "too many slots in a block"); }
  printf(failures ? "FAILED\n" : "all passed\n"); return !!failures;
}
