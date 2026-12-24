// forgery_test.cpp: forgeries that break one test each. A false merge must fail the test named and no other, and must be refused again in a slot and under a final proof
#include <map>
#include <memory>
#include <random>
#include "../src/final_proof.h"
#include "../src/ledger.h"
#include "../src/node_prover.h"
#include "stand_in.h"
static std::mt19937_64 rng(5); static int failures; static std::map<std::string, std::pair<int, int>> tally; static std::vector<std::string> order;
static void refused(const std::string& what, bool ok) { if (!tally.count(what)) order.push_back(what); tally[what].first++; tally[what].second += ok;
  if (!ok) { failures++; printf("FAILED %s\n", what.c_str()); if (getenv("STOP")) exit(1); } }
static NodeProver* P; static FinalProof *F, *Vf; static Leaf* L; static Word port;
typedef std::function<void(int)> Lie;
struct Object { std::shared_ptr<Record> r; std::shared_ptr<Body> b; std::vector<State> in;
  NodeRecord& n() const { return (NodeRecord&)*r; } NodeBody& body() const { return (NodeBody&)*b; } const NodeType& T() const { return *n().T; } };
static Word word(bool marked = true) { Word w; for (auto& x : w) x = rng(); if (marked) mark(w.data()); return w; }
static Object leaf(const Word& y = port) { auto r = std::make_shared<Leaf::Rec>(); auto b = std::make_shared<Leaf::Bod>(); for (auto& x : b->s) x = rng(); memcpy(b->s + 64, y.data(), 64); r->kind = L;
  for (auto& x : r->name.b) x = rng(); hash(T_LEAF_TOP, b->s, 128, r->d, 0, true); Object o{r, b, std::vector<State>(1)}; L->check(*r, *b, o.in.data()); return o; }
static Object nothing() { return {std::shared_ptr<Record>(&VOID_SLOT->record, [](Record*) {}), std::make_shared<Body>(), {}}; }
static std::shared_ptr<NodeRecord> copy(const NodeRecord& n) { auto r = std::make_shared<NodeRecord>(n); r->fixed = 0; r->opened = 0; return r; }
// The prover on the children given; then the record as V derives it, and Check. -1 if there is no record
static int merge(int type, const std::vector<Object>& c, Object& o, Lie lie = {}, const Local* local = 0, const Word& y = port, int height = -1) { auto& T = *NODE[type]; static Held h[4]; int top = 0;
  for (int i = 0; i < T.f; i++) { h[i].record = c[i].r.get(); h[i].body = c[i].b.get(); h[i].in = c[i].in.data(); fill_local(y, {}, false, h[i].local); top = std::max(top, c[i].r->height); }
  if (local) h[0].local = *local;
  NodeRecord r{}; r.height = height < 0 ? top + 1 : height; auto b = std::make_shared<NodeBody>(); P->lie = lie; bool made = P->prove(T, r, *b, h, y.data()); P->lie = {}; if (!made) return -1;
  o.r = copy(r); o.b = b; o.in.resize(T.layout.calls); return T.derive(o.n()) ? T.check(o.n(), *b, o.in.data()) : -1; }
static Object honest(int type, const std::vector<Object>& c) { Object o; refused("honest merges are accepted", !merge(type, c, o)); return o; }
static bool sealed(const Object& x, decltype(Chain::lie) lie = {}) { std::vector<Top> t{{&x.n(), port.data(), &x.body(), x.in.data()}}; Bytes s; F->prove(t, s, lie); return Vf->verify(t, s.data(), s.size()); }
static void lay_wide(int c) { auto& g = P->Tp->grid; for (int w = 0; w < 2 * g.W; w++) for (int l = 0; l < LANES; l++) for (int o = 0; o < 8; o++) P->row(c * g.bit_groups() + 4 * g.G + w, l)[o] = P->wide[c][w >> 1][l].p[8 * (w & 1) + o]; }
static Lie add_wide(int w, int entry, K d) { return [=](int i) { if (i < 0) { KV* v = P->wide[0][w] + entry / 64; kset(v, entry & 63, kget(v, entry & 63) ^ d); lay_wide(0); } }; }
static void above(const std::string& what, const Object& x) { Object o; refused(what + ", in a slot", merge(ANY_TWO, {x, nothing()}, o)); refused(what + ", under a final proof", !sealed(x)); }
static K* msg(int i) { return (K*)P->B->message[i].data(); }
static Ks basis(K x, int n, bool plain = false) { KV v[28]; (plain ? powers : x_basis)(x, K1, (n + 63) / 64, v); Ks o(n); from_kv(v, n, o.data()); return o; }

// A root of a function of degree at most 4, if it has one or two. They are those of the gcd of f and X^|K| + X
static bool root(std::function<K(K)> f, K& x) { Ks p(5, K0); auto trim = [](Ks& a) { while (!a.empty() && is0(a.back())) a.pop_back(); };
  for (int i = 0; i < 5; i++) { Ks l{K1}; K d = K1; for (int j = 0; j < 5; j++) if (j != i) { l.insert(l.begin(), K0); for (size_t k = 0; k + 1 < l.size(); k++) l[k] ^= mul(l[k + 1], k64(j)); d = mul(d, k64(i ^ j)); }
    d = mul(f(k64(i)), inv(d)); for (int k = 0; k < 5; k++) p[k] ^= mul(d, l[k]); }
  auto rem = [&](Ks a, const Ks& b) { K t = inv(b.back()); for (trim(a); a.size() >= b.size(); trim(a)) { K q = mul(a.back(), t); for (size_t k = 0; k < b.size(); k++) a[a.size() - b.size() + k] ^= mul(q, b[k]); } return a; };
  trim(p); if (p.size() < 2) return false;
  Ks y{K0, K1}; for (int i = 0; i < 128; i++) { Ks z(2 * y.size(), K0); for (size_t k = 0; k < y.size(); k++) z[2 * k] = sq(y[k]); y = rem(z, p); }
  y.resize(5, K0); y[1] ^= K1; for (trim(y); !y.empty();) { Ks r = rem(p, y); p = y; y = r; }
  if (p.size() == 2) x = mul(p[0], inv(p[1]));
  if (p.size() == 3) { K c = mul(mul(p[0], p[2]), inv(sq(p[1]))), t = inv(beta(64)), s = K1, z = K0;      // z^2 + z = c, from an element t of trace 1
    for (int i = 0; i < 127; i++) s ^= t, z ^= mul(s, c), t = sq(t), c = sq(c);
    x = mul(z, mul(p[1], inv(p[2]))); }
  return (p.size() == 2 || p.size() == 3) && is0(f(x)); }
// A false slot c, whose error the prover carries past the checks before the one named
static void carry(int type, std::vector<Object> kids, int c) { auto& T = *NODE[type];
  { Object& x = kids[c]; if (x.r->kind == L) { auto r = std::make_shared<Leaf::Rec>((Leaf::Rec&)*x.r); r->d[9] ^= 1; x.r = r; } else { auto r = copy(x.n()); r->digest[1][9] ^= 1; x.r = r; } }
  for (int stage = 1; stage <= 4 + T.eight(); stage++) { K miss = K0;
    Lie lie = [&](int i) { auto& n = *P->n; K *p1 = msg(2) + T.at_p1(c), *p2 = msg(3) + T.n2 * c, *J = msg(4) + T.at_j(c);
      if (i == 2 && stage > 1) { K w[4]; phi_port_weights(T.grid, P->x.v, w); p1[63] ^= mul(dot(w, port.data(), 4) ^ dot(p1, T.sum1.data(), 316), inv(T.sum1[63])); }
      if (i == 3 && stage > 2) { Ks X = basis(n.xi1, 316); K at = dot(p1, X.data(), 316); for (int p = 0; p < PARTS; p++) at ^= mul(n.xi3[p], dot(p1 + 316 + 64 * p, X.data(), 64));
        int k = 0; while (is0(T.sum2[k])) k++; p2[k] ^= mul(at ^ dot(p2, T.sum2.data(), T.n2), inv(T.sum2[k])); }
      if (i == 4 && stage > 3) { miss = J[T.m - 1] ^ dot(p2, basis(n.xi2, T.n2).data(), T.n2) ^ (T.eight() ? K0 : kdot(P->v[c], n.fixed[KIND[n.slot[c].type]->family], LANES)); J[T.m - 1] ^= miss; }
      if (i == 5 && stage > 4) { K y[16], l[4], d = mul(mul(miss, kpow(n.xi4, T.m - 1)), inv(n.slot[c].value)); for (int e = 0; e < 13; e++) lagrange(kfromb(WB[e]), 4, l), y[e] = mul(d, l[c]);
        interpolate(y, 13); for (int e = 0; e < 13; e++) msg(5)[e] ^= y[e]; } };
    Object x; int bad = merge(type, kids, x, lie); std::string what = stage < 5 ? "check (" + std::to_string(stage) + ")" : "check (4) on the one vector";
    refused(what, bad == 2 << std::min(stage, 4)); above(what, x);
    if (stage < 4 + T.eight()) continue;
    // the check on the vector is affine in the selector, so a selector apart from the message would meet it
    auto& n = x.n(); int w = T.eight() ? 0 : c; static KV v[LANES]; to_kv((const K*)x.body().message[T.v_message()].data() + T.at_v(w), ROW, v); Ks X = basis(n.xi4, 448, true);
    K want = T.eight() ? dot(x.body().message[5].data(), basis(n.xi5, 13).data(), 13) : mul(dot((const K*)x.body().message[4].data() + T.at_j(c), X.data(), 2 * T.m - 1), inv(n.slot[c].value));
    K s0 = T.gate_sum(n, v, X.data()), g[2][256]; gates(v, g[0]); kset(v + 25, 20, kget(v + 25, 20) ^ K1); gates(v, g[1]); K d = mul(want ^ s0, inv(dot(g[0], X.data(), GATES) ^ dot(g[1], X.data(), GATES)));
    Object o; refused("a selector apart from the vector, in a slot", merge(ANY_TWO, {x, nothing()}, o, add_wide(w, ROW - 1, d)));
    for (int from : {0, 768, 1536, 1600}) { int k = from - 1; K e, old; kset(v + 25, 20, kget(v + 25, 20) ^ (from ? K0 : K1));      // or any other entry that the gates read
      do k++, old = kget(v + k / 64, k & 63); while (k < std::min(from + 64, 1604) && !root([&](K z) { kset(v + k / 64, k & 63, old ^ z); gates(v, g[1]); kset(v + k / 64, k & 63, old); return want ^ s0 ^ dot(g[0], X.data(), GATES) ^ dot(g[1], X.data(), GATES); }, e));
      if (k < std::min(from + 64, 1604)) refused("another entry apart from the vector, in a slot", merge(ANY_TWO, {x, nothing()}, o, add_wide(w, k, e))); }
    refused("a selector apart from the vector, under a final proof", !sealed(x, [&](Chain& ch, void* p, size_t) { if (!ch.round) ((K*)p)[w] ^= d; })); }
}
// True slots, one false message. The last child has no weights on spare entries
static void messages(int type, const std::vector<Object>& kids) { auto& T = *NODE[type]; Object x; int c = T.f - 1;
  for (int p = 0; p < PARTS; p++) { refused("an evaluation", merge(type, kids, x, [&](int i) { if (i == 2) P->n->slot[c].omega[p] ^= K1; }) == 4); above("an evaluation", x); }
  K miss; refused("check (5)", merge(type, kids, x, [&](int i) { if (i != T.v_message()) return;
    K* v = msg(i) + T.at_v(c); if (!T.eight()) { v[1610] ^= K1; return; }
    Ks X = basis(P->n->xi4, T.m, true); K w[2] = {}; for (int e = 0; e < 2; e++) for (int k = 0; k < FAMILIES; k++) w[e] ^= mul(X[GATES + k], kget(P->n->fixed[k] + 25, 10 + e));
    miss = w[0]; v[1610] ^= w[1]; v[1611] ^= w[0]; }) == 64);
  above("check (5)", x);
  { auto& n = x.n(); Ks X = basis(n.theta, ROW); K d = mul(n.mix[c], X[1610]); if (T.eight()) { K w1 = K0; Ks Y = basis(n.xi4, T.m, true); for (int k = 0; k < FAMILIES; k++) w1 ^= mul(Y[GATES + k], kget(n.fixed[k] + 25, 11)); d = mul(w1, X[1610]) ^ mul(miss, X[1611]); }
    Object o; refused("a value Y_0 apart from g', in a slot", merge(ANY_TWO, {x, nothing()}, o, add_wide(0, T.spare(0), d))); }
  refused("check (6) on g", merge(type, kids, x, [&](int i) { if (i == 1) P->B->message[1][2 * T.seed * T.ng - 1] ^= 1; }) == 128); above("check (6) on g", x);
  u16 e = 1; while (TRACE[e]) e++;
  refused("check (6) on g'", merge(type, kids, x, [&](int i) { if (i == T.rounds - 1) ((u16*)msg(i))[T.nz - 2] ^= e; }) == 128); above("check (6) on g'", x);
  x = honest(type, kids); refused("honest merges are accepted", sealed(x));
  { NodeBody y = x.body(); y.paths.back() ^= 1; refused("a path", T.check(x.n(), y, 0) == 1); }
  for (int i = 0; i < T.rounds; i++) for (int at : {0, DIGEST - 1}) { Object y = x; auto r = copy(x.n()); r->digest[i][at] ^= 128; y.r = r; refused("a digest", T.check(*r, x.body(), 0) == 2); if (at || !i) above("a digest", y); }
  for (int i = 0; i < T.rounds + 2; i++) { NodeBody y = x.body(); (i < T.rounds ? y.message[i] : i == T.rounds ? y.columns : y.paths).push_back(0); refused("a length", T.check(x.n(), y, 0) == 256); }
  if (T.vecs == 2) { Object o; refused("a spare entry of the second wide row", merge(ANY_TWO, {x, nothing()}, o, add_wide(1, 1610, K1))); }
  for (int i = 0; i < T.rounds; i++) { auto r = copy(x.n()); for (int k = 0; k < i; k++) T.ask(*r, k, false); u32 o[16]; if (!i) T.name_slots(*r); do r->nonce[i]++, T.outer(*r, i).block(0, o); while (!(o[8] & 1023));
    refused("a nonce that does not grind", !T.ask(*r, i, false)); }
}
// One bit of a block or capacity changes. All later calls, links but one, and digests are made to fit, under the same challenges
static void sponge(const std::string& what, const Object& x, int call, int lane, int skip = -1) { auto& T = x.T(); int n = T.layout.calls; Object y = x; auto r = copy(x.n()); y.r = r;
  std::vector<State> block = x.in, out = x.in; for (auto& s : out) kp(s.lane);
  for (int c = 0; c < n; c++) if (int p = T.layout.prev[c]; p >= 0) for (int l = 0; l < 25; l++) block[c].lane[l] ^= out[p].lane[l];
  block[call].lane[lane] ^= 1ULL << (rng() & 1 ? 63 : rng() % 64); std::vector<Link> links; T.links(*r, links);
  for (int pass = 0; pass < T.depth + 3; pass++) { for (int c = 0; c < n; c++) { y.in[c] = block[c]; if (int p = T.layout.prev[c]; p >= 0) for (int l = 0; l < 25; l++) y.in[c].lane[l] ^= out[p].lane[l]; out[c] = y.in[c]; kp(out[c].lane); }
    for (auto& l : links) if (l.from != skip) memcpy(block[l.to].lane + 8 * l.half, out[l.from].lane, 64); }
  for (int i = 0; i < T.rounds; i++) memcpy(r->digest[i], out[T.message[i].call + T.message[i].shape.calls() - 1].lane, DIGEST);
  above(what, y); }
static void sponges(const Object& x) { auto& T = x.T(); auto& n = x.n(); int q = 0; auto sub = [&](int i) { return i < 0 || i >= T.t ? -1 : n.pos[i] >> T.depth; };
  while (sub(q) == sub(q - 1) || sub(q) == sub(q + 1)) q++;      // a path with a subroot of its own
  for (int c : {T.column_call(q, 0), T.column_call(q, T.nb - 1), T.path_call(q, 0)}) sponge("a capacity", x, c, 17 + rng() % 8);
  for (int c : {T.column_call(q, T.nb - 1), T.path_call(q, T.depth - 1)}) sponge("a tag", x, c, 16);
  if (int used = T.main_lanes - 16 * (T.nb - 1); used < 16) for (int l : {used, 15}) sponge("a tail", x, T.column_call(q, T.nb - 1), l);
  for (int d : {0, 1, T.depth}) for (int l : {0, 2, 4, 7}) sponge("a link", x, d < T.depth ? T.path_call(q, d) : T.message[0].call + sub(q) / 2, 8 * (n.pos[q] >> d & 1) + l, d ? T.path_call(q, d - 1) : T.column_call(q, T.nb - 1));
  for (int i = 0; i < T.rounds; i++) { auto& m = T.message[i]; int k = m.shape.calls(), rest = m.shape.bytes - m.shape.per_block() * (k - 1);
    sponge("a capacity", x, m.call + (i & 1 ? k - 1 : 0), 17 + 2 * (i & 3)); sponge("a tag", x, m.call + k - 1, 16); if (m.shape.aligned) sponge("the free lane of a block of 128 bytes", x, m.call, 16);
    if (rest <= 120) sponge("a tail", x, m.call + k - 1, i & 1 ? 15 : (rest + 7) / 8); } }
// The rows of calls that hold nothing, in a void slot
static void rows(const Object& x) { auto& g = NODE[ANY_TWO]->grid; Object o; auto row = [&](int s, int l) { return P->row(g.bit_groups() + s, l); }; auto again = [&] { P->run_calls(P->io + MAX_CALLS, row(0, 0)); };
  for (int k = 0; k < 4; k++) refused("a round bit", merge(ANY_TWO, {x, nothing()}, o, [&](int i) { if (i < 0) ((u8*)row(3, 25))[k] ^= 32; }));
  for (int k = 0; k < 4; k++) refused("the capacity of an unused call", merge(ANY_TWO, {x, nothing()}, o, [&](int i) { if (i < 0) P->io[MAX_CALLS][0][17 + 2 * k] ^= 1, again(); }));
  for (int k = 0; k < 3; k++) refused("rows of two runs in one call", merge(ANY_TWO, {x, nothing()}, o, [&](int i) { if (i >= 0) return;
    V keep[3][25]; for (int s = 0; s <= k; s++) for (int l = 0; l < 25; l++) keep[s][l] = *row(s, l);
    P->io[MAX_CALLS][0][0] ^= 1; again(); P->io[MAX_CALLS][0][0] ^= 1; for (int s = 0; s <= k; s++) for (int l = 0; l < 25; l++) *row(s, l) = keep[s][l]; })); }
// The path between anchors, kept (the top string selects its left half) and with one fault at step j
static void anchors() { auto& g = NODE[ANY_ONE]->grid; Object o, x = leaf();
  auto path = [&](int j, int lane, u64 mask, int from, int byte) { Local a; fill_local(port, {0x2a55}, false, a); static State in[16];
    for (int k = 0; k < 16; k++) { State s = {}; memcpy(s.lane, a.s[k], 128); s.lane[16] = pad_lane(phi_tag(k + 1)); if (k == j && lane) s.lane[lane] ^= mask; in[k] = s; kp(s.lane); if (k == 15) break;
      u8* next = a.s[k + 1] + 64 * (k < 13 ? a.bit[k + 1] : 1); memcpy(next, s.lane, 64); mark(next); if (k == from) next[byte] ^= 4; }
    return merge(ANY_ONE, {x}, o, [&](int i) { if (i >= 0) return;
      for (int k = 0; k < 16; k++) memcpy(P->io[g.phi(k + 1)][0], in + k, 200);
      for (int b = 6; b < 8; b++) { V *p = P->row(4 * (g.G - 1), 0) + b, keep = p[200]; P->run_calls(P->io + 64 * (g.G - 1) + 8 * b, p); p[200] = keep; } }, &a); };
  refused("honest merges are accepted", !path(-1, 0, 0, -1, 0));
  for (int j : {0, 13, 14, 15}) refused("a tag on the path", path(j, 16, 3, -1, 0)), refused("a capacity on the path", path(j, 24, 1, -1, 0));
  for (int j = 0; j < 15; j++) refused("a step of the path", path(-1, 0, 0, j, 16 * (j & 3) + 13)), refused("the last two bytes of a step", path(-1, 0, 0, j, 62 + (j & 1)));
  for (int k = 0; k < 4; k++) { Word other = port; other[16 * k + 5] ^= 1; Local a;
    fill_local(other, {}, false, a); memcpy(a.s[15], port.data(), 64); refused("a path that starts at another anchor", merge(ANY_ONE, {x}, o, {}, &a));
    refused("a child with another anchor", merge(ANY_ONE, {x}, o, {}, 0, other));
    fill_local(port, {}, false, a); refused("a parent with another anchor", merge(ANY_ONE, {x}, o, {}, &a, other)); }
  for (int k : {62, 63}) { Word bare = port; bare[k] ^= 1; refused("an anchor that does not end in 1, 0", merge(ANY_ONE, {leaf(bare)}, o, {}, 0, bare)); }
  Local a; Word up = fill_local(port, {77}, true, a); refused("honest merges are accepted", !merge(ANY_ONE, {x}, o, {}, &a, up)); a.bit[15] = 0; refused("a parent with another anchor", merge(ANY_ONE, {x}, o, {}, &a, up)); }
static void headers(const Object& a) { Object o; auto dead = [&](const Object& x, int marks) { auto r = copy(x.n()); for (int c = 0; c < 4; c++) if (marks >> c & 1) r->slot[c].live = false; return x.T().derive(*r); };
  std::vector<Object> c{leaf(), nothing()}; o = honest(ANY_TWO, c); refused("a dead void slot", !dead(o, 2)); refused("no live slot with a proof", !dead(o, 1));
  refused("no live slot with a proof", merge(ANY_TWO, {nothing(), nothing()}, o));
  refused("a type that the parent does not admit", merge(TWO_NODES, {a, leaf()}, o));
  c = {leaf(), leaf()}; o = honest(ANY_TWO, c); refused("honest merges are accepted", dead(o, 1)); for (int t : {7, 16, 33, 255}) { auto r = copy(o.n()); r->slot[0].live = false; r->slot[0].type = t; refused("a type that does not exist", !o.T().header(*r)); }
  c[0].r->slots = SIZED ? 5 : SHOWN_CAP - 2; o = honest(ANY_TWO, c);
  if (!SIZED) { c[0].r->slots++; refused("too many slots", merge(ANY_TWO, c, o)); return; }
  refused("a dead slot over a payment with a size", !dead(o, 1));
  c[0].r->slots = SIZE_CAP - 2; honest(ANY_TWO, c); c[0].r->slots++; refused("too many slots", merge(ANY_TWO, c, o));
  refused("a height not above the child's", merge(ANY_ONE, {a}, o, {}, 0, port, a.r->height)); refused("a height not above the child's", merge(ANY_ONE, {leaf()}, o, {}, 0, port, 0));
  refused("honest merges are accepted", !merge(ANY_ONE, {a}, o, {}, 0, port, HEIGHT_CAP)); refused("a height above the cap", merge(ANY_ONE, {a}, o, {}, 0, port, HEIGHT_CAP + 1)); }
// Every field of a header, stub or name enters its query
static void fields(const Object& x) { auto& T = x.T(); int c = T.f - 1; typedef std::function<void(NodeRecord&)> Change;
  auto moves = [&](int round, bool live, Change f) { Head h[2]; for (int k = 0; k < 2; k++) { auto r = copy(x.n()); r->slot[c].live = live; for (int i = 0; i < round; i++) T.ask(*r, i, false);
      if (k) f(*r); if (!round) T.name_slots(*r); u32 o[16]; T.outer(*r, round).block(0, o); memcpy(h[k].b, o, 32); } refused("a field of a query", !(h[0] == h[1])); };
  moves(0, false, [&](auto& r) { r.slot[c].type ^= 1; }); moves(0, false, [&](auto& r) { r.slot[c].name.b[31] ^= 1; });
  if (SIZED) moves(0, false, [&](auto& r) { r.slot[c].size ^= 256; }), moves(0, false, [&](auto& r) { r.height ^= 8; for (auto& s : r.slot) s.live = false; });
  Record other = *x.n().slot[c].child; other.name.b[31] ^= 1; moves(0, true, [&](auto& r) { r.slot[c].child = &other; });
  for (int i = 0; i < T.rounds; i++) { moves(i, false, [&](auto& r) { r.digest[i][DIGEST - 1] ^= 1; for (auto& s : r.slot) s.live = false; }); if (i) moves(i, true, [&](auto& r) { r.link.b[31] ^= 1; }); }
  for (int p = 0; p < PARTS; p++) moves(2, true, [&](auto& r) { r.slot[c].omega[p] ^= beta(127); });
  auto named = [&](bool slot, Change f) { auto r = copy(x.n()); f(*r); if (slot) T.name_slots(*r); else T.name_node(*r); refused("a field of a name", !(slot ? r->slot[c].name == x.n().slot[c].name : r->name == x.n().name)); };
  named(false, [&](auto& r) { r.slot[c].value ^= beta(127); }); named(false, [&](auto& r) { r.link.b[31] ^= 1; });
  named(true, [&](auto& r) { r.digest[0][DIGEST - 1] ^= 1; }); named(true, [&](auto& r) { r.slot[c].type ^= 1; });
  if (SIZED) named(true, [&](auto& r) { r.height ^= 8; }), named(true, [&](auto& r) { r.slot[c].size ^= 256; });
  if (c) refused("a field of a name", !(x.n().slot[0].name == x.n().slot[1].name)); }
// True statements, one false message of the final proof
static void finals(const Object& x) { int m; std::vector<Top> t{{&x.n(), port.data(), &x.body(), x.in.data()}}; const FinalSet& S = *final_set(t, m); size_t ng = 2 * (S.k + S.r), n2 = 2 * (S.k + 7 * S.mu), H = S.H();
  for (int a = 0; a < 2; a++) refused("final proof: g_0 or g_1", !sealed(x, [&, seen = 0](Chain&, void* p, size_t n) mutable { if (n == ng && seen++ == a) ((u8*)p)[n - 1] ^= 1; }));
  refused("final proof: Y, with its inner product kept", !sealed(x, [&](Chain&, void* p, size_t n) { if (n == 16 * H) ((K*)p)[0] ^= kget(F->P->A, S.mu), ((K*)p)[1] ^= kget(F->P->A, 0); }));
  refused("final proof: g_2, with its value at zeta kept", !sealed(x, [&](Chain& ch, void* p, size_t n) { if (n != n2) return;
    alignas(16) u8 o[64]; ch.answer.block(0, o); Ks X = basis(kload(o + 48), 9); K im[128], back[128], e = K0; for (int i = 0; i < 128; i++) im[i] = mul(X[i / 16], beta(i % 16));
    invert_map(im, back); for (int b = 0; b < 128; b++) if ((u64)X[8][b >> 6] >> (b & 63) & 1) e ^= back[b];
    for (int i = 0; i < 9; i++) ((u16*)p)[S.mu * i] ^= i < 8 ? ((u16*)&e)[i] : 1; }));
  for (size_t k : {3, 4}) refused("final proof: a nonce that does not grind", !sealed(x, [&](Chain&, void* p, size_t n) { if (n == k) ++*(u32*)p; }));
  Bytes s; F->prove(t, s); { Bytes y = s; y.back() ^= 1; refused("final proof: a path", !Vf->verify(t, y.data(), y.size())); y = s; y.push_back(0); refused("final proof: a length", !Vf->verify(t, y.data(), y.size())); }
  { Word other = port; other[63] ^= 1; t[0].anchor = other.data(); F->prove(t, s); refused("final proof: another anchor", !Vf->verify(t, s.data(), s.size())); }
  { auto root = [&](const Top& y) { Head h; Bytes z; F->prove({y}, z, [&](Chain& ch, void*, size_t) { if (ch.round == 2) h = ch.state; }); return h; };
    t[0].anchor = port.data(); Head h = root(t[0]); auto r = copy(x.n()); r->name.b[31] ^= 1; Top y = t[0]; y.record = r.get(); refused("final proof: a field of the statement", !(root(y) == h));
    Word other = port; other[63] ^= 1; y = t[0]; y.anchor = other.data(); refused("final proof: a field of the statement", !(root(y) == h)); }
  refused("final proof: no tops, or too many", !final_set({}, m) && !final_set(std::vector<Top>(9, t[0]), m)); }

int main() { gates_init(); L = new Leaf; types_init(L); P = new NodeProver; F = new FinalProof(true); Vf = new FinalProof(false); port = word();
  { K t = K0, y = inv(beta(64)); for (int i = 0; i < 128; i++, y = sq(y)) t ^= y; refused("y^2 + beta_64 y + 1 has no root in K", eq(t, K1)); }
  std::vector<Object> two{leaf(), leaf()}; Object a = honest(TWO_PAYMENTS, two); std::vector<Object> nodes{a, a}; Object b = honest(SIZED ? TWO_NODES : ANY_TWO, nodes);
  carry(TWO_PAYMENTS, two, 0); carry(TWO_NODES, nodes, 1); carry(ANY_TWO, {b, leaf()}, 0); carry(ANY_ONE, {b}, 0); carry(FOUR, {a, leaf(), b, nothing()}, 2); carry(FOUR, {a, b, nothing(), leaf()}, 3);
  messages(TWO_PAYMENTS, two); messages(TWO_NODES, {a, nothing()}); messages(ANY_TWO, {b, leaf()}); messages(ANY_ONE, {leaf()}); messages(FOUR, {a, leaf(), b, nothing()});
  std::vector<Object> four{a, leaf(), b, nothing()}, one{b}; Object e = honest(FOUR, four), d = honest(ANY_ONE, one);
  sponges(b); sponges(d); sponges(e); rows(a); anchors(); headers(a); fields(b); fields(d); fields(e); finals(b); finals(d); finals(e);
  for (int bits : {1, 2, 10, 21}) { Bytes s; Chain p; p.out = &s; memset(p.state.b, 0, 32); auto any = [](K) { return true; }; p.grind(bits, any);
    auto read = [&](auto good) { Chain v; v.in = s.data(); v.end = v.in + s.size(); memset(v.state.b, 0, 32); v.grind(bits, good); return v.ok; };
    refused("honest merges are accepted", read(any)); refused("final proof: a challenge that is not allowed", !read([](K) { return false; }));
    int pass = 0; for (int i = 0; i < 64; i++) s[0]++, pass += read(any); refused("final proof: nonces that do not grind", pass <= (bits < 10 ? 48 : 1)); }
  for (auto& w : order) printf("%s: %d of %d\n", w.c_str(), tally[w].second, tally[w].first);
  puts(failures ? "FAILED" : "all passed"); return !!failures;
}
