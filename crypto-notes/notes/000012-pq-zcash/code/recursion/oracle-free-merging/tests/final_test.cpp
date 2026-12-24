// final_test.cpp: final proofs over every type of top and over several tops; altered proofs, statements and bodies are refused.
#include <random>
#include "../src/final_proof.h"
#include "../src/ledger.h"
#include "../src/node_prover.h"
#include "stand_in.h"
static std::mt19937_64 rng(3); static int failures;
static void expect(bool ok, const char* what) { if (ok) return; failures++; printf("FAILED %s\n", what); if (getenv("STOP")) exit(1); }
struct Object { Record* r; Body* b; State* in; };
int main(int argc, char**) {
  bool timed = argc > 1; gates_init(); Leaf* L = new Leaf; types_init(L); auto* N = new NodeProver; auto *P = new FinalProof(true), *Vf = new FinalProof(false);
  Word port; for (auto& x : port) x = rng(); mark(port.data());
  auto leaf = [&] { auto* r = new Leaf::Rec; auto* b = new Leaf::Bod; for (auto& x : b->s) x = rng(); memcpy(b->s + 64, port.data(), 64); r->kind = L; for (auto& x : r->name.b) x = rng();
    hash(T_LEAF_TOP, b->s, 128, r->d, 0, true); State* in = alloc<State>(1); L->check(*r, *b, in); return Object{r, b, in}; };
  auto merge = [&](int type, std::vector<Object> c) { auto& T = *NODE[type]; Held h[4]; int height = 0;
    for (int i = 0; i < T.f; i++) { h[i] = {c[i].r, c[i].b, c[i].in}; fill_local(port, {}, false, h[i].local); height = std::max(height, c[i].r->height); }
    auto* r = new NodeRecord; auto* b = new NodeBody; r->height = height + 1; expect(N->prove(T, *r, *b, h, port.data()), "merge");
    State* in = alloc<State>(T.layout.calls); expect(!T.check(*r, *b, in), "check"); return Object{r, b, in}; };
  Object a = merge(TWO_PAYMENTS, {leaf(), leaf()}), b = merge(TWO_NODES, {a, a}), c = merge(ANY_TWO, {b, leaf()}), d = merge(ANY_ONE, {c}), e = merge(FOUR, {d, c, leaf(), a});
  auto top = [&](Object& o) { return Top{(NodeRecord*)o.r, port.data(), (NodeBody*)o.b, o.in}; };
  std::vector<std::pair<const char*, std::vector<Top>>> lists = {{"any one", {top(d)}}, {"two payments", {top(a)}}, {"two nodes", {top(b)}}, {"four slots", {top(e)}}, {"any two", {top(c)}},
    {"two tops", {top(a), top(b)}}, {"four tops", {top(a), top(b), top(b), top(a)}}, {"seven tops", {top(e), top(e), top(e), top(e), top(d), top(d), top(d)}}};
  for (auto& [name, tops] : lists) { Bytes s; bool made = P->prove(tops, s), ok = Vf->verify(tops, s.data(), s.size()); expect(made && ok, name);
    if (timed) { for (auto* F : {P, Vf}) { double best[9]; std::fill(best, best + 9, 1e9); for (int i = 0; i < 7; i++) { F == P ? F->prove(tops, s) : F->verify(tops, s.data(), s.size()); for (int k = 0; k < 9; k++) best[k] = std::min(best[k], F->clock[k]); }
        printf("%s %s ms:", name, F == P ? "prove" : "verify"); double sum = 0; for (double x : best) printf(" %.2f", x), sum += x; printf(" total %.2f\n", sum); } continue; }
    int refused = 0, tried = 0; auto refuse = [&](const std::vector<Top>& t, const Bytes& x) { tried++; refused += !Vf->verify(t, x.data(), x.size()); };
    for (size_t i = 0; i < s.size(); i += 1 + rng() % 128) { Bytes x = s; x[i] ^= 1 << rng() % 8; refuse(tops, x); }
    { Bytes x = s; x.push_back(0); refuse(tops, x); x.resize(s.size() - 1); refuse(tops, x); }
    // false statements and bodies, proved all the same
    auto lie = [&](std::vector<Top> t) { Bytes x; P->prove(t, x); refuse(t, x); };
    { auto t = tops; Word other = port; other[5] ^= 1; t.back().anchor = other.data(); refuse(t, s); lie(t); }
    auto& T = *tops.back().record->T; std::vector<State> in(T.layout.calls);
    for (int k = 0; k < T.rounds + 2; k++) { NodeBody y = *tops.back().body; Bytes& m = k < T.rounds ? y.message[k] : k == T.rounds ? y.columns : y.paths; m[rng() % m.size()] ^= 2;
      expect(T.check(*tops.back().record, y, in.data()), "altered body"); auto t = tops; t.back().body = &y; t.back().in = in.data(); lie(t); }
    for (int k = 0; k < 4; k++) { memcpy(in.data(), tops.back().in, sizeof(State) * in.size()); in[rng() % in.size()].lane[k ? 16 + rng() % 9 : rng() % 16] ^= 1ULL << rng() % 64; auto t = tops; t.back().in = in.data(); lie(t); }
    { auto* n = (NodeRecord*)tops.back().record; K keep = n->slot[0].value; n->slot[0].value ^= K1; lie(tops); n->slot[0].value = keep; }
    expect(refused == tried, "refusals"); printf("%s: %zu bytes, verifies; refused %d of %d altered\n", name, s.size(), refused, tried); }
  printf("failures %d\n", failures); return failures != 0;
}
