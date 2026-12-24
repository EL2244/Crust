// bench.cpp [n]: n payments (910), merged in pairs and in fours, closed and validated. Sizes and times on one core
#include "../src/block.h"
#include "payments.h"
struct Mean { double sum = 0; int n = 0; void add(double x) { sum += x; n++; } double operator()() const { return n ? sum / n : 0; } };
int main(int argc, char** argv) { int n = argc > 1 ? atoi(argv[1]) : 910; if (n < 2) return fputs("usage: bench [n], with n at least 2\n", stderr), 1;
  system_init(); Town town((n + 1) / 2); auto* P = new NodeProver; auto* F = new FinalProof(true); u32 now_ = town.chain.height();
  std::vector<Object> pay; Mean spend, approval, derive, check;
  for (int i = 0; i < n; i++) { static Made m; town.plan(i / 2, i & 1, m, i % 50); if (!town.prove(*PAYMENT, m)) return puts("a payment failed"), 1; spend.add(m.spend_ms); approval.add(m.approval_ms);
    Object o; o.anchor = now_ - i % 50; o.top = std::make_shared<Occurrence>(); o.top->type = 1; o.top->tx = m.tx; memcpy(o.top->stub, m.stub, STUB); Bytes log = o.log(), w = PAYMENT->wire(m.record, m.body);
    double t = now(); auto x = Object::derive(log); double u = now(); if (!x || x->check(w, town.chain)) return puts("a payment was refused"), 1; derive.add(u - t); check.add(now() - u); pay.push_back(*x); }
  size_t tx = pay[0].top->tx.bytes().size(), up = pay[0].log().size() + PAYMENT->wire_size();
  printf("%d payments. spend proof %.0f ms, approval proof %.1f ms, all three %.0f ms; upload %zu bytes (transaction %zu, stubs %d, bodies %zu); derive %.2f ms, Check %.2f ms\n", n, spend(), approval(), spend() + 2 * approval(), up, tx, STUB, PAYMENT->wire_size(), derive(), check());
  for (int f : {2, 4}) { std::vector<Object> level = pay, before; std::vector<const Object*> below; Mean by[16], own; double total = 0; size_t least = -1, most = 0;
    while (level.size() > 1) { std::vector<Object> next;
      for (size_t i = 0; i < level.size(); i += f) { std::vector<const Object*> c; for (size_t j = i; j < level.size() && j < i + f; j++) c.push_back(&level[j]);
        if (c.size() == 1) { next.push_back(level[i]); continue; }
        double t = now(); auto o = merge(*P, town.chain, c, c.size() > 2 ? 4 : 2, now_); t = now() - t; if (!o) return puts("a merge failed"), 1; by[o->top->type].add(t); total += t;
        t = now(); if (prepare(*o)) return puts("a merge was refused"), 1; own.add(now() - t); size_t w = o->body_wire().size(); least = std::min(least, w); most = std::max(most, w);
        if (c.size() < level.size()) for (auto* x : c) if (x->top->type > 1) x->top->release(); next.push_back(std::move(*o)); }
      before = std::move(level); level = std::move(next); }
    for (auto& x : before) below.push_back(&x);
    Object& top = level[0]; Bytes log = top.log(), body = top.body_wire(); int merges = top.top->nodes();
    printf("merged in %s: %d merges, top %s of height %d; %.1f ms a payment; bodies %zu to %zu bytes; Check of a merge %.2f ms\n", f == 2 ? "pairs" : "fours", merges, NODE[top.top->type]->name, top.top->record->height, total / n, least, most, own());
    for (int t = TWO_PAYMENTS; t <= FOUR; t++) if (by[t].n) printf("  %s: %d, %.1f ms each\n", NODE[t]->name, by[t].n, by[t]());
    double best = 1e9, bc = 1e9; for (int i = 0; i < 5; i++) { double t = now(); auto x = Object::derive(log); double u = now(); if (!x || x->check(body, town.chain)) return puts("the top was refused"), 1; best = std::min(best, u - t); bc = std::min(bc, now() - u); }
    printf("  a stranger receives %zu bytes (log %zu, body %zu) and verifies the log in %.1f ms, %.3f ms a payment, and the body in %.2f ms\n", log.size() + body.size(), log.size(), body.size(), best, best / n, bc);
    for (int lift = 0; lift < 2; lift++) { Mean make, first, verify; size_t size = 0, proof = 0; Object last = top;
      for (int i = 0; i < 20; i++) { double t = now();      // the top is made anew at each of twenty anchors, so that grinding comes near its mean
        town.chain.skip(1); u32 at = town.chain.height(); Object fresh = *merge(*P, town.chain, below, NODE[top.top->type]->f, at); prepare(fresh); last = fresh; t = now(); if (lift) { last = *merge(*P, town.chain, {&fresh}, 1, at); prepare(last); } double u = now(); Sealed s = *seal(*F, town.chain, {&last}); make.add(now() - u); first.add(u - t);
        Bytes b = s.bytes(); size = b.size(); proof = s.proof.size(); if (i < 3) { double v; if (!validate(b, town.chain, &v)) return puts("the block was refused"), 1; verify.add(v); } }
      printf("  final proof%s: %zu bytes in %.1f ms%s, verified in %.2f ms; block %zu bytes, %.0f a payment\n", lift ? " after one more merge" : "", proof, make() + first(), lift ? " with that merge" : "", verify(), size, (double)size / n); }
    // what cuts leave
    for (int share : {2, 10}) { std::mt19937_64 g(share); std::set<Word> kept; for (auto& x : pay) if (g() % share == 0) kept.insert(x.top->tx.txid());
      if (kept.empty()) continue;
      auto x = top.cut([&](const Tx& t) { return kept.count(t.txid()) > 0; }); Bytes l = x->log(); auto y = Object::derive(l); if (!y || y->check(body, town.chain)) return puts("a cut was refused"), 1;
      printf("  one payment in %d kept: %zu payments, %.0f bytes of merges and cuts each\n", share, kept.size(), double(l.size() - 4) / kept.size() - (1 + tx + STUB)); }
  }
}
