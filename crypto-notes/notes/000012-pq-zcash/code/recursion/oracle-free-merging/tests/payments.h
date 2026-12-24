// payments.h: honest payments on a small chain, for tests and timings
#pragma once
#include <random>
#include "../src/payment.h"
struct Made { Tx tx; SpendWitness w; Approval a[2]; u8 stub[PAYMENT_STUB]; PaymentRecord record; PaymentBody body; double spend_ms, approval_ms; };
struct Town {
  std::mt19937_64 rng{1}; Word fresh() { Word w; for (auto& b : w) b = rng(); return w; }
  Device d[4]; Account solo, shared; Ledger chain; std::vector<Note> notes[2];
  // n pairs of notes for each account, one epoch old
  explicit Town(int n) { for (auto& x : d) x.seed = fresh(); solo = d[0].solo(); shared = {2, {d[1].member(), d[2].member(), d[3].member()}, fresh()};
    Block b; u64 h = chain.height();
    for (int i = 0; i < 4 * n; i++) { Note x; x.j = i / 2; x.pk = (i & 1 ? shared : solo).address(x.j); x.rcm = fresh(); x.psi = mint_nonce(h, i); x.v = 1000000 + i; x.index = h << LEAF_BITS | i; b.mints.push_back({x.kappa(), x.v}); notes[i & 1].push_back(x); }
    chain.add(b); chain.skip(EPOCH + LAG); }
  // Payment i, at the chain's length less back
  void plan(int i, bool two, Made& m, int back = 0) { Plan p = plan_payment(two ? shared : solo, {notes[two][2 * i], notes[two][2 * i + 1]}, d[3].solo().address(5), 777, 500, 9, fresh(), two ? std::vector<int>{0, 2} : std::vector<int>{0});
    if (!make_version(chain, p, chain.height() - back, 100, m.tx, m.w)) abort();
    for (int k = 0; k < 2; k++) m.a[k] = p.seat[k] < 0 ? throwaway(p, k) : *d[two ? 1 + p.seat[k] : 0].approve(p, k); }
  bool prove(const Payment& y, Made& m, bool any = false) { Word s = fresh(); double t = now(); bool ok = y.prove_spend(m.tx, m.w, s.data(), s.data() + 32, m.stub, m.body.leaf[0], any); m.spend_ms = now() - t; t = now();
    for (int k = 0; k < 2; k++) s = fresh(), ok &= y.prove_approval(m.a[k], s.data(), s.data() + 32, m.stub + PAYMENT_STUB / 3 * (1 + k), m.body.leaf[1 + k]);
    m.approval_ms = (now() - t) / 2; return ok && y.derive(m.tx, m.stub, m.record); }
};
