// block.h: Seal, and the validator of a block
#pragma once
#include "final_proof.h"
#include "log.h"

// The number of tops, the log of each with its anchor, and the final proof
struct Sealed { std::vector<Bytes> logs; Bytes proof;
  Bytes bytes() const { Bytes o{u8(logs.size())}; for (auto& l : logs) o.insert(o.end(), l.begin(), l.end()); o.insert(o.end(), proof.begin(), proof.end()); return o; } };
inline std::optional<Sealed> seal(FinalProof& F, const Ledger& chain, const std::vector<const Object*>& tops) {
  Sealed s; std::vector<Top> t;
  for (auto* o : tops) { if (o->top->type == 1) return {}; s.logs.push_back(o->log()); t.push_back({&o->top->node(), chain.anchor(o->anchor).data(), (const NodeBody*)o->body.get(), o->in.data()}); }
  if (!F.prove(t, s.proof)) return {};
  return s;
}
// V on a block's bytes, then the ledger's rules. Returns the block, or nothing; *proof_ms is the time spent on the final proof
inline std::optional<Block> validate(const Bytes& b, const Ledger& chain, double* proof_ms = 0) {
  static FinalProof F(false); Reader r{b.data(), b.data() + b.size()}; int n = r.number(1); std::vector<std::shared_ptr<Occurrence>> tops; std::vector<Top> t; Block o; int shown = 0;
  if (n > 8) return {};
  for (int i = 0; i < n; i++) { u32 anchor = r.number(4); auto x = Occurrence::read(r);
    if (!x || x->type == 1 || anchor > chain.height() || !x->derive()) return {};
    shown += x->record->slots; tops.push_back(x); t.push_back({&x->node(), chain.anchor(anchor).data(), 0, 0});
    std::vector<const Tx*> p; x->payments(p); for (auto* y : p) o.txs.push_back(*y), o.anchor.push_back(anchor); }
  double t0 = now(); if (!n || shown > SHOWN_CAP || !F.verify(t, r.p, r.end - r.p)) return {};
  if (proof_ms) *proof_ms = now() - t0;
  if (chain.test(o)) return {};
  return o;
}
