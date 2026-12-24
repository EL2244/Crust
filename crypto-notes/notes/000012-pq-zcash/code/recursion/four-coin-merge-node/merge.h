// Merging two proofs, and the base.
#pragma once
#include "prover.h"

// A proof that has been checked, with what a parent needs of it.
struct Admitted {
  const Proof* proof;
  std::shared_ptr<Instance> instance;
  Opened open;
};
inline u32 admit(Admitted& out, const Proof& p) { return out.proof = &p, verify(p, out.instance, out.open); }

inline Prover& prover() {
  static std::unique_ptr<Prover> p(new Prover);
  return *p;
}

// The base: zero columns under a header with no clauses.
inline const Admitted& base() {
  static std::unique_ptr<Admitted> b;
  if (b) return *b;
  b.reset(new Admitted);
  auto proof = new Proof;
  auto header = std::make_unique<Header>();
  auto p = std::make_unique<Prover>();
  header->id = BASE_ID;
  b->proof = proof, b->instance = std::make_shared<Instance>();
  memset(&p->w, 0, sizeof p->w);
  p->prepare();
  p->prove(*header, nullptr, *b->instance, proof->body);
  std::copy(b->instance->tok.d, b->instance->tok.d + 4, proof->d);
  validate_node(*b->instance, *header, proof->d, nullptr);
  if (check_body(proof->body, *b->instance, b->open)) abort();
  if (SYMBOLS) b->instance->tok.symbol = symbol_of(proof->body, *b->instance);
  return *b;
}
inline const Instance& base_instance() { return *base().instance; }

struct Payload {
  Row s[PAYLOAD_ROWS];
  Input input() const {
    MixedSum sum;
    for (int i = 0; i < PAYLOAD_ROWS; i++) sum.add(KEYS->b_hat[i], ntt(s[i]));
    return {sum.value(), (u32)norm2(s, N2)};
  }
};

struct Child {
  const Admitted* admitted;
  Record::Kind kind;
};
inline Child no_child() { return {&base(), Record::BASE_SLOT}; }

// The header of the merge, its record, and the history that it keeps.
inline void write_header(Header& h, Proof& out, const Child* child, const Input& x) {
  Record top{};
  out.records.clear();
  h.id = PREIMAGE_ID, h.x = top.x = x;
  for (int I = 0; I < 2; I++) {
    const Admitted& c = *child[I].admitted;
    h.tok[I] = c.instance->tok, h.tok[I].cut = child[I].kind == Record::CUT;
    if (SYMBOLS) h.tok[I].symbol = symbol_of(c.proof->body, *c.instance);
    auto& s = top.slot[I];
    s.kind = child[I].kind;
    if (s.kind == Record::CUT) s.token = std::make_shared<Token>(h.tok[I]);
    if (s.kind != Record::EXPANDED) continue;
    std::copy(h.tok[I].d, h.tok[I].d + 4, s.d);
    s.symbol = h.tok[I].symbol;
    if (I == 1 && child[0].kind == Record::EXPANDED && child[0].admitted->proof == c.proof) {
      s.index = top.slot[0].index;
      continue;
    }
    u32 shift = out.records.size();
    for (Record r : c.proof->records) {
      for (auto& t : r.slot) t.index += shift;
      out.records.push_back(r);
    }
    s.index = out.records.size() - 1;
  }
  out.records.push_back(top);
}
inline void write_columns(Columns& w, const Child* child, const Payload& payload) {
  memset(&w, 0, sizeof w);
  for (int I = 0; I < 2; I++) place_child(w, I, child[I].admitted->proof->body, child[I].admitted->open);
  std::copy(payload.s, payload.s + PAYLOAD_ROWS, w.s[COL_MIXED]);
}

// The tests may change the columns, or the messages as they are sent.
inline bool merge(Proof& out, Child left, Child right, const Payload& payload, const Input& x,
                  const std::function<void(Columns&)>& change = nullptr, const Tamper& tamper = {}) {
  static std::unique_ptr<Header> h(new Header);
  static std::unique_ptr<Instance> node(new Instance);
  Child child[2] = {left, right};
  const Instance* instances[2] = {left.admitted->instance.get(), right.admitted->instance.get()};
  Prover& p = prover();
  write_header(*h, out, child, x);
  write_columns(p.w, child, payload);
  if (change) change(p.w);
  p.prepare();
  if (!p.prove(*h, instances, *node, out.body, tamper)) return false;
  out.records.back().retry = h->retry;
  std::copy(node->tok.d, node->tok.d + 4, out.d);
  return true;
}
