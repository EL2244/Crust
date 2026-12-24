// Inputs for the tests and the timings: payloads, owned proofs, and hostile children.
#pragma once
#include <cstdio>
#include <random>

#include "encode.h"
#include "merge.h"

inline std::mt19937_64 rng(1);
inline Poly random_poly() {
  Poly a;
  for (auto& x : a.c) x = rng() % q;
  return a;
}
inline K random_k() {
  K a;
  for (auto& x : a.c) x = rng() % q;
  return a;
}
inline Payload random_payload() {
  Payload y;
  for (auto& r : y.s)
    for (auto& x : r.c) x = rng() & 1;
  return y;
}

struct Node {
  Proof proof;
  Admitted admitted;
  u32 verdict;
  Child expanded() const { return {&admitted, Record::EXPANDED}; }
  Child cut() const { return {&admitted, Record::CUT}; }
};
using NodePtr = std::unique_ptr<Node>;
inline NodePtr make(Child a, Child b, const Payload& y, const Input& x,
                    const std::function<void(Columns&)>& change = nullptr, const Tamper& tamper = {}) {
  NodePtr n(new Node);
  if (!merge(n->proof, a, b, y, x, change, tamper)) abort();
  n->verdict = admit(n->admitted, n->proof);
  return n;
}
inline NodePtr make(Child a, Child b) {
  Payload y = random_payload();
  return make(a, b, y, y.input());
}

// The values that a parent takes from a child, also where the check stops at a norm.
inline void reopen(Node& n) {
  const Body& o = n.proof.body;
  for (int i = 0; i < 4; i++) hash_cells(n.admitted.open.p[i], o.cell, 0, LAYOUT.message_end[i]);
  for (int m = 0; m < PSI1_ELEMS; m++)
    unpack(n.admitted.open.psi1 + 32 * m, o.value(AT_PSI1 + m, *n.admitted.instance));
}

// A cut claims nothing, so anyone can make a body from columns of their choice, under a system
// with no clauses. The last nonce is ground until the squared norm of the response is as wanted.
inline NodePtr unclaimed(const std::function<void(Columns&)>& fill, const Tamper& tamper = {}, u64 least = 0,
                         u64 most = -1) {
  static std::unique_ptr<Prover> p(new Prover);
  memset(&p->w, 0, sizeof p->w);
  if (fill) fill(p->w);
  p->prepare();
  NodePtr n(new Node);
  Body& o = n->proof.body;
  auto h = std::make_unique<Header>();
  auto x = std::make_shared<Instance>();
  Tamper any_norm = tamper;
  any_norm.skip_checks = true;
  h->id = BASE_ID;
  for (bool found = false; !found;) {
    h->retry = rng();
    if (!p->messages(*h, nullptr, *x, o, tamper)) continue;
    for (u32 nonce = 0; !found && nonce < 2000; nonce = read_nonce(o.cell[CELLS - 1]) + 1)
      found = p->respond(*x, o, any_norm, nonce) && norm2(o.z, ROWS) >= least && norm2(o.z, ROWS) <= most;
  }
  std::copy(x->tok.d, x->tok.d + 4, n->proof.d);
  validate_node(*x, *h, n->proof.d, nullptr);
  x->tok.height = 0;
  n->admitted.proof = &n->proof, n->admitted.instance = x;
  n->verdict = check_body(o, *x, n->admitted.open);
  reopen(*n);
  return n;
}

// Columns at their block bounds, with all their norm in one row or at one complex embedding.
enum Shape { ONE_ROW, ONE_EMBEDDING };
inline void at_bounds(Columns& w, Shape shape) {
  for (const Block& b : BLOCK) {
    Row* s = &w.s[b.col][N2 * b.slice];
    int rows = shape == ONE_ROW ? 1 : N2 * b.slices;
    std::vector<double> wave(rows * DEG);
    for (int i = 0; i < rows && !b.bits; i++) {
      double phase = 2 * M_PI * (rng() % 1000) / 1000;
      for (int u = 0; u < DEG; u++)
        wave[i * DEG + u] =
            shape == ONE_ROW ? 1 - 2.0 * (rng() & 1) : sqrt(2) * cos(M_PI * u * 5 / DEG + phase);
    }
    for (double scale = 1.01 * sqrt((double)b.bound2 / (rows * DEG)); !b.bits; scale *= 0.999) {
      for (int i = 0; i < rows * DEG; i++) s[i / DEG].c[i % DEG] = lround(scale * wave[i]);
      if (norm2(s, rows) <= b.bound2) break;
    }
  }
}
// A tight body whose response has at least the given share of its squared cap.
inline NodePtr hostile(Shape shape, double share) {
  return unclaimed([=](Columns& w) { at_bounds(w, shape); }, {}, ceil(share * BETA_TIGHT2), BETA_TIGHT2);
}

inline std::string failures(u32 bad) {
  static const char* name[] = {"D",  "N",  "P",  "S1",    "S2",   "S3",    "S4",
                               "O1", "O2", "O3", "loose", "caps", "format"};
  std::string s;
  for (int i = 0; i < 13; i++)
    if (bad >> i & 1) s += (s.empty() ? "" : " ") + std::string(name[i]);
  return bad ? s : "accepted";
}
// Adds delta to a masked element of the messages, or to its coordinate e.
inline void add_to_value(Body& o, const Instance& x, int v, const Poly& delta) {
  write_masked(o.cell + LAYOUT.value[v].cell, o.value(v, x) + delta, x.mask[v]);
}
inline void add_to_value(Body& o, const Instance& x, int v, int e, const K& delta) {
  K co[32];
  co[e] = delta;
  add_to_value(o, x, v, pack(co));
}
inline K power(K a, u64 e) {
  K r(1);
  for (; e; e >>= 1, a = a * a)
    if (e & 1) r = r * a;
  return r;
}
inline K inverse(const K& a) {
  K a1 = power(a, q), a2 = power(a1, q), others = a1 * a2 * power(a2, q);
  return others * inverse((a * others).c[0]);
}
