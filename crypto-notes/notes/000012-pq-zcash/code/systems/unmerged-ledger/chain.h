// A small chain: validator, device and host. Memos are opaque bytes, and the transparent pool is a set of named coins.
#pragma once
#include <map>
#include <set>
#include "link.h"
#include "ledger_relation.h"

namespace ledger {
constexpr u32 LIFE = 4096;
inline Word H(const char* role, const void* p, size_t n) { Word w; hash(tag_key(role), p, n, &w, 32); return w; }
inline Word H(const Word& key, const char* role, const void* p = nullptr, size_t n = 0) {
  Bytes b(role, role + strlen(role) + 1);
  b.insert(b.end(), (const u8*)p, (const u8*)p + n);
  Word w; hash((const Digest&)key, b.data(), b.size(), &w, 32); return w;
}
inline bool small(int64_t v) { return v > -(1ll << 51) && v < 1ll << 51; }
inline const u64* words(const Word& w) { return (const u64*)&w; }

struct Signed {  // what the device signs
  u32 branch = 1, expiry = ~0u;
  int n = 2;
  int64_t vbal = 0;
  vector<std::pair<Word, u64>> coins;  // transparent inputs: name and value
  vector<Word> payees;
  Bytes memo;
  Word plan;
  Word id() const { return coins.empty() ? Word() : H("transparent input", &coins[0].first, 32); }
  Word m() const {
    Bytes b(PID, PID + 31);
    auto put = [&](const void* p, size_t len) { b.insert(b.end(), (u8*)p, (u8*)p + len); };
    u32 sizes[2] = {(u32)coins.size(), (u32)memo.size()};
    put(&branch, 4); put(&n, 1); put(&vbal, 7); put(&expiry, 4); put(sizes, 8);
    for (auto& c : coins) put(&c.first, 32), put(&c.second, 8);
    put(payees.data(), 32 * payees.size()); put(memo.data(), memo.size()); put(&plan, 32);
    return H("transaction", b.data(), b.size());
  }
};
struct Payment {
  Signed s;
  u32 anchor = 0;
  u64 fee = 0;
  Word change;
  vector<Word> nullifiers;
  u128 y[10], c[5];
  Bytes proof, signature;
  // branch, n, vbal, expiry, anchor, fee, plan, nullifiers and commitments; then the body
  size_t version_bytes() const { return 4 + 1 + 7 + 4 + 4 + 7 + 32 + 64 * s.n + s.memo.size(); }
  size_t bytes() const { return version_bytes() + 240 + proof.size() + signature.size(); }
};

struct Tree {  // 5-ary and append-only; empty leaves are 0
  vector<Word> level[LEVELS + 1];
  Word empty[LEVELS + 1];
  Tree() { for (int h = 1; h <= LEVELS; h++) { Word c[5]; for (auto& x : c) x = empty[h - 1]; empty[h] = node(c, h); } }
  void children(int h, size_t parent, Word* c) const { for (size_t i = 0; i < 5; i++) c[i] = 5 * parent + i < level[h].size() ? level[h][5 * parent + i] : empty[h]; }
  void append(Word leaf) {
    level[0].push_back(leaf);
    size_t p = level[0].size() - 1;
    for (int h = 0; h < LEVELS; h++) { Word c[5]; p /= 5; children(h, p, c); level[h + 1].resize(p + 1); level[h + 1][p] = node(c, h + 1); }
  }
  Word root() const { return level[0].empty() ? empty[LEVELS] : level[LEVELS][0]; }
  void path(size_t p, Input& in) const { for (int h = 0; h < LEVELS; h++) { in.place[h] = p % 5; p /= 5; children(h, p, in.children[h]); } }
};

struct Rules {  // the relation and one proof system for each class n
  Relation relation{link::nu()};
  bool dense;
  std::map<int, System> system;
  static Shape shape(int n, bool dense);
  explicit Rules(bool d) : dense(d) {}
  const System& of(int n) {
    if (!system.count(n)) {
      Statement x; x.n = n; x.nullifiers.resize(n); x.outputs.resize(n);
      Circuit c = relation.build(x, nullptr);
      Shape s = shape(n, dense);
      vector<u128> d = {(u128)n, dense, (u128)s.k1, (u128)s.k2, (u128)s.q, (u128)s.samples, s.hash_first, (u128)s.grind_fold, (u128)s.grind_projection, (u128)s.grind_points};
      auto term = [&](auto& t) { d.push_back(t.type | (u128)t.eq << 8 | (u128)t.index << 40 | (u128)t.part << 72); d.push_back(t.mask); };
      for (auto& t : c.terms) term(t);
      for (auto& sl : c.slots) { d.push_back(sl.one | (u128)sl.bits.size() << 8 | (u128)sl.terms.size() << 40); for (int b : sl.bits) d.push_back(b); for (auto& t : sl.terms) term(t); }
      for (auto& k : c.calls) { d.push_back(k.states); for (auto& ch : k.in) { d.push_back((u32)ch.word | (u128)ch.pieces.size() << 32); d.push_back(ch.constant); for (auto& p : ch.pieces) d.push_back(p.bit | (u128)p.len << 32 | (u128)p.at << 64); } }
      system.emplace(n, System(c, dense, s, hash(tag_key("type"), d.data(), 16 * d.size())));
    }
    return system.at(n);
  }
};

struct Chain {
  Rules& rules;
  Tree tree;
  vector<Word> roots{tree.root()};     // roots[l]: the root after l blocks
  std::set<Word> filed, used_coins, refused;
  u64 pool = 0;
  bool trust_mu = false;               // a fault for a test: take mu from the prover
  u128 offered_mu[4] = {};
  explicit Chain(Rules& r) : rules(r) {}
  Statement statement(const Payment& p) const {
    Statement x;
    x.n = p.s.n; x.anchor = p.anchor; x.root = roots[p.anchor]; x.plan = p.s.plan; x.id = p.s.id(); x.nullifiers = p.nullifiers;
    x.outputs = {p.change}; x.outputs.insert(x.outputs.end(), p.s.payees.begin(), p.s.payees.end());
    memcpy(x.y, p.y, 160); memcpy(x.c, p.c, 80);
    if (trust_mu) memcpy(x.mu, offered_mu, 64); else link::mu_of((const u64*)p.y, (u64*)x.mu);
    x.fee = p.fee; x.vbal = p.s.vbal;
    return x;
  }
  bool bodies_verify(const Payment& p) {
    Statement x = statement(p);
    Bytes b = x.bytes(), both(1, x.n);  // n fixes the statement's length
    both.insert(both.end(), b.begin(), b.end());
    both.insert(both.end(), p.proof.begin(), p.proof.end());
    Word name = H("refused", both.data(), both.size()), m = p.s.m();
    if (refused.count(name) || !link::verify((const u64*)x.c, (const u64*)x.mu, words(m), p.signature)) return false;
    if (rules.of(x.n).verify(rules.relation.build(x, nullptr), b, p.proof)) return true;
    refused.insert(name);
    return false;
  }
  // Appends a block with one payment. Returns the rule that refuses it, or null.
  const char* mine(const Payment& p) {
    u32 t = roots.size() - 1;
    int n = p.s.n;
    if ((n != 2 && n != 4 && n != 8 && n != 16) || (int)p.nullifiers.size() != n || (int)p.s.payees.size() != n - 1) return "format";
    for (auto& f : p.nullifiers) if (!(named(f) == f)) return "format";
    for (auto& c : p.s.payees) if (!(c.w[0] & 1)) return "format";
    if (!(p.change.w[0] & 1) || !p.fee || p.fee >> 51 || !small(p.s.vbal)) return "format";
    for (auto& c : p.s.coins) if (c.second >> 51) return "format";
    if (p.s.branch != 1 || p.anchor > t || t >= p.anchor + LIFE || t > p.s.expiry) return "anchor";
    std::set<Word> fresh;
    for (auto& f : p.nullifiers) if (filed.count(f) || !fresh.insert(f).second) return "nullifier";
    int64_t in = 0;
    std::set<Word> coins;
    for (auto& c : p.s.coins) { if (used_coins.count(c.first) || !coins.insert(c.first).second) return "transparent"; in = std::min<int64_t>(in + c.second, 1ll << 51); }
    if (in + p.s.vbal < 0) return "transparent";
    if ((int64_t)pool - p.s.vbal - (int64_t)p.fee < 0) return "pool";
    if (!bodies_verify(p)) return "body";
    filed.insert(fresh.begin(), fresh.end()); used_coins.insert(coins.begin(), coins.end());
    pool -= p.s.vbal + p.fee;
    tree.append(p.change);
    for (auto& c : p.s.payees) tree.append(c);
    roots.push_back(tree.root());
    return nullptr;
  }
};

struct View {  // what the host knows of an account
  Word ak, vr;
  Word nk(u32 u) const { return H(vr, "nk", &u, 4); }
  Word pk(u32 u) const { return address_key(nk(u), ak, Word()); }
};
struct Note { bool real = false; u32 address = 0; Word rcm, plan; u64 v = 0; u8 j = 0; size_t position = 0; };
struct Request {  // a plan, as the host sends it to the device
  vector<Note> in;
  struct Out { Word pk, rcm; u64 v; };
  vector<Out> out;  // out[0] is the change, with its value before the fee
  Word theta;
  u64 cap = 0;
  u32 last_anchor = 0;
  Signed s;
};
inline Word note_commitment(const View& v, const Note& o) { return commitment(owner_word(o.rcm, v.pk(o.address)), o.plan, o.j, o.v); }
// Fills in the plan's digest and the payees' commitments, and the part of the witness that the plan fixes.
inline Witness lay_out(const View& v, Request& r) {
  Witness t;
  vector<Word> c;
  t.ak = v.ak; t.theta = r.theta; t.w = r.out[0].v; t.cap = r.cap; t.last_anchor = r.last_anchor;
  for (auto& o : r.in) { Input i; i.real = o.real; i.nk = v.nk(o.address); i.rcm = o.rcm; i.plan = o.plan; i.v = o.v; i.j = o.j; t.in.push_back(i); c.push_back(o.real ? note_commitment(v, o) : Word()); }
  for (auto& o : r.out) t.ow.push_back(owner_word(o.rcm, o.pk)), t.v.push_back(o.v);
  r.s.plan = plan_digest(t, c, r.s.id());
  r.s.payees.clear();
  for (int j = 1; j < r.s.n; j++) r.s.payees.push_back(commitment(t.ow[j], r.s.plan, j, t.v[j]));
  return t;
}
struct Device {
  link::Keys keys;
  View view;
  explicit Device(Word seed) : keys(link::keys(words(H(seed, "signer", PID, 31)))) { memcpy(&view.ak, keys.ak, 32); view.vr = H(seed, "view", PID, 31); }
  Bytes sign(Request r) const {
    lay_out(view, r);
    Word lk = H(view.vr, "lk"), request, m = r.s.m();
    link::request_digest(words(lk), words(r.s.plan), (u64*)&request);
    return link::sign(keys, link::make(words(lk), keys.ak, words(r.s.plan)), words(request), words(m));
  }
  Bytes approve(const Request& r) const {  // recomputes the plan on its own keys
    int n = r.s.n;
    if ((n != 2 && n != 4 && n != 8 && n != 16) || (int)r.in.size() != n || (int)r.out.size() != n || !small(r.s.vbal)) return {};
    int64_t sum = -r.s.vbal;
    bool any = false;
    for (auto& o : r.in) { if (o.v >> 51) return {}; any |= o.real, sum += o.real ? o.v : 0; }
    for (auto& o : r.out) { if (o.v >> 51) return {}; sum -= o.v; }
    if (!any || sum || r.cap > r.out[0].v || !(r.out[0].pk == view.pk(0))) return {};
    return sign(r);
  }
};
struct Host {
  View view;
  // The version and the witness for a fee and an anchor (the tip of the chain).
  Payment version(const Chain& chain, Request r, u64 fee, Witness& t) const {
    t = lay_out(view, r);
    Payment p;
    p.s = r.s; p.fee = fee; p.anchor = chain.roots.size() - 1;
    t.v[0] = t.w - fee;
    p.change = commitment(t.ow[0], r.s.plan, 0, t.v[0]);
    Word hk = H(view.vr, "hk"), m = r.s.m();
    for (size_t i = 0; i < r.in.size(); i++) {
      Input& in = t.in[i];
      Word cm = note_commitment(view, r.in[i]);
      if (in.real) { chain.tree.path(r.in[i].position, in); p.nullifiers.push_back(nullifier_of(nullifier_key(in.nk, in.rcm, cm), cm, true)); continue; }
      struct { Word theta, m; u64 i, count; } at{r.theta, m, i, 0};
      Word f;
      do { in.seed = H(hk, "dummy", &at, sizeof at); at.count++; f = nullifier_of(in.seed, Word(), false); }
      while (chain.filed.count(f) || std::count(p.nullifiers.begin(), p.nullifiers.end(), f));
      p.nullifiers.push_back(f);
      for (int h = 0; h < LEVELS; h++) { in.children[h][0] = cm; cm = node(in.children[h], h + 1); }
    }
    link::Link l = link::make(words(H(view.vr, "lk")), words(view.ak), words(r.s.plan));
    memcpy(p.y, l.y, 160); memcpy(p.c, l.c, 80); memcpy(&t.s, l.s, 32); memcpy(t.g, l.g, 80);
    return p;
  }
  Bytes prove(Chain& chain, const Payment& p, const Circuit& c) const {
    Word hk = H(view.vr, "hk");
    return chain.rules.of(p.s.n).prove(c, chain.statement(p).bytes(), (const Digest&)hk);
  }
  // Tests the witness, proves, and before release verifies the proof and repeats its nonce searches.
  bool prove_with_checks(Chain& chain, Payment& p, const Witness& t) const {
    Statement x = chain.statement(p);
    Circuit c = chain.rules.relation.build(x, &t);
    if (c.violated()) return false;
    p.proof = prove(chain, p, c);
    return !p.proof.empty() && chain.rules.of(x.n).verify(chain.rules.relation.build(x, nullptr), x.bytes(), p.proof, true);
  }
};
}  // namespace ledger
