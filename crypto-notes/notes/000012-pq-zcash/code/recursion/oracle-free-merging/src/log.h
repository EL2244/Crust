// log.h: logs and objects (Definition 3), their bytes, the verifier V, and Merge and Cut on them
#pragma once
#include <functional>
#include <memory>
#include "node_prover.h"
#include "payment.h"

constexpr int STUB = 12 * DIGEST;
static Payment* PAYMENT;
inline void system_init() { if (PAYMENT) return; leaf_kernels_init(); gates_init(); PAYMENT = new Payment; types_init(PAYMENT, {PAYMENT->spend.id, PAYMENT->key.id}); }

// An occurrence of a payment or a node. Its bytes: the type; for a payment the transaction and twelve digests; for a node its height, its marks
// (bit c: slot c is dead, bit 4 + c: void), digests, evaluations and nonces, and then its slots: 51 bytes if dead, the child if live
struct Occurrence {
  int type = 0;
  Tx tx; u8 stub[STUB];
  std::shared_ptr<Record> record;                  // of a node: header and stub, and the rest once V has derived it
  std::shared_ptr<Occurrence> child[4];
  NodeRecord& node() const { return (NodeRecord&)*record; }
  void write(Writer& o) const {
    auto put = [&](const void* p, size_t n) { o.b.insert(o.b.end(), (const u8*)p, (const u8*)p + n); };
    o.number(type, 1); if (type == 1) { Bytes t = tx.bytes(); put(t.data(), t.size()); put(stub, STUB); return; }
    auto& T = *NODE[type]; auto& n = node(); int marks = 0; for (int c = 0; c < T.f; c++) marks |= !n.slot[c].live << c | !n.slot[c].type << (4 + c);
    o.number(n.height, SIZED); o.number(marks, 1);
    for (int i = 0; i < T.rounds; i++) put(n.digest[i], DIGEST);
    for (int c = 0; c < T.f; c++) put(n.slot[c].omega, 16 * PARTS);
    for (int i = 0; i < T.rounds; i++) o.number(n.nonce[i], T.nonce_bytes(i));
    for (int c = 0; c < T.f; c++) { auto& s = n.slot[c]; if (!s.live) o.number(s.type, 1), o.number(s.size, 2 * SIZED), put(s.name.b, 32), put(&s.value, 16); else if (s.type) child[c]->write(o); }
  }
  static std::shared_ptr<Occurrence> read(Reader& r, int depth = 0) {
    auto x = std::make_shared<Occurrence>(); x->type = r.number(1);
    auto get = [&](void* p, size_t n) { if (size_t(r.end - r.p) < n) r.ok = false, r.p = r.end; else memcpy(p, r.p, n), r.p += n; };
    if (x->type == 1) { auto t = Tx::parse(r); if (!t) return 0; x->tx = *t; get(x->stub, STUB); return r.ok ? x : 0; }
    if (x->type < TWO_PAYMENTS || x->type > FOUR || depth >= (SIZED ? HEIGHT_CAP : SHOWN_CAP)) return 0;
    auto& T = *NODE[x->type]; x->record = std::make_shared<NodeRecord>(); auto& n = x->node(); n.height = r.number(SIZED); int marks = r.number(1), all = (1 << T.f) - 1;
    if (marks & ~(all | all << 4) || marks & marks >> 4) return 0;
    memset(n.digest, 0, sizeof n.digest); for (int i = 0; i < T.rounds; i++) get(n.digest[i], DIGEST);
    for (int c = 0; c < T.f; c++) get(n.slot[c].omega, 16 * PARTS);
    for (int i = 0; i < T.rounds; i++) n.nonce[i] = r.number(T.nonce_bytes(i));
    for (int c = 0; c < T.f && r.ok; c++) { auto& s = n.slot[c]; s.live = !(marks >> c & 1);
      if (!s.live) s.type = r.number(1), s.size = r.number(2 * SIZED), get(s.name.b, 32), get(&s.value, 16);
      else if (marks >> (4 + c) & 1) s.type = 0;
      else { if (!(x->child[c] = read(r, depth + 1))) return 0; s.type = x->child[c]->type; } }
    return r.ok ? x : 0;
  }
  // V from the leaves up. What only a parent needs of a record is dropped once the parent has read it
  bool derive() {
    if (type == 1) { auto p = std::make_shared<PaymentRecord>(); record = p; return PAYMENT->derive(tx, stub, *p); }
    auto& T = *NODE[type]; auto& n = node();
    for (int c = 0; c < T.f; c++) if (n.slot[c].live) { if (child[c] && !child[c]->derive()) return false; n.slot[c].child = child[c] ? child[c]->record.get() : &VOID_SLOT->record; }
    bool ok = T.derive(n); for (auto& c : child) if (c) c->release(); return ok;
  }
  void release() { if (type == 1) record.reset(); else { free(node().fixed); free(node().opened); node().fixed = 0; node().opened = 0; for (auto& s : node().slot) s.child = 0; } }
  void payments(std::vector<const Tx*>& o) const { if (type == 1) o.push_back(&tx); else for (auto& c : child) if (c) c->payments(o); }
  int nodes() const { int k = type > 1; for (auto& c : child) if (c) k += c->nodes(); return k; }
  // A copy in which every slot with no kept payment below it is dead; null if nothing is kept
  std::shared_ptr<Occurrence> cut(const std::function<bool(const Tx&)>& keep) const {
    if (type == 1) return keep(tx) ? std::make_shared<Occurrence>(*this) : 0;
    auto x = std::make_shared<Occurrence>(); x->type = type; auto n = std::make_shared<NodeRecord>(node()); n->fixed = 0; n->opened = 0; x->record = n; bool any = false;
    for (int c = 0; c < 4; c++) if (child[c]) { x->child[c] = child[c]->cut(keep); n->slot[c].live = !!x->child[c]; any |= n->slot[c].live; }
    return any ? x : 0;
  }
};

// A tree with the body of its top. anchor is the length of the chain whose anchor is the top's port
struct Object {
  std::shared_ptr<Occurrence> top; u32 anchor = 0;
  std::shared_ptr<Body> body; std::vector<State> in;        // in: the inputs of the calls of Check, once it has passed
  Bytes log() const { Writer o; o.number(anchor, 4); top->write(o); return o.b; }
  Bytes body_wire() const { return top->type == 1 ? PAYMENT->wire((PaymentRecord&)*top->record, (PaymentBody&)*body) : NODE[top->type]->wire(top->node(), (NodeBody&)*body); }
  const u8* port() const { return top->type == 1 ? ((PaymentBody&)*body).leaf[0].ports() : &((NodeBody&)*body).message[0][64 * NODE[top->type]->subroots]; }
  // V on the log alone
  static std::optional<Object> derive(const Bytes& log) {
    Reader r{log.data(), log.data() + log.size()}; Object o; o.anchor = r.number(4); o.top = Occurrence::read(r);
    if (!o.top || r.p != r.end || !o.top->derive()) return {};
    return o;
  }
  // Check of the top's body, and the predicate on tops. 0 if both pass
  int check(const Bytes& wire, const Ledger& chain) {
    if (top->type == 1) { auto b = std::make_shared<PaymentBody>(); if (wire.size() != PAYMENT->wire_size()) return 256; PAYMENT->unwire((PaymentRecord&)*top->record, wire.data(), *b); body = b; }
    else { auto b = std::make_shared<NodeBody>(); if (!NODE[top->type]->unwire(top->node(), wire, *b)) return 256; body = b; }
    in.resize(top->record->kind->layout.calls);
    int bad = top->record->kind->check(*top->record, *body, in.data());
    return bad | (anchor > chain.height() || memcmp(port(), chain.anchor(anchor).data(), 64)) << 16;
  }
  std::optional<Object> cut(const std::function<bool(const Tx&)>& keep) const { Object o = *this; if (!(o.top = top->cut(keep))) return {}; return o; }
};

// The smallest type with f slots that admits the children
inline int type_for(const std::vector<const Object*>& c, int f) {
  for (int t : {TWO_PAYMENTS, TWO_NODES, ANY_TWO, ANY_ONE, FOUR}) { bool ok = NODE[t]->f == f; for (auto* x : c) ok &= NODE[t]->admits >> x->top->type & 1; if (ok) return t; }
  return 0;
}
// Merge: checked objects into the slots of a node of f slots, at the anchor named; free slots are void
inline std::optional<Object> merge(NodeProver& P, const Ledger& chain, const std::vector<const Object*>& c, int f, u32 anchor) {
  int type = type_for(c, f); if (!type || c.empty() || (int)c.size() > f) return {};
  Object o; o.anchor = anchor; o.top = std::make_shared<Occurrence>(); o.top->type = type; auto n = std::make_shared<NodeRecord>(); auto b = std::make_shared<NodeBody>(); o.top->record = n; o.body = b;
  static Held held[4]; static Body none;
  for (int i = 0; i < f; i++) { bool live = i < (int)c.size();
    held[i].record = live ? c[i]->top->record.get() : &VOID_SLOT->record; held[i].body = live ? c[i]->body.get() : &none; held[i].in = live ? c[i]->in.data() : 0;
    if (!chain.local(live ? c[i]->anchor : anchor, anchor, held[i].local)) return {};
    n->height = std::max(n->height, held[i].record->height + 1); if (live) o.top->child[i] = c[i]->top; }
  if (!P.prove(*NODE[type], *n, *b, held, chain.anchor(anchor).data())) return {};
  for (auto& s : n->slot) s.child = 0;
  return o;
}
// The merger runs Check on its own body before it merges again
inline int prepare(Object& o) { o.in.resize(o.top->record->kind->layout.calls); return o.top->record->kind->check(*o.top->record, *o.body, o.in.data()); }
