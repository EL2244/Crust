// terms.h: the verifier run on symbols. The values are nodes of a graph, and the channel records the events of the transcript.
// Two terms are one node when they are the same linear form in products, inverses and views of lanes. Lean's test of a program
// (agreeK) compares terms in that normal form. Here a random fingerprint of the form stands for it.
#pragma once
#include <unordered_map>
#include "verifier.h"

namespace wallet {
struct Node {
  enum Kind : u8 { CONSTANT, VIEW, SUM, PRODUCT, INVERSE, DECOMPOSITION } kind = CONSTANT;
  bool lanes_only = false;        // no product or inverse occurs in the form
  F constant, print;              // constant of the form, and fingerprint of the rest
  u32 lane[2] = {NO, NO}, half[2] = {0, 0};  // view: half[0] of lane[0] plus half[1] of lane[1]
  F own;                          // sum: own + sum c child
  Vec<std::pair<F, u32>> terms;   // also the basis of a decomposition
  u32 a = 0, b = 0;               // operands
  u32 split = NO;                 // the first of two lanes that hold this value, if a view reads it
  static constexpr u32 NO = ~0u;
};

class Terms {
 public:
  using Half = std::array<F, 64>;  // a linear map on one lane
  static constexpr u32 HINT_LANES = 1u << 30;  // lanes from here on belong to hints, two each
  Vec<Node> nodes;
  Vec<Half> halves;
  Vec<u32> hint_owner;
  Vec<u32> idle;  // factors of zero: Lean's test still looks them up, so they get wires that no row reads
  Map symbol;  // images of the bits of a symbol, for decompositions

  Terms() {
    constant(F());
    Half low;
    for (int i = 0; i < 64; i++) low[i] = F::bit(i);
    identity = intern(low);
  }
  static Terms*& current() {
    static Terms* t;
    return t;
  }
  u32 identity_half() const { return identity; }
  u32 owner(u32 lane) const { return hint_owner[(lane - HINT_LANES) / 2]; }

  u32 constant(const F& c) {
    Node n;
    n.constant = c, n.lanes_only = true;
    return put(std::move(n));
  }
  u32 lane(u32 l) { return view_node(l, identity, Node::NO, 0); }
  u32 sum(const Vec<std::pair<F, u32>>& terms, F own = F()) {
    Node n;
    n.kind = Node::SUM, n.lanes_only = true;
    for (auto [c, x] : terms) {
      if (nodes[x].kind == Node::SUM && nodes[x].terms.size() == 1) own += c * nodes[x].own, c *= nodes[x].terms[0].first, x = nodes[x].terms[0].second;
      if (nodes[x].kind == Node::CONSTANT) own += c * nodes[x].constant;
      else if (!c.zero()) n.terms.push_back({c, x}), n.constant += c * nodes[x].constant, n.print += c * nodes[x].print, n.lanes_only &= nodes[x].lanes_only;
    }
    n.own = own, n.constant += own;
    if (n.print.zero()) return constant(n.constant);
    if (n.terms.size() == 2 && own.zero()) {  // two views of one lane each are one view
      const Node &p = nodes[n.terms[0].second], &q = nodes[n.terms[1].second];
      if (single(p) && single(q) && p.lane[0] != q.lane[0]) return view_node(p.lane[0], scaled(n.terms[0].first, p.half[0]), q.lane[0], scaled(n.terms[1].first, q.half[0]));
    }
    return put(std::move(n));
  }
  u32 product(u32 a, u32 b) {
    if (!a != !b) idle.push_back(a + b);
    if (nodes[a].kind == Node::CONSTANT) return sum({{nodes[a].constant, b}});
    if (nodes[b].kind == Node::CONSTANT) return sum({{nodes[b].constant, a}});
    if (a > b) std::swap(a, b);
    Node n;
    n.kind = Node::PRODUCT, n.a = a, n.b = b, n.print = random(1, a, b);
    return put(std::move(n));
  }
  u32 inverse(u32 a) {
    if (nodes[a].kind == Node::CONSTANT) return constant(inv(nodes[a].constant));
    Node n;
    n.kind = Node::INVERSE, n.a = a, n.print = random(2, a, 0);
    return put(std::move(n));
  }
  u32 view(const Map& m, u32 x) {
    std::map<std::pair<u32, u32>, F> atoms;  // (lane, normal half) -> factor
    F c;
    if (nodes[x].lanes_only) c = m(nodes[x].constant), collect(x, F(1), atoms);
    else atoms[{split(x), identity}] = F(1), atoms[{split(x) + 1, identity}] = F(0, 1);
    Vec<std::pair<u32, u32>> parts;
    for (auto& [key, factor] : atoms)
      if (u32 h = factor.zero() ? Node::NO : composed(m, scaled(factor, key.second)); h != Node::NO) parts.push_back({key.first, h});
    Vec<std::pair<F, u32>> views;
    for (size_t i = 0; i < parts.size(); i++) {
      bool pair = i + 1 < parts.size() && parts[i].first != parts[i + 1].first;
      views.push_back({F(1), view_node(parts[i].first, parts[i].second, pair ? parts[i + 1].first : Node::NO, pair ? parts[i + 1].second : 0)});
      i += pair;
    }
    return sum(views, c);
  }
  u32 frob(u32 x, int j) {
    if (j == 0) return x;
    auto [it, fresh] = frobenius.try_emplace(j);
    if (fresh) it->second = Map([&](int i) { return wallet::frob(F::bit(i), j); });
    return view(it->second, x);
  }
  // Two lanes with the symbols of x over the basis; gives the first.
  u32 decompose(u32 x, const Vec<u32>& basis) {
    Node n;
    n.kind = Node::DECOMPOSITION, n.a = x, n.print = random(3, x, nodes.size());
    for (u32 b : basis) n.terms.push_back({F(1), b});
    return split(put(std::move(n)));
  }

 private:
  struct Hash {
    size_t operator()(const std::pair<F, F>& k) const { return k.first.lo * 0x9e3779b97f4a7c15 ^ k.first.hi ^ k.second.lo ^ k.second.hi * 31; }
  };
  using Index = std::unordered_map<std::pair<F, F>, u32, Hash>;
  Index by_form, by_content, products_of_maps, multiples;
  Vec<std::pair<u32, F>> normal;  // half = factor times a half whose first nonzero image is 1
  std::map<int, Map> frobenius;
  u32 identity;

  static F random(u64 kind, u64 a, u64 b) {
    u64 x[25] = {kind, a, b};
    keccak_f(x), hash_calls--;
    return F(x[0], x[1]);
  }
  static bool single(const Node& n) { return n.kind == Node::VIEW && n.lane[1] == Node::NO; }
  u32 put(Node&& n) {
    if (n.kind == Node::SUM && n.terms.size() == 1 && n.own.zero() && n.terms[0].first == F(1)) return n.terms[0].second;
    auto [it, fresh] = by_form.try_emplace({n.constant, n.print}, nodes.size());
    if (fresh) nodes.push_back(std::move(n));
    return it->second;
  }
  u32 intern(const Half& h) {
    F key;
    for (const F& x : h) key = (key + x + F(1, 1)) * THETA * CANTOR[15] + F(x.hi, key.hi);
    auto [it, fresh] = by_content.try_emplace({key, h[0]}, halves.size());
    u32 id = it->second;
    if (!fresh) return id;
    halves.push_back(h), normal.push_back({id, F(1)});
    F lead = *std::find_if(h.begin(), h.end(), [](const F& x) { return !x.zero(); });
    if (lead != F(1)) {
      u32 base = scaled(inv(lead), id);
      normal[id] = {base, lead};
    }
    return id;
  }
  u32 scaled(const F& c, u32 half) {
    if (c == F(1)) return half;
    if (auto it = multiples.find({c, F(half)}); it != multiples.end()) return it->second;
    Half h = halves[half];
    for (F& x : h) x *= c;
    u32 id = intern(h);
    return multiples[{c, F(half)}] = id;
  }
  u32 composed(const Map& m, u32 half) {  // NO if the composition is zero
    if (auto it = products_of_maps.find({m.key, F(half)}); it != products_of_maps.end()) return it->second;
    Half h = halves[half];
    bool zero = true;
    for (F& x : h) x = m(x), zero &= x.zero();
    u32 id = zero ? Node::NO : intern(h);
    return products_of_maps[{m.key, F(half)}] = id;
  }
  u32 view_node(u32 l0, u32 h0, u32 l1, u32 h1) {
    Node n;
    n.kind = Node::VIEW, n.lanes_only = true, n.lane[0] = l0, n.half[0] = h0, n.lane[1] = l1, n.half[1] = h1;
    for (int i = 0; i < 2 && n.lane[i] != Node::NO; i++) n.print += normal[n.half[i]].second * atom(n.lane[i], normal[n.half[i]].first);
    return put(std::move(n));
  }
  F atom(u32 lane, u32 half) {
    u64 a = (u64(lane) << 32 | half) * 0x9e3779b97f4a7c15, b = a ^ a >> 31;
    auto mix = [](u64 z) { return z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9, z = (z ^ z >> 27) * 0x94d049bb133111eb, z ^ z >> 31; };
    return F(mix(a), mix(mix(b) + 1));
  }
  void collect(u32 x, const F& c, std::map<std::pair<u32, u32>, F>& atoms) {
    const Node& n = nodes[x];
    for (int i = 0; i < 2 && n.lane[i] != Node::NO; i++) atoms[{n.lane[i], normal[n.half[i]].first}] += c * normal[n.half[i]].second;
    for (auto& [d, y] : n.terms) collect(y, c * d, atoms);
  }
  u32 split(u32 x) {
    if (nodes[x].split == Node::NO) nodes[x].split = HINT_LANES + 2 * hint_owner.size(), hint_owner.push_back(x);
    return nodes[x].split;
  }
};

// A value of the verifier: a node of the current graph.
struct Term {
  u32 id = 0;
  Term() = default;
  explicit Term(const F& c) : id(Terms::current()->constant(c)) {}
  static Term node(u32 id) {
    Term t;
    return t.id = id, t;
  }
};
inline Term operator+(Term a, Term b) { return Term::node(Terms::current()->sum({{F(1), a.id}, {F(1), b.id}})); }
inline Term operator*(Term a, Term b) { return Term::node(Terms::current()->product(a.id, b.id)); }
inline Term scale(const F& c, Term x) { return Term::node(Terms::current()->sum({{c, x.id}})); }
inline Term frob(Term x, int j) { return Term::node(Terms::current()->frob(x.id, j)); }
inline Term view(const Map& m, Term x) { return Term::node(Terms::current()->view(m, x.id)); }
inline Term inverse(Term x) { return Term::node(Terms::current()->inverse(x.id)); }
inline Term sum(const Vec<Term>& v) { return Term::node(Terms::current()->sum(table(v.size(), [&](int i) { return std::pair(F(1), v[i].id); }))); }

// An event of the transcript, as in Lean's KeccakPrograms.HI. Variables are numbered in the order in which events make them.
struct Event {
  enum Kind { CAP, STATEMENT, STEP, SEED, COLUMN, CHAIN } kind;
  int lanes = 0;       // lanes read; of a column, its words
  int bytes = 0;       // that a step reads for them
  bool nonce = false;  // the step ends a message
  int number = 0;      // of a step or seed; of a column, its stratum
  int shift = 0, bits = 0;
  u32 position = 0;  // the variable that holds a column's point
};

// What the verifier does: events, then equations on their variables.
struct Trace {
  Terms terms;
  Digest start{};
  int public_words = 4, head_words = 0, domain = 0;
  int column_key = 0;     // a column may start with this many words of the head, which the record does not repeat
  Digest chain_start{};  // chains of calls over public data come first; their digests are the words after the public ones
  Vec<Event> events;
  Vec<u32> zero, nonzero;
  u32 variables = 0;
};

struct TermChannel {
  using Value = Term;
  const Format& f;
  Trace& trace;
  int steps = 0;

  TermChannel(const Circuit& c, Trace& t) : f(c.format), trace(t) {
    Terms::current() = &t.terms;
    t.start = c.digest, t.public_words = 4 + f.extra_words, t.head_words = f.head_words(), t.domain = f.domain;
  }
  Vec<Term> variables(int n) { return table(n, [&](int) { return Term::node(trace.terms.lane(trace.variables++)); }); }
  // A chain of calls from 'start', each on 16 lanes of the record, with tag_index + 2^16 i as the index of call i. Gives the lanes read.
  Vec<Term> chain(const Digest& start, int calls, int tag_index) {
    trace.chain_start = start, trace.public_words -= 4;
    trace.events.push_back({Event::CHAIN, calls, 0, false, tag_index});
    return variables(MESSAGE_LANES * calls);
  }
  Vec<Term> head() {
    for (int left = f.cap_words(); left > 0; left -= MESSAGE_LANES) trace.events.push_back({Event::CAP, std::min<int>(left, MESSAGE_LANES), 0, false, steps++});
    trace.events.push_back({Event::STATEMENT, f.head_words()});
    return variables(f.head_words());
  }
  Step<Term> step(int bytes, int lag) {
    Step<Term> y;
    int calls = Format::calls_for((bytes + 7) / 8) + lag, spare = -bytes & 7;
    for (int j = 0; j < calls; j++) {
      int here = std::clamp(bytes - 8 * MESSAGE_LANES * j, 0, 8 * MESSAGE_LANES), lanes = (here + 7) / 8;
      trace.events.push_back({Event::STEP, lanes, here, j + 1 == calls, steps++});
      append(y.lanes, variables(lanes));
      variables(j + 1 == calls);
      y.answer = variables(25);
    }
    if (spare) check(view(Map([&](int i) { return i < 64 - 8 * spare ? F() : F::bit(i); }), y.lanes.back()), "filler");
    return y;
  }
  Vec<Term> seed(int j) {
    trace.events.push_back({Event::SEED, 0, 0, false, j});
    return variables(25);
  }
  Vec<Term> column(int stratum, Term lane, int shift) {
    trace.events.push_back({Event::COLUMN, f.column_words(), 0, false, stratum, shift, f.stratum_bits(), trace.terms.nodes[lane.id].lane[0]});
    return variables(f.column_words());
  }
  Vec<Term> decompose(Term t, const Vec<Term>& basis, const Map& symbol) {
    trace.terms.symbol = symbol;
    u32 l = trace.terms.decompose(t.id, table(basis.size(), [&](int i) { return basis[i].id; }));
    return {Term::node(trace.terms.lane(l)), Term::node(trace.terms.lane(l + 1))};
  }
  void check(Term t, const char* name) {
    if (skip != name) trace.zero.push_back(t.id);
  }
  void nonzero(Term t, const char* name) {
    if (skip != name) trace.nonzero.push_back(inverse(t).id);
  }
  void finish() {}
  std::string skip;  // a test may leave out the checks of this name
};
}  // namespace wallet
