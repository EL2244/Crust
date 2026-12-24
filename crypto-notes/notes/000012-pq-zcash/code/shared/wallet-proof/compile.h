// compile.h: turns a trace into a program, and into the advice with which Lean's tests read the program.
// The advice is an op list on registers (KeccakPrograms.HI) and a script that names, for each op, the lanes or wires that answer it.
#pragma once
#include <deque>
#include <set>
#include "program.h"
#include "terms.h"

namespace wallet {
// Chooses the values to commit as hints, so that no wire has more than this many products below it.
class DepthLimit {
 public:
  Vec<u8> committed, depth;  // depth before a node is committed

  DepthLimit(const Vec<Node>& nodes, const Vec<u8>& live, Vec<u8> forced, int limit) : committed(forced), depth(nodes.size()), nodes(nodes), live(live), limit(limit) {
    while (!fits()) cut();
    for (u32 n = 0; n < nodes.size(); n++)  // later cuts may have made earlier ones needless
      if (committed[n] && !forced[n]) committed[n] = 0, committed[n] = !fits();
    fits();
  }
  int seen(u32 n) const { return committed[n] || nodes[n].kind == Node::INVERSE ? 0 : depth[n]; }

 private:
  const Vec<Node>& nodes;
  const Vec<u8>& live;
  int limit;

  template <class Fn>
  void operands(u32 n, Fn f) const {  // f(child, products between it and n)
    const Node& x = nodes[n];
    if (x.kind == Node::SUM)
      for (auto& t : x.terms) f(t.second, 0);
    if (x.kind == Node::PRODUCT) f(x.a, 1), f(x.b, 1);
    if (x.kind == Node::INVERSE) f(x.a, 1);
  }
  bool fits() {
    bool ok = true;
    for (u32 n = 0; n < nodes.size(); n++) {
      if (!live[n]) continue;
      int d = 0;
      operands(n, [&](u32 c, int w) { d = std::max(d, seen(c) + w); });
      depth[n] = std::min(d, 250), ok &= d <= limit;
    }
    return ok;
  }
  // Commits a smallest set of nodes that meets every longest path into the nodes that first pass the limit, as late as possible.
  void cut() {
    struct Edge { u32 to; int room; };
    Vec<Edge> edges;
    Vec<Vec<u32>> out(2);  // vertex 0 is the source and 1 the sink; a node has an entry and an exit
    Vec<u32> entry(nodes.size()), members;
    auto link = [&](u32 a, u32 b, int room) {
      out[a].push_back(edges.size()), edges.push_back({b, room});
      out[b].push_back(edges.size()), edges.push_back({a, 0});
    };
    const int wide = 1 << 30;
    for (u32 n = nodes.size(); n--;) {
      bool over = live[n] && depth[n] == limit + 1 && nodes[n].kind != Node::SUM;
      if (!over && !entry[n]) continue;
      bool first = true;
      operands(n, [&](u32 c, int w) {
        if (!seen(c) || seen(c) + w != depth[n]) return;
        if (!entry[c]) entry[c] = out.size(), out.resize(out.size() + 2), link(entry[c], entry[c] + 1, 1), members.push_back(c);
        link(entry[c] + 1, over ? 1 : entry[n], wide), first = false;
      });
      if (first) link(0, entry[n], wide);
    }
    Vec<int> level;
    auto search = [&] {
      level.assign(out.size(), -1), level[0] = 0;
      std::deque<u32> queue{0};
      for (; !queue.empty(); queue.pop_front())
        for (u32 e : out[queue.front()])
          if (edges[e].room && level[edges[e].to] < 0) level[edges[e].to] = level[queue.front()] + 1, queue.push_back(edges[e].to);
      return level[1] >= 0;
    };
    while (search()) {  // Dinic's algorithm; every path carries one unit
      Vec<u32> next(out.size()), path;
      for (u32 v = 0;;) {
        if (v == 1) {
          for (u32 e : path) edges[e].room--, edges[e ^ 1].room++;
          path.clear(), v = 0;
        }
        while (next[v] < out[v].size() && !(edges[out[v][next[v]]].room && level[edges[out[v][next[v]]].to] == level[v] + 1)) next[v]++;
        if (next[v] < out[v].size()) path.push_back(out[v][next[v]]), v = edges[path.back()].to;
        else if (path.empty()) break;
        else level[v] = -1, v = edges[path.back() ^ 1].to, path.pop_back();
      }
    }
    Vec<u8> reaches(out.size());  // the sink, in the residual graph
    Vec<u32> stack{1};
    for (reaches[1] = 1; !stack.empty();) {
      u32 v = stack.back();
      stack.pop_back();
      for (u32 e : out[v])
        if (edges[e ^ 1].room && !reaches[edges[e].to]) reaches[edges[e].to] = 1, stack.push_back(edges[e].to);
    }
    for (u32 c : members)
      if (reaches[entry[c] + 1] && !reaches[entry[c]]) committed[c] = 1;
  }
};

class Compiler {
 public:
  Program program;
  Vec<u64> advice;  // levels - 1, further blocks of a column, place of the first root; the op list; the script; further maps

  Compiler(Trace& trace, int depth, int hints = 0) : trace(trace), nodes(trace.terms.nodes), hints(hints) {
    constant(F()), map(trace.terms.identity_half(), HIGH);
    program.public_words = trace.public_words, program.depth = depth;
    for (const Event& e : trace.events) program.calls += e.kind == Event::STATEMENT ? 0 : e.kind == Event::CHAIN ? e.lanes : e.kind == Event::COLUMN ? blocks(e) + e.bits / 2 : 1;
    lay_out();
    arithmetic(depth);
    program.record_bytes = at_byte;
    const Event& last = trace.events.back();
    advice = {u64(last.bits / 2 - 1), u64(blocks(last) - 1), u64(trace.head_words / 4), op_count};
    append(advice, ops), advice.push_back(answers), append(advice, script);
    std::set<u32> unread;  // maps of views that got no wire
    for (u32 n = 0; n < nodes.size(); n++)
      for (int i = 0; i < 2 && wire[n] == NONE; i++)
        if (nodes[n].lane[i] != Node::NO) unread.insert(nodes[n].half[i]);
    advice.push_back(unread.size());
    for (u32 h : unread)
      for (const F& x : trace.terms.halves[h]) advice.insert(advice.end(), {x.lo, x.hi});
  }

 private:
  enum Op : u64 { CAP, STATEMENT, STEP, SEED, COLUMN, FORM, DOT, ENFORCE, DIVIDE, INPUT, SPLIT };
  enum Part : u64 { LOW_LANE, HIGH_LANE, WIRE, PRODUCT };  // parts of a form in the script
  struct Piece { u64 part, a, b = 0; };
  static constexpr u32 NONE = ~0u, HIGH = ~1u;  // HIGH: the identity on the high lane
  static constexpr u64 ZERO = 1ull << 40;       // a register that does not exist reads as zero

  Trace& trace;
  Vec<Node>& nodes;
  int hints;  // at least this many
  Vec<u64> ops, script;
  u64 op_count = 0, answers = 0, registers = 0;
  u32 at_byte = 0, slot = 0;
  bool half_row = false;
  Vec<u32> variable_lane, cap;
  Vec<std::array<u64, 3>> nonces;  // tag, view and register
  std::map<F, u32> constant_index;
  std::map<std::pair<u32, u32>, u32> map_index;
  std::map<std::array<F, 128>, u32> map_by_content;
  std::map<std::array<u32, 5>, u32> view_index;

  static int blocks(const Event& e) { return 1 + (e.lanes - 5) / MESSAGE_LANES; }
  u32 constant(const F& c) {
    auto [it, fresh] = constant_index.try_emplace(c, program.constants.size());
    if (fresh) program.constants.push_back(c);
    return it->second;
  }
  u32 map(const std::function<F(int)>& image) {
    LinearMap m = LinearMap::of(image);
    auto [it, fresh] = map_by_content.try_emplace(m.image, program.maps.size() / 128);
    if (fresh) program.maps.insert(program.maps.end(), m.image.begin(), m.image.end());
    if (it->second >= 2048) throw std::runtime_error("too many maps");
    return it->second;
  }
  u32 map(u32 low, u32 high) {
    if (low == trace.terms.identity_half() && high == NONE) high = HIGH;
    auto [it, fresh] = map_index.try_emplace({low, high});
    if (fresh) it->second = map([&](int i) { return i < 64 ? trace.terms.halves[low][i] : high == NONE ? F() : high == HIGH ? F::bit(i) : trace.terms.halves[high][i - 64]; });
    return it->second;
  }
  u32 put(const Wire& w) { return program.wires.push_back(w), program.wires.size() - 1; }
  u32 view_wire(u32 map, std::array<u32, 4> lane) {
    auto [it, fresh] = view_index.try_emplace({map, lane[0], lane[1], lane[2], lane[3]});
    if (!fresh) return it->second;
    Wire w;
    w.map = map, memcpy(w.lane, lane.data(), 16);
    return it->second = put(w);
  }
  u32 sum_wire(const F& c, const Vec<std::pair<u32, F>>& linear, const Vec<Product>& products) {
    Wire w;
    w.type = Wire::SUM, w.k = constant(c);
    w.first_plain = program.plain.size(), w.first_scaled = program.scaled.size(), w.first_product = program.products.size();
    for (auto& [x, d] : linear) {
      if (d == F(1)) program.plain.push_back(x), w.plain++;
      else program.scaled.push_back({x, constant(d)}), w.scaled++;
      w.depth = std::max(w.depth, program.wires[x].depth);
    }
    for (auto& p : products) program.products.push_back(p), w.products++, w.depth = std::max<int>(w.depth, 1 + std::max(program.wires[p.u].depth, program.wires[p.v].depth));
    return put(w);
  }
  u32 hint_wire(u8 op, u32 source) {
    Wire w;
    w.type = Wire::HINT, w.op = op, w.source = source, w.lane[0] = program.hint_lane(program.hints++), w.lane[2] = w.lane[0] + 2;
    return put(w);
  }
  void zero(u32 wire) { program.zero.push_back(wire); }
  void lane_op(u32 type, u32 d, u32 a, u32 b, u64 c) { program.ops.push_back({type, d, a, b, c}); }
  void read(u32 lane, int bytes) { lane_op(LaneOp::READ, lane, at_byte, NO_LANE, bytes), at_byte += bytes; }
  void fixed(u32 d, u32 a, u64 c) {  // the row d = a + c; two of them share an entry
    if ((half_row = !half_row)) return program.fixed.push_back({{d, a, NO_LANE, NO_LANE, NO_LANE, NO_LANE}, {}, F(c)});
    FixedRow& r = program.fixed.back();
    r.lane[2] = d, r.lane[3] = a, r.value.hi = c;
  }
  void tie(u32 d, u32 a, u64 c) { lane_op(LaneOp::XOR, d, a, NO_LANE, c), fixed(d, a, c); }
  void call(u32 s) { lane_op(LaneOp::CALL, s, 0, 0, 0); }

  void op(std::initializer_list<u64> words) { ops.insert(ops.end(), words), op_count++; }
  void answer(u64 c, const Vec<Piece>& form = {}) {
    script.insert(script.end(), {c, form.size()}), answers++;
    for (auto& p : form) script.insert(script.end(), {p.part, p.a, p.b});
  }
  void lane_list(int read, u64 tag_lane, bool nonce) {  // lanes 4..24 of a step: (0, 0) if read, else (1, constant)
    for (int l = 4; l < 25; l++) {
      bool free = l - 4 < read || (l == TAG_LANE && nonce);
      ops.insert(ops.end(), {u64(!free), !free && l == TAG_LANE ? tag_lane : 0});
    }
  }

  // Hash calls: lane ops, fixed rows, and the wires that test tags and paths.
  void lay_out() {
    Vec<const Event*> caps;
    Vec<u32> chain_ends;
    u32 state = NONE, first_step = NONE, digest_at = 0, first_cap = 0;
    for (const Event& e : trace.events) {
      if (e.kind == Event::CHAIN) {  // its data follow the public words in the record
        at_byte = std::max<u32>(at_byte, 8 * trace.public_words);
        for (int i = 0; i < e.lanes; i++, slot++) {
          for (int l = 0; l < 4; l++) tie(in_lane(slot, l), i ? out_lane(slot - 1, l) : NO_LANE, i ? 0 : trace.chain_start[l]);
          for (int l = 4; l < TAG_LANE; l++) read(in_lane(slot, l), 8), variable_lane.push_back(in_lane(slot, l));
          for (int l = TAG_LANE; l < 25; l++) tie(in_lane(slot, l), NO_LANE, l == TAG_LANE ? tag(0, 0, e.number | i << 16) : 0);
          call(slot);
        }
        chain_ends.push_back(slot - 1), first_cap = slot;
      } else if (e.kind == Event::CAP) {
        op({CAP}), lane_list(e.lanes, own_tag(STEP_KIND, e.number), false);
        for (int i = 0; i < e.lanes; i++) cap.push_back(in_lane(slot, 4 + i)), answer(cap.back());
        answer(slot++), caps.push_back(&e);
      } else if (e.kind == Event::STATEMENT) {
        op({STATEMENT, u64(e.lanes)});
        for (int i = 0, chained; i < e.lanes; i++) {
          if (chained = i - trace.public_words, chained >= 0 && chained < 4 * int(chain_ends.size())) tie(cap[i], out_lane(chain_ends[chained / 4], chained % 4), 0);
          else if (chained < 0 && !chain_ends.empty()) lane_op(LaneOp::READ, cap[i], 8 * i, NO_LANE, 8);
          else read(cap[i], 8);
          variable_lane.push_back(cap[i]);
        }
        for (int i = 0; i < trace.public_words; i++) {
          Wire w;
          w.type = Wire::PUBLIC, w.k = i;
          u32 lane = view_wire(0, {cap[i], NO_LANE, NO_LANE, NO_LANE});
          zero(sum_wire(F(), {{lane, F(1)}, {put(w), F(1)}}, {}));
        }
        first_step = slot, digest_at = at_byte;
        for (int l = 0; l < 4; l++) read(in_lane(slot, l), 8), answer(0, {{LOW_LANE, in_lane(slot, l)}});
      } else if (e.kind == Event::STEP) {
        for (int l = 0; l < 4 && state == NONE && slot != first_step; l++) tie(in_lane(slot, l), in_lane(first_step, l), 0);  // a squeeze came first
        step(e, state), state = slot++;
      } else if (e.kind == Event::SEED) {
        op({SEED});
        for (int l = 0; l < 25; l++) {
          u64 c = l == TAG_LANE ? own_tag(wallet::SEED, e.number) : 0;
          if (l >= 4 || slot != first_step) tie(in_lane(slot, l), l < 4 ? in_lane(first_step, l) : NO_LANE, c);
          variable_lane.push_back(out_lane(slot, l));
          if (l >= 4) ops.push_back(c);
        }
        call(slot), answer(slot++);
      } else {
        column(e);
      }
    }
    for (u32 s = 0; s < caps.size(); s++) {  // the roots are known now
      u32 c = first_cap + s;
      for (int l = 0; l < 4; l++) tie(in_lane(c, l), s ? out_lane(c - 1, l) : NO_LANE, s ? 0 : trace.start[l]);
      for (int l = 4 + caps[s]->lanes; l < 25; l++) tie(in_lane(c, l), NO_LANE, l == TAG_LANE ? own_tag(STEP_KIND, caps[s]->number) : 0);
      call(c);
    }
    u32 last = first_cap + caps.size() - 1;
    for (int l = 0; l < 4; l++) lane_op(LaneOp::COMPARE, 0, out_lane(last, l), digest_at + 8 * l, 0), fixed(in_lane(first_step, l), out_lane(last, l), 0);
    registers = variable_lane.size();
  }
  static constexpr u64 STEP_KIND = wallet::STEP;
  u64 own_tag(u64 kind, u64 number, u64 index = 0) const { return tag(kind + 16 * trace.domain, number, index); }
  void step(const Event& e, u32 state) {
    u64 t = own_tag(STEP_KIND, e.number);
    op({STEP}), lane_list(e.lanes, t, e.nonce);
    for (int l = 0; l < 4 && state != NONE; l++) tie(in_lane(slot, l), out_lane(state, l), 0);
    for (int l = 4; l < 25; l++) {
      u32 lane = in_lane(slot, l);
      bool nonce = l == TAG_LANE && e.nonce;
      if (l - 4 < e.lanes) read(lane, std::min(8, e.bytes - 8 * (l - 4)));
      else if (nonce) read(lane, Format::NONCE_BYTES), lane_op(LaneOp::XOR, lane, lane, NO_LANE, t);
      else tie(lane, NO_LANE, l == TAG_LANE ? t : 0);
      if (l - 4 < e.lanes || nonce) variable_lane.push_back(lane), answer(lane);
    }
    u32 above = map([](int i) { return i >= 32 && i < 64 ? F::bit(i) : F(); });  // the tag without its nonce
    if (e.nonce) zero(sum_wire(F(t), {{view_wire(above, {in_lane(slot, TAG_LANE), NO_LANE, NO_LANE, NO_LANE}), F(1)}}, {}));
    ops.insert(ops.end(), {u64(e.nonce), 2 * above, t});
    if (e.nonce) nonces.push_back({t, 2 * above, variable_lane.size() - 1});
    call(slot), answer(slot);
    for (int l = 0; l < 25; l++) variable_lane.push_back(out_lane(slot, l));
  }
  // The tag of a column or node at this height holds bits of the point.
  void tag_lane(const Event& e, u64 kind, int height) {
    int from = e.shift + 2 * height, count = e.bits - 2 * height;
    u64 t = own_tag(kind, height, u64(e.number) << count);
    u32 lane = in_lane(slot, TAG_LANE), p = variable_lane[e.position];
    u32 m = map([&](int i) { return i < 64 ? F::bit(i) : i - 64 >= from && i - 64 < from + count ? F::bit(i - 64 - from) : F(); });
    lane_op(LaneOp::BITS, lane, p, from | count << 8, t);
    zero(sum_wire(F(t), {{view_wire(m, {lane, NO_LANE, p, NO_LANE}), F(1)}}, {}));
    ops.insert(ops.end(), {m, t}), answer(lane);
  }
  u32 bit_wire(const Event& e, int i) {
    u32 m = map([&](int j) { return F(j == e.shift + i); });
    ops.push_back(2 * m);
    return view_wire(m, {variable_lane[e.position], NO_LANE, NO_LANE, NO_LANE});
  }
  u32 pair(u32 a, u32 b) { return view_wire(0, {a, b, a + 2, b + 2}); }  // lanes a, a + 1 xor lanes b, b + 1
  void column(const Event& e) {
    int levels = e.bits / 2, top = e.bits % 2, root = (e.number << top) + trace.head_words / 4;
    u32 p = variable_lane[e.position], first = slot;
    op({COLUMN, u64(e.number), u64(e.shift), u64(e.bits), e.position, u64(e.lanes)});
    for (int i = 0; i < e.lanes; i++) {  // 20 words in the first call, then 16 a call
      int j = std::max(0, (i - 4) / MESSAGE_LANES);
      u32 lane = in_lane(first + j, i - MESSAGE_LANES * j);
      if (i < trace.column_key) lane_op(LaneOp::XOR, lane, cap[i], NO_LANE, 0);
      else read(lane, 8);
      variable_lane.push_back(lane), answer(lane);
    }
    tag_lane(e, wallet::COLUMN, 0);
    for (int j = 0; j < blocks(e); j++, slot++) {
      for (int l = 0; l < 4 && j; l++) tie(in_lane(slot, l), out_lane(slot - 1, l), 0);
      for (int l = std::min<int>(e.lanes - MESSAGE_LANES * j, TAG_LANE); l < 25; l++)
        if (l != TAG_LANE) tie(in_lane(slot, l), NO_LANE, 0);
      if (j) tie(in_lane(slot, TAG_LANE), in_lane(first, TAG_LANE), u64(j) << 40);
      call(slot), answer(slot);
    }
    ops.push_back(levels);
    for (int h = 0; h < levels; h++, slot++) {
      auto c = [&](int l) { return in_lane(slot, l); };
      for (int l = 0; l < 25; l++) {
        if (l < 4) lane_op(LaneOp::XOR, c(l), out_lane(slot - 1, l), NO_LANE, 0);
        else if (l < 16) read(c(l), 8);
        else if (l != TAG_LANE) tie(c(l), NO_LANE, 0);
        if (l < 16) answer(c(l));
      }
      for (int i = 0; i < 4; i++) lane_op(LaneOp::SWAP, c(i < 2 ? 8 * i : 4 * i - 8), p, c(i < 2 ? 8 * i + 4 : 4 * i), e.shift + 2 * h + i / 2);
      u32 b0 = bit_wire(e, 2 * h), b1 = bit_wire(e, 2 * h + 1);
      tag_lane(e, NODE, h + 1);
      for (int o : {0, 2}) {  // the child at the place that the two bits name is the digest below
        u32 lower = sum_wire(F(), {}, {{b0, pair(c(o), c(o + 4))}}), upper = pair(c(o + 8), c(o + 12));
        u32 both = sum_wire(F(), {{lower, F(1)}, {pair(c(o), c(o + 8)), F(1)}}, {{b0, upper}});
        zero(sum_wire(F(), {{lower, F(1)}, {pair(c(o), out_lane(slot - 1, o)), F(1)}}, {{b1, both}}));
        answer(0, {{WIRE, lower}, {LOW_LANE, c(o)}, {HIGH_LANE, c(o + 1)}});
        answer(0, {{PRODUCT, b0, upper}, {LOW_LANE, c(o + 8)}, {HIGH_LANE, c(o + 9)}});
        answer(0, {{WIRE, both}});
      }
      call(slot), answer(slot);
    }
    ops.insert(ops.end(), {u64(root), u64(top)});
    const u32* r = &cap[4 * root];
    if (!top) {
      for (int l = 0; l < 4; l++) tie(r[l], out_lane(slot - 1, l), 0);
      return ops.push_back(0);
    }
    for (int l = 0; l < 4; l++) lane_op(LaneOp::XOR, r[l], out_lane(slot - 1, l), NO_LANE, 0);
    for (int l = 4; l < 8; l++) read(r[l], 8);
    lane_op(LaneOp::SWAP, r[0], p, r[4], e.shift + 2 * levels);
    u32 b = bit_wire(e, 2 * levels);
    for (int o : {0, 2}) zero(sum_wire(F(), {{pair(r[o], out_lane(slot - 1, o)), F(1)}}, {{b, pair(r[o], r[o + 4])}}));
  }

  // Field arithmetic.
  Vec<u8> own_wire;
  Vec<u32> wire;           // the wire that others read: the hint, if the node is committed
  Vec<u64> value;          // and its register
  Vec<u64> hint_register;  // of the first lane, by hint of the trace
  Vec<u32> hint_lane;
  u64 one = ZERO;

  u32 lane_of(u32 v) { return v < Terms::HINT_LANES ? variable_lane[v] : hint_lane[(v - Terms::HINT_LANES) / 2] + v % 2 * 2; }
  u64 register_of(u32 v) { return v < Terms::HINT_LANES ? v : hint_register[(v - Terms::HINT_LANES) / 2] + v % 2; }
  u64 form(const F& c, const Vec<std::array<u64, 4>>& terms) {  // (factor, view, register)
    op({FORM, c.lo, c.hi, terms.size()});
    for (auto& t : terms) ops.insert(ops.end(), t.begin(), t.end());
    return registers++;
  }
  u64 dot(u64 a, u64 b, const Vec<Piece>& result) { return op({DOT, 1, a, b, ZERO}), answer(0, result), registers++; }
  u64 copy(u64 a, const Vec<Piece>& result) { return op({DOT, 0, a}), answer(0, result), registers++; }

  struct Flat {
    F constant;
    std::map<u32, F> linear;  // by node
    Vec<u32> products;
  };
  void flatten(u32 n, const F& c, Flat& s, bool root) {
    const Node& x = nodes[n];
    if (own_wire[n] && !root) s.linear[n] += c;
    else if (x.kind == Node::PRODUCT) s.products.push_back(n);
    else {
      s.constant += c * (x.kind == Node::SUM ? x.own : x.constant);
      for (auto& [d, y] : x.terms) flatten(y, c * d, s, false);
    }
  }
  // The wire of a sum or product, and the register of its form, with products as atoms.
  std::pair<u32, u64> sum_of(u32 n, bool root) {
    Flat s;
    flatten(n, F(1), s, root);
    Vec<std::pair<u32, F>> linear;
    Vec<Product> products;
    Vec<std::array<u64, 4>> terms;
    for (auto& [y, c] : s.linear)
      if (!c.zero()) linear.push_back({wire[y], c}), terms.push_back({c.lo, c.hi, 0, value[y]});
    for (u32 y : s.products) {
      u32 a = nodes[y].a, b = nodes[y].b;
      products.push_back({wire[a], wire[b]}), terms.push_back({1, 0, 0, dot(value[a], value[b], {{PRODUCT, wire[a], wire[b]}})});
    }
    return {sum_wire(s.constant, linear, products), form(s.constant, terms)};
  }
  void split(u32 n, u32 hint) {  // the two lanes of a hint become registers
    u32 h = (nodes[n].split - Terms::HINT_LANES) / 2;
    hint_lane[h] = program.wires[hint].lane[0], hint_register[h] = registers, registers += 2;
    if (nodes[n].kind == Node::DECOMPOSITION) op({INPUT}), answer(hint_lane[h]), op({INPUT}), answer(hint_lane[h] + 2);
    else op({SPLIT, value[n]}), answer(hint_lane[h]);
  }
  // Fills up to the number of hints asked for, with the values that enter the most products.
  void commit_more(Vec<u8>& committed, const Vec<u8>& depth, const Vec<u8>& tested, const Vec<u8>& live) {
    Vec<u32> products(nodes.size()), order;
    int have = 0;
    for (u32 n = 0; n < nodes.size(); n++) {
      if (!live[n]) continue;
      have += committed[n] || nodes[n].kind == Node::INVERSE || nodes[n].kind == Node::DECOMPOSITION;
      if (nodes[n].kind == Node::PRODUCT && tested[n]) products[nodes[n].a]++, products[nodes[n].b]++;
    }
    for (u32 n = 0; n < nodes.size(); n++)
      if (products[n] && depth[n] && !committed[n] && (nodes[n].kind == Node::SUM || nodes[n].kind == Node::PRODUCT)) order.push_back(n);
    std::stable_sort(order.begin(), order.end(), [&](u32 a, u32 b) { return products[a] > products[b]; });
    for (u32 i = 0; i < order.size() && have < hints; i++) committed[order[i]] = 1, have++;
  }
  void arithmetic(int depth) {
    size_t count = nodes.size();
    Vec<u8> live(count), tested(count), viewed(count), operand(count), multiplied(count);  // tested: some row depends on it
    Vec<u32> uses(count);
    for (u32 n : trace.zero) live[n] = tested[n] = 1, uses[n]++;
    for (u32 n : trace.nonzero) live[n] = 1;
    for (u32 n : trace.terms.idle)
      if (!nodes[n].lanes_only) live[n] = operand[n] = 1;
    for (u32 n = count; n--;) {
      const Node& x = nodes[n];
      if (!live[n]) continue;
      tested[n] |= viewed[n] || x.kind == Node::INVERSE;
      for (u32 l : x.lane)
        if (l != Node::NO && l >= Terms::HINT_LANES) live[trace.terms.owner(l)] = viewed[trace.terms.owner(l)] = 1;
      for (auto& t : x.terms) live[t.second] = 1, tested[t.second] |= tested[n], operand[t.second] |= x.kind == Node::DECOMPOSITION;
      if (x.kind >= Node::PRODUCT) live[x.a] = operand[x.a] = 1, tested[x.a] |= tested[n];
      if (x.kind == Node::PRODUCT) live[x.b] = operand[x.b] = 1, tested[x.b] |= tested[n];
    }
    Vec<u8> forced(count);
    for (u32 n = 0; n < count; n++) forced[n] = viewed[n] && nodes[n].kind <= Node::PRODUCT;
    DepthLimit limit(nodes, tested, forced, depth);
    Vec<u8> committed = limit.committed, read(count);
    commit_more(committed, limit.depth, tested, live);
    own_wire.assign(count, 0);
    for (u32 n = count; n--;) {  // a sum or product gets its own wire if it is shared, multiplied or committed
      const Node& x = nodes[n];
      if (!live[n]) continue;
      read[n] = operand[n] || uses[n];
      bool alone = x.kind == Node::SUM ? x.terms.size() == 1 || uses[n] <= 1 : x.kind == Node::PRODUCT ? uses[n] <= 1 && !multiplied[n] : x.kind == Node::CONSTANT;
      own_wire[n] = operand[n] || committed[n] || !alone;
      if (x.kind == Node::SUM)
        for (auto& [c, y] : x.terms) uses[y] += own_wire[n] ? 1 : uses[n], multiplied[y] |= c != F(1) || (!own_wire[n] && multiplied[n]);
    }
    wire.assign(count, NONE), value.assign(count, ZERO);
    hint_lane.resize(trace.terms.hint_owner.size()), hint_register.resize(hint_lane.size());
    program.symbol_map = map([&](int i) { return trace.terms.symbol.image[i]; });
    std::map<Vec<u32>, u32> bases;
    for (u32 n = 0; n < count; n++) {
      const Node& x = nodes[n];
      if (!live[n] || !own_wire[n]) continue;
      if (x.kind == Node::VIEW) {
        bool two = x.lane[1] != Node::NO;
        u32 m = map(x.half[0], two ? x.half[1] : NONE);
        wire[n] = view_wire(m, {lane_of(x.lane[0]), NO_LANE, two ? lane_of(x.lane[1]) : NO_LANE, NO_LANE});
        Vec<std::array<u64, 4>> terms{{1, 0, 2 * m, register_of(x.lane[0])}};
        if (two) terms.push_back({1, 0, 2 * m + 1, register_of(x.lane[1])});
        value[n] = form(F(), terms);
      } else if (x.kind == Node::INVERSE) {
        if (one == ZERO) one = form(F(1), {});
        wire[n] = hint_wire(Wire::INVERT, wire[x.a]);
        zero(sum_wire(F(1), {}, {{wire[n], wire[x.a]}}));
        op({DIVIDE, one, value[x.a]}), answer(0, {{WIRE, wire[n]}}), value[n] = registers++;
        if (viewed[n]) split(n, wire[n]);
      } else if (x.kind == Node::DECOMPOSITION) {
        Vec<u32> basis = table(x.terms.size(), [&](int i) { return wire[x.terms[i].second]; });
        auto [it, fresh] = bases.try_emplace(basis, program.plain.size());
        if (fresh) append(program.plain, basis);
        wire[n] = hint_wire(Wire::DECOMPOSE, wire[x.a]), program.wires[wire[n]].first_plain = it->second;
        split(n, wire[n]);
      } else {
        if (x.kind == Node::PRODUCT) wire[n] = sum_wire(F(), {}, {{wire[x.a], wire[x.b]}}), value[n] = dot(value[x.a], value[x.b], {{WIRE, wire[n]}});
        else {
          auto [w, r] = sum_of(n, true);
          wire[n] = w, value[n] = copy(r, {{WIRE, w}});
        }
        if (!committed[n]) continue;
        u32 hint = hint_wire(Wire::COPY, wire[n]);
        zero(sum_wire(F(), {{wire[n], F(1)}, {hint, F(1)}}, {}));
        if (viewed[n]) split(n, hint);
        if (read[n]) value[n] = copy(value[n], {{WIRE, hint}});
        wire[n] = hint;
      }
    }
    for (u32 n : trace.zero) {
      if (nodes[n].kind == Node::VIEW) zero(wire[n]), op({ENFORCE, 0, value[n]});
      else if (nodes[n].kind == Node::CONSTANT && nodes[n].constant.zero()) op({ENFORCE, 0, ZERO});
      else {
        auto [w, r] = sum_of(n, !own_wire[n]);
        zero(w), op({ENFORCE, 0, r});
      }
    }
    for (auto [t, above, lane] : nonces) op({ENFORCE, 0, form(F(t), {{1, 0, above, lane}})});  // the op list repeats the tests of these tags
    if (program.wires.size() >> 20) throw std::runtime_error("too many wires");
  }
};
}  // namespace wallet
