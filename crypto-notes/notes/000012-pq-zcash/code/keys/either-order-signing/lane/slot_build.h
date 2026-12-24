// Appends to the link's verifier the calls, ties and constraints of two rows, and lists the lane words.
#pragma once
#include <functional>
#include <map>
#include <set>
#include "slot.h"

namespace slot {
template <class T> using Vec = std::vector<T>;
enum : u64 { COVER_TAG = tag(0, 0, 17), ITEM_TAG = tag(0, 0, 18) };

class Builder {
 public:
  Program p;
  Vec<u32> lanes[2];                       // of In and of Out, for each lane word
  Vec<std::string> zero_name, fixed_name;  // of each constraint; empty for the link's
  std::map<std::string, Vec<u32>> tied;    // the input lanes that each tie fixes
  u32 stream[ROWS], ball_at[ROWS], item;   // calls of SampleInBall's block, places of the ball's hints in the record, call of the listed item

  // skip names a class of constraints to leave out, for tests
  Builder(const Form& form, const Program& link, const Digest& pid, std::string skip = "") : p(link), f(form), pid(pid), skip(skip) {
    int added = ROWS * (1 + f.digest_calls() + !f.many) + 2 * f.many;
    check_chains();
    renumber(added);
    for (u32 i = 0; i < p.constants.size(); i++) constant_index[p.constants[i]] = i;
    for (u32 i = p.maps.size() / 128; i--;) map_index[Vec<F>(&p.maps[128 * i], &p.maps[128 * i] + 128)] = i;
    zero_name.resize(p.zero.size()), fixed_name.resize(p.fixed.size());
    next_call = link.calls, p.depth = std::max(p.depth, f.many ? 0u : 5u);
    for (auto& l : lanes) l.assign(ROWS * f.words, NO_LANE);
    if (f.many) listed_item();
    for (int n = 0; n < ROWS; n++) row(n);
  }

 private:
  static constexpr u32 ZERO = ~0u;  // the wire that is 0
  const Form& f;
  Digest pid;
  std::string skip, open_row;
  u32 next_call, message = NO_LANE;
  bool half_hint = false;
  std::map<F, u32> constant_index;
  std::map<Vec<F>, u32> map_index;
  std::map<std::array<u32, 3>, u32> view_index;

  // Calls 0.. of the link's program must be the chains of (J2): data from the record, the other lanes fixed.
  void check_chains() {
    std::set<std::array<u64, 3>> rows;
    for (auto& r : p.fixed) {
      if (r.lane[4] == NO_LANE) rows.insert({r.lane[0], r.lane[1], r.value.lo});
      if (r.lane[5] == NO_LANE) rows.insert({r.lane[2], r.lane[3], r.value.hi});
    }
    std::map<u32, u32> read;
    for (auto& o : p.ops) if (o.type == LaneOp::READ && o.b == NO_LANE && o.c == 8) read[o.d] = o.a;
    for (int s = 0; s < ROWS * f.chain(); s++)
      for (int l = 0; l < 25; l++) {
        int n = s / f.chain(), i = s % f.chain();
        u32 lane = in_lane(s, l);
        bool ok = l >= 4 && l < TAG_LANE ? read.count(lane) && read[lane] == ITEM + 8 * (MESSAGE_LANES * s + l - 4)
                  : l < 4 && i           ? rows.count({lane, out_lane(s - 1, l), 0})
                                         : rows.count({lane, NO_LANE, l < 4 ? pid[l] : l == TAG_LANE ? tag(0, 0, 16 | n << 8 | i << 16) : 0});
        if (!ok) throw std::runtime_error("the link's program does not begin with the chains");
      }
    if (p.public_words != 4) throw std::runtime_error("the link's program does not have four public words");
  }
  void renumber(int added) {  // hints move behind the new calls; in the many-message form the link's record moves behind the listed item
    auto move = [&](u32& l) { if (l != NO_LANE && l >= 50 * p.calls) l += 50 * added; };
    int shift = f.many ? ITEM : 0;
    for (auto& o : p.ops) {
      if (o.type == LaneOp::CALL) continue;
      if (o.type != LaneOp::COMPARE) move(o.d);
      if (o.type == LaneOp::READ) o.a += shift;
      else move(o.a);
      if (o.type == LaneOp::COMPARE) o.b += shift;
      else if (o.type != LaneOp::BITS) move(o.b);
    }
    for (auto& w : p.wires) for (u32& l : w.lane) if (w.type == Wire::VIEW || w.type == Wire::HINT) move(l);
    for (auto& r : p.fixed) for (u32& l : r.lane) move(l);
    p.calls += added, p.record_bytes += shift;
  }

  // ---- lanes
  void read(u32 lane, u32 at, u32 onto = NO_LANE) { p.ops.push_back({LaneOp::READ, lane, at, onto, 8}); }
  void read(u32 lane, const u32* onto = nullptr) { read(lane, p.record_bytes, onto ? *onto : NO_LANE), p.record_bytes += 8; }
  u32 committed() {  // the next lane of a hint, from the record
    u32 lane = (half_hint = !half_hint) ? p.hint_lane(p.hints++) : p.hint_lane(p.hints - 1) + 2;
    return read(lane), lane;
  }
  u32 hint() { half_hint = false; u32 l = committed(); return committed(), l; }
  void tie(const std::string& name, u32 d, u32 a, u64 c) {  // d = a + c; two ties of one name share a row
    p.ops.push_back({LaneOp::XOR, d, a, NO_LANE, c}), tied[name].push_back(d);
    if (name == skip) return;
    if (open_row == name) {
      FixedRow& r = p.fixed.back();
      r.lane[2] = d, r.lane[3] = a, r.value.hi = c, open_row.clear();
    } else p.fixed.push_back({{d, a, NO_LANE, NO_LANE, NO_LANE, NO_LANE}, {}, F(c)}), fixed_name.push_back(open_row = name);
  }
  void call(u32 s) { p.ops.push_back({LaneOp::CALL, s, 0, 0, 0}); }
  static u64 padding(int l, int used) { return (l == used ? 0x1f : 0) | (l == RATE - 1 ? 0x80ull << 56 : 0); }

  // ---- wires
  u32 constant(const F& c) {
    auto [it, fresh] = constant_index.try_emplace(c, p.constants.size());
    if (fresh) p.constants.push_back(c);
    return it->second;
  }
  u32 put(const Wire& w) { return p.wires.push_back(w), p.wires.size() - 1; }
  using Image = std::function<F(int)>;
  u32 view(u32 low, u32 high, const Image& image) {
    Vec<F> m(128);
    bool any[2] = {};
    for (int i = 0; i < 128; i++) m[i] = image(i), any[i / 64] |= !m[i].zero();
    if (!any[0] && !any[1]) return ZERO;
    auto [it, fresh] = map_index.try_emplace(m, p.maps.size() / 128);
    if (fresh) p.maps.insert(p.maps.end(), m.begin(), m.end());
    if (!any[0]) low = NO_LANE;
    if (!any[1]) high = NO_LANE;
    auto [at, made] = view_index.try_emplace({it->second, low, high});
    if (!made) return at->second;
    Wire w;
    w.map = it->second, w.lane[0] = low, w.lane[2] = high;
    return at->second = put(w);
  }
  u32 word(u32 low, u32 high) { return view(low, high, F::bit); }
  u32 of_hint(u32 h, const Image& image) { return view(h, h + 2, image); }
  using Terms = Vec<std::pair<u32, F>>;
  u32 sum(const F& c, const Terms& linear, const Vec<Product>& products = {}) {
    Wire w;
    w.type = Wire::SUM, w.k = constant(c);
    w.first_plain = p.plain.size(), w.first_scaled = p.scaled.size(), w.first_product = p.products.size();
    for (auto& [x, d] : linear) {
      if (x == ZERO) continue;
      if (d == F(1)) p.plain.push_back(x), w.plain++;
      else p.scaled.push_back({x, constant(d)}), w.scaled++;
      w.depth = std::max(w.depth, p.wires[x].depth);
    }
    for (auto& q : products)
      if (q.u != ZERO && q.v != ZERO) p.products.push_back(q), w.products++, w.depth = std::max<int>(w.depth, 1 + std::max(p.wires[q.u].depth, p.wires[q.v].depth));
    if (c.zero() && !w.scaled && !w.products && w.plain < 2) {
      if (!w.plain) return ZERO;
      u32 x = p.plain.back();
      return p.plain.pop_back(), x;
    }
    return put(w);
  }
  u32 add(std::initializer_list<u32> x, const F& c = F(), const Vec<Product>& products = {}) {
    Terms t;
    for (u32 y : x) t.push_back({y, F(1)});
    return sum(c, t, products);
  }
  void zero(const std::string& name, u32 w) { if (name != skip) p.zero.push_back(w), zero_name.push_back(name); }
  void listed(const std::string& name, std::function<u32(int)> lane) {  // four lanes equal the public words
    for (int i = 0; i < 4; i += 2) {
      Wire a, b;
      a.type = b.type = Wire::PUBLIC, a.k = i, b.k = i + 1;
      u32 x = put(a), y = put(b);
      zero(name, sum(F(), {{word(lane(i), lane(i + 1)), F(1)}, {x, F(1)}, {y, F::bit(64)}}));
    }
  }

  // Many messages: the cover is a hash of the token, and the listed item is a hash of the link's item, the message and the cover.
  void listed_item() {
    u32 cover = next_call++;
    item = next_call++;
    for (int l = 0; l < 25; l++) l < 4 ? read(in_lane(cover, l)) : tie("cover: tag", in_lane(cover, l), NO_LANE, l == TAG_LANE ? COVER_TAG : 0);
    call(cover);
    for (int l = 0; l < 25; l++) {
      u32 lane = in_lane(item, l);
      if (l < 4) read(lane, ITEM + 8 * l);
      else if (l < 8) read(lane);
      else if (l < 12) tie("item: cover", lane, out_lane(cover, l - 8), 0);
      else tie("item: tag", lane, NO_LANE, l == TAG_LANE ? ITEM_TAG : 0);
    }
    call(item);
    for (auto& w : p.wires) if (w.type == Wire::PUBLIC) { u32 l = in_lane(item, w.k); w = Wire(), w.lane[0] = l; }  // the link's item
    for (int l = 0; l < 4; l++) p.ops.push_back({LaneOp::COMPARE, 0, out_lane(item, l), 8u * l, 0});
    listed("item: listed", [&](int i) { return out_lane(item, i); });
    message = in_lane(item, 4);
  }

  void row(int n) {
    u32 *in = &lanes[0][n * f.words], *out = &lanes[1][n * f.words], mu = next_call++, end = f.chain() * (n + 1) - 1;
    for (int l = 0; l < 25; l++) {
      u32 lane = in_lane(mu, l);
      if (l < 4) tie("mu: key digest", lane, out_lane(end, l), 0);
      else if (l < 8) tie("mu: pid", lane, NO_LANE, pid[l - 4]);
      else if (l < 12 && f.many) tie("mu: message", lane, message + 2 * (l - 8), 0);
      else if (l < 12) read(lane, 8 * (l - 8)), tied["mu: item"].push_back(lane);
      else if (l == 12) tie("mu: row", lane, NO_LANE, n + f.mu_tag);
      else tie("mu: padding", lane, NO_LANE, padding(l, 13));
    }
    if (!f.many) listed("mu: item", [&](int i) { return in_lane(mu, 8 + i); });
    call(mu);
    for (int i = 0; i < f.w; i++) in[i] = committed();
    int length = 8 + f.t - f.w;  // in words
    u32 s = 0;
    for (int j = 0; j < f.digest_calls(); j++) {
      s = next_call++;
      for (int l = 0; l < 25; l++) {
        int i = RATE * j + l;
        u32 lane = in_lane(s, l), state = j ? out_lane(s - 1, l) : NO_LANE;
        if (l >= RATE) tie("digest: capacity", lane, state, 0);
        else if (i < 8) tie("digest: mu", lane, out_lane(mu, l), 0);
        else if (i < length) read(lane, &state), in[f.w + i - 8] = lane, out[f.w + i - 8] = state;
        else tie("digest: padding", lane, state, padding(l, length - RATE * j));
      }
      call(s);
    }
    for (int i = f.t; i < f.c; i++) in[i] = in_lane(f.chain() * n + (i - f.t) / MESSAGE_LANES, 4 + (i - f.t) % MESSAGE_LANES);
    for (int i = f.free; i < f.end; i++) in[i] = committed();
    if (f.many) for (int i = 0; i < 4; i++) out[f.c + i] = out_lane(s, i);
    else {
      u32 x = stream[n] = next_call++;
      for (int l = 0; l < 25; l++) l < 8 ? tie("stream: digest", in_lane(x, l), out_lane(s, l), 0) : tie("stream: padding", in_lane(x, l), NO_LANE, padding(l, 8));
      call(x);
      ball_at[n] = p.record_bytes, ball(x, in + f.c);
    }
  }

  // sum of coefficient times form, for the byte whose hint is here
  u32 forms(const Vec<std::pair<ByteBits, F>>& terms, u32 lane, int byte, u32 before, u32 here) {
    F c;
    for (auto& [x, d] : terms) if (x.one != (before == NO_LANE && __builtin_parityll(x.before & START))) c += d;
    auto gates = [&](u64 ByteBits::*part) {
      return [&, part](int i) { F y; for (int g = 0; g < GATES; g++) for (auto& [x, d] : terms) if (i == 2 * PLACE[g] && x.*part >> g & 1) y += d; return y; };
    };
    u32 b = view(lane, NO_LANE, [&](int i) { F y; for (auto& [x, d] : terms) if (i / 8 == byte && x.byte >> i % 8 & 1) y += d; return y; });
    return add({b, before == NO_LANE ? ZERO : of_hint(before, gates(&ByteBits::before)), of_hint(here, gates(&ByteBits::here))}, c);
  }

  void ball(u32 stream, u32* c) {
    u32 H[BYTES], J[4], M[STEPS], T[STEPS], C[4];
    for (u32& h : H) h = hint();
    for (u32& h : J) h = hint();
    for (u32& h : M) h = hint();
    for (u32& h : T) h = hint();
    for (u32& h : C) h = hint();
    Terms all;
    Vec<Product> by[3];  // p4, p5 and their product
    for (int t = 0; t < BYTES; t++) {
      auto form = [&](const Vec<std::pair<ByteBits, F>>& x) { return forms(x, out_lane(stream, 1 + t / 8), t % 8, t ? H[t - 1] : NO_LANE, H[t]); };
      Vec<std::pair<ByteBits, F>> a, b, added, byte;
      for (int g = 0; g < GATES; g++) {
        ByteGate k = byte_gate(g);
        a.push_back({k.a, F::bit(PLACE[g])}), b.push_back({k.b, F::bit(PLACE[g])}), added.push_back({k.added, F::bit(2 * PLACE[g])});
      }
      zero("ball: byte", add({word(H[t], H[t] + 2), form(added)}, F(), {{form(a), form(b)}}));
      for (int i = 0; i < 8; i++) byte.push_back({beta(i), F::bit(i)});
      u32 z = add({}, F(), {{form(byte), form({{TAKEN, F(1)}, {n(A0), factors(1, 8)}, {n(A1), factors(2, 8)}, {n(A01), factors(3, 8)}})}});
      Vec<std::pair<ByteBits, F>> high{{p_(2), factors(1, 32)}, {p_(3), factors(2, 32)}, {p_(N23), factors(3, 32)}};
      u32 y = add({z}, F(), {{z, form(high)}});
      all.push_back({y, F(1)});
      for (int k = 0; k < 3; k++) by[k].push_back({y, form({{p_(k < 2 ? 4 + k : N45), F(1)}})});
    }
    zero("ball: end", of_end(H[BYTES - 1]));
    u32 j0 = sum(F(), all), j4 = add({}, F(), by[0]), j5 = add({}, F(), by[1]), j45 = add({}, F(), by[2]);
    u32 quarter[4] = {add({j0, j4, j5, j45}), add({j4, j45}), add({j5, j45}), j45};
    for (int h = 0; h < 4; h++) zero("ball: positions", add({word(J[h], J[h] + 2), quarter[h]}));

    u32 S[8];
    std::fill(S, S + 8, ZERO);
    for (int e = 0; e < STEPS; e++) {
      auto monomials = [&](int from, int count, std::function<F(int)> term) {  // sum of term(k) times monomial k
        return add({of_hint(M[e], [&](int i) { for (int k = 1; k < 1 << count; k++) if (i == monomial_bit(k << from)) return term(k); return F(); })}, term(0));
      };
      auto side = [&](int s) { return of_hint(M[e], [&](int i) { F y; for (int g = 0; g < STEP_GATES; g++) if (i == monomial_bit(STEP_GATE[g][s])) y += F::bit(PLACE[g]); return y; }); };
      int k = 59 - e;
      u32 j = view(J[k / 16] + 2 * (k / 8 % 2), NO_LANE, [&](int i) { return i / 8 == k % 8 ? F::bit(J_AT + i % 8) : F(); });
      u32 low = monomials(0, 3, [](int s) { return factors(s, 1) * F::bit(HOT_AT); }), high = monomials(3, 2, [](int s) { return factors(s, 8); });
      zero("ball: step", add({word(M[e], M[e] + 2), j}, F(), {{side(0), side(1)}, {low, high}}));
      auto hot = [&](int from, int step) { return of_hint(M[e], [=](int i) { return i >= HOT_AT && i < HOT_AT + 32 ? F::bit(from + step * (i - HOT_AT)) : F(); }); };
      auto bit = [&](int s) { return monomials(5, 3, [=](int u) { return F(u == s); }); };
      u32 half[2];
      for (int u = 0; u < 2; u++) half[u] = add({S[4 * u]}, F(), {{bit(1), S[4 * u + 1]}, {bit(2), S[4 * u + 2]}, {bit(3), S[4 * u + 3]}});
      u32 chunk = add({half[0]}, F(), {{bit(4), half[1]}});
      zero("ball: read", add({word(T[e], T[e] + 2)}, F(), {{hot(62, -2), chunk}}));
      u32 v = view(T[e], NO_LANE, [](int i) { return i == 62 || i == 63 ? F::bit(i - 62) : F(); });
      u32 sign = view(out_lane(stream, 0), NO_LANE, [&](int i) { return F(i == e ? 3 : 0); });
      u32 change = add({}, F(), {{add({v, sign}, F(1)), hot(0, 2)}});
      int d = 196 + e;
      for (int m = 0; m < 8; m++) {
        Terms t{{S[m], F(1)}};
        if ((m & d / 32) == d / 32) t.push_back({v, F::bit(2 * (d % 32))});
        if (m == 7) t.push_back({change, F(1)}), S[m] = sum(F(), t);
        else S[m] = sum(F(), t, {{change, monomials(5, 3, [=](int u) { return F(!(u & m)); })}});
      }
    }
    for (int h = 0; h < 4; h++) {
      Terms t{{word(C[h], C[h] + 2), F(1)}};
      for (int m = 0; m < 8; m++) if ((m / 2 & h) == m / 2) t.push_back({S[m], m & 1 ? F::bit(64) : F(1, 1)});
      zero("ball: result", sum(F(), t));
      c[2 * h] = C[h], c[2 * h + 1] = C[h] + 2;
    }
  }
  static ByteBits p_(int b) { return slot::p(b); }
  u32 of_end(u32 h) { return add({of_hint(h, [](int i) { for (int g = 0; g < 7; g++) if (i == 2 * PLACE[g]) return F::bit(g); return F(); })}, F(END)); }
};

// A stand-in for the link's verifier: the chains, and nothing else
inline Program chains_only(const Form& f, const Digest& pid) {
  Program p;
  p.calls = ROWS * f.chain(), p.public_words = 4, p.record_bytes = ITEM;
  p.constants.push_back(F());
  for (int i = 0; i < 128; i++) p.maps.push_back(F::bit(i));
  for (u32 s = 0; s < p.calls; s++) {
    int n = s / f.chain(), i = s % f.chain();
    for (int l = 0; l < 25; l++) {
      u32 lane = in_lane(s, l), a = l < 4 && i ? out_lane(s - 1, l) : NO_LANE;
      u64 c = l < 4 ? i ? 0 : pid[l] : l == TAG_LANE ? tag(0, 0, 16 | n << 8 | i << 16) : 0;
      if (l >= 4 && l < TAG_LANE) p.ops.push_back({LaneOp::READ, lane, p.record_bytes, NO_LANE, 8}), p.record_bytes += 8;
      else p.ops.push_back({LaneOp::XOR, lane, a, NO_LANE, c}), p.fixed.push_back({{lane, a, NO_LANE, NO_LANE, NO_LANE, NO_LANE}, {}, F(c)});
    }
    p.ops.push_back({LaneOp::CALL, s, 0, 0, 0});
  }
  return p;
}
}  // namespace slot
