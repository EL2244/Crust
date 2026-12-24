// check8.h: runs a program on eight records at once. Word i of every vector belongs to record i.
#pragma once
#include "check.h"
#include "simd.h"

namespace wallet {
class EightChecker {
 public:
  explicit EightChecker(const Program& checked) : p(checked), lanes(p.lanes() + 1) { prepare_maps(), prepare_wires(); }

  // Bit i is set if record i, of p.record_bytes bytes, is accepted.
  int accepts(const u8* const* record) {
    Simd bad = fill_lanes(record);
    bad |= fill_wires(record);
    int ok = 0;
    for (int i = 0; i < 8; i++) ok |= !words(&bad)[i] << i;
    return ok;
  }

 private:
  struct Pair { Simd lo, hi; };  // eight field elements
  struct ByteMap {               // what one input byte adds to the sixteen output bytes
    Simd lo, hi;
  };
  const Program& p;
  Buffer<Simd> lanes;  // the last one stays zero
  Buffer<Pair> slots;  // constants, then wires; a slot is used again after the last reader of its wire
  Buffer<ByteMap> byte_maps;
  std::vector<u32> first_byte, code;
  std::vector<u8> input_byte;
  LinearMap solver[8];  // for the basis of the last decomposition
  u32 basis = NO_LANE;

  u32 lane(u32 l) const { return l == NO_LANE ? p.lanes() : l; }
  static F element(const Pair& a, int i) { return F(words(&a.lo)[i], words(&a.hi)[i]); }
  static void set(Pair& a, int i, const F& x) { words(&a.lo)[i] = x.lo, words(&a.hi)[i] = x.hi; }
  static Simd read(const u8* const* record, u32 offset, int bytes) {
    return vec_of([&](int i) {
      u64 w = 0;
      return bytes == 8 ? memcpy(&w, record[i] + offset, 8) : memcpy(&w, record[i] + offset, bytes), w;
    });
  }

  void prepare_maps() {
    byte_maps.resize(p.maps.size() / 8);
    for (size_t k = 0; k < p.maps.size() / 8; k++) {
      if (k % 16 == 0) first_byte.push_back(input_byte.size());
      const F* image = &p.maps[8 * k];
      if (std::all_of(image, image + 8, [](const F& x) { return x.zero(); })) continue;
      ByteMap& m = byte_maps[input_byte.size()];
      for (int bit = 0; bit < 128; bit++)
        for (int j = 0; j < 8; j++) words(bit < 64 ? &m.lo : &m.hi)[bit % 64 / 8] |= u64(image[j].test(bit)) << (8 * (7 - bit % 8) + j);
      input_byte.push_back(k % 16);
    }
    first_byte.push_back(input_byte.size());
  }
  template <class Fn>
  void sources(const Wire& w, Fn f) const {
    if (w.type == Wire::HINT) f(w.source);
    u32 plain = w.type == Wire::SUM ? w.plain : w.type == Wire::HINT && w.op == Wire::DECOMPOSE ? 8 : 0;
    for (u32 j = 0; j < plain; j++) f(p.plain[w.first_plain + j]);
    if (w.type != Wire::SUM) return;
    for (u32 j = 0; j < w.scaled; j++) f(p.scaled[w.first_scaled + j].wire);
    for (u32 j = 0; j < w.products; j++) f(p.products[w.first_product + j].u), f(p.products[w.first_product + j].v);
  }
  // The wires that tests and hints need, each soon after its sources, so that few values are live at a time.
  std::vector<u32> schedule() const {
    std::vector<u32> order, writer(p.lanes() + 1, NO_LANE), stack;
    std::vector<u8> state(p.wires.size());  // 1: its sources are on the stack, 2: placed
    for (u32 i = p.wires.size(); i--;)
      if (p.wires[i].type == Wire::HINT) writer[p.wires[i].lane[0]] = writer[p.wires[i].lane[2]] = i, stack.push_back(i);
    for (stack.insert(stack.end(), p.zero.rbegin(), p.zero.rend()); !stack.empty();) {
      u32 i = stack.back();
      if (state[i]) {
        if (state[i] == 1) order.push_back(i);
        state[i] = 2, stack.pop_back();
        continue;
      }
      state[i] = 1;
      size_t from = stack.size();
      sources(p.wires[i], [&](u32 x) { if (!state[x]) stack.push_back(x); });
      for (u32 l : p.wires[i].lane)
        if (u32 x = writer[lane(l)]; p.wires[i].type == Wire::VIEW && x != NO_LANE && !state[x]) stack.push_back(x);
      std::reverse(stack.begin() + from, stack.end());
    }
    return order;
  }
  // Code of a wire: type and whether it is tested, its slot, two more words, and the slots or lanes that it reads.
  void prepare_wires() {
    u32 n = p.wires.size(), used = p.constants.size();
    std::vector<u8> tested(n), written(p.lanes() + 1);
    std::vector<u32> order = schedule(), last(n, NO_LANE), slot(n), spare;
    for (u32 z : p.zero) tested[z] = 1;
    for (u32 i = 0; i < n; i++)  // the new order needs each hint lane written once, before the views that read it
      for (u32 l : p.wires[i].lane) {
        if (p.wires[i].type % 3 || l == NO_LANE || l < 50 * p.calls) continue;
        if (written[l] == (p.wires[i].type == Wire::HINT)) throw std::runtime_error("hint lanes out of order");
        written[l] = 1;
      }
    for (u32 i : order) sources(p.wires[i], [&](u32 x) { last[x] = i; });
    for (u32 i : order) {
      const Wire& w = p.wires[i];
      if (spare.empty()) spare.push_back(used++);
      slot[i] = spare.back(), spare.pop_back();
      code.insert(code.end(), {w.type | tested[i] * 4u, slot[i]});
      if (w.type == Wire::SUM) {
        code.insert(code.end(), {w.plain + 1, w.scaled + w.products, w.k});
        for (u32 j = 0; j < w.plain; j++) code.push_back(slot[p.plain[w.first_plain + j]]);
        for (u32 j = w.first_scaled; j < w.first_scaled + w.scaled; j++) code.insert(code.end(), {slot[p.scaled[j].wire], p.scaled[j].constant});
        for (u32 j = w.first_product; j < w.first_product + w.products; j++) code.insert(code.end(), {slot[p.products[j].u], slot[p.products[j].v]});
      } else if (w.type == Wire::VIEW) {
        code.insert(code.end(), {w.map, lane(w.lane[0]), lane(w.lane[1]), lane(w.lane[2]), lane(w.lane[3])});
      } else {
        code.push_back(i), sources(w, [&](u32 x) { code.push_back(slot[x]); });
      }
      sources(w, [&](u32 x) {
        if (last[x] == i) last[x] = NO_LANE, spare.push_back(slot[x]);
      });
      if (last[i] == NO_LANE) spare.push_back(slot[i]);
    }
    slots.resize(used);
    for (size_t k = 0; k < p.constants.size(); k++) slots[k] = {splat(p.constants[k].lo), splat(p.constants[k].hi)};
  }

  Simd fill_lanes(const u8* const* record) {
    Simd bad = zero(), *L = lanes;
    for (const LaneOp& o : p.ops) switch (o.type) {
        case LaneOp::READ: L[o.d] = read(record, o.a, o.c & 15) ^ L[lane(o.b)]; break;
        case LaneOp::XOR: L[o.d] = xor3(splat(o.c), L[lane(o.a)], L[lane(o.b)]); break;
        case LaneOp::CALL: {
          Simd x[25], *s = L + in_lane(o.d, 0);
          for (int l = 0; l < 25; l++) x[l] = s[2 * l];
          keccak8(x), hash_calls += 8;
          for (int l = 0; l < 25; l++) s[2 * l + 1] = x[l];
          break;
        }
        case LaneOp::SWAP: {
          Simd mask = vec_of([&](int i) { return -(words(L + o.a)[i] >> o.c & 1); });
          for (int i = 0; i < 8; i += 2) {
            Simd t = (L[o.d + i] ^ L[o.b + i]) & mask;
            L[o.d + i] ^= t, L[o.b + i] ^= t;
          }
          break;
        }
        case LaneOp::COMPARE: bad |= L[o.a] ^ read(record, o.b, 8); break;
        default: L[o.d] = vec_of([&](int i) { return o.c ^ (words(L + o.a)[i] >> (o.b & 63) & ((1ull << (o.b >> 8)) - 1)); });
      }
    for (const FixedRow& r : p.fixed) {
      bad |= xor3(L[lane(r.lane[0])], L[lane(r.lane[1])], L[lane(r.lane[4])]) ^ splat(r.value.lo);
      bad |= xor3(L[lane(r.lane[2])], L[lane(r.lane[3])], L[lane(r.lane[5])]) ^ splat(r.value.hi);
    }
    return bad;
  }
  WALLET_INLINE Pair apply(u32 map, const Pair& x) const {
    if (!map) return x;
    Simd bytes[2] = {transpose_bytes(x.lo), transpose_bytes(x.hi)}, lo = zero(), hi = zero();
    for (u32 k = first_byte[map]; k < first_byte[map + 1]; k++) {
      Simd b = splat(words(bytes)[input_byte[k]]);
      lo ^= affine(b, byte_maps[k].lo), hi ^= affine(b, byte_maps[k].hi);
    }
    return {transpose_bytes(lo), transpose_bytes(hi)};
  }
  // The sum of n products of slots, by Karatsuba's three products and one reduction.
  WALLET_INLINE Pair products(const u32* q, u32 n) const {
    Simd l0 = zero(), l1 = l0, h0 = l0, h1 = l0, m0 = l0, m1 = l0;
    for (; n--; q += 2) {
      const Pair &a = slots[q[0]], &b = slots[q[1]];
      Simd x = a.lo ^ a.hi, y = b.lo ^ b.hi;
      l0 ^= clmul<0>(a.lo, b.lo), l1 ^= clmul<0x11>(a.lo, b.lo), h0 ^= clmul<0>(a.hi, b.hi), h1 ^= clmul<0x11>(a.hi, b.hi);
      m0 ^= clmul<0>(x, y), m1 ^= clmul<0x11>(x, y);
    }
    m0 = xor3(m0, l0, h0), m1 = xor3(m1, l1, h1);
    Simd w3 = unpack_high(h0, h1);
    Simd w2 = xor3(xor3(unpack_low(h0, h1), unpack_high(m0, m1), shift_right<63>(w3)), shift_right<62>(w3), shift_right<57>(w3));
    return {xor3(xor3(unpack_low(l0, l1), w2, shift_left<1>(w2)), shift_left<2>(w2), shift_left<7>(w2)),
            xor3(xor3(unpack_high(l0, l1), unpack_low(m0, m1), w3), shift_in<1>(w3, w2) ^ shift_in<2>(w3, w2), shift_in<7>(w3, w2))};
  }
  // Computes a hint from the slots q, and writes its lanes. A basis that is singular sets bad.
  void hint(const Wire& w, const u32* q, Pair& out, Simd& bad) {
    Pair v = slots[q[0]];
    for (int i = 0; i < 8 && w.op == Wire::INVERT; i++) set(v, i, inv(element(v, i)));
    for (int i = 0; i < 8 && w.op == Wire::DECOMPOSE; i++) {
      auto image = [&](int j) { return p.maps[128 * p.symbol_map + j % 16] * element(slots[q[1 + j / 16]], i); };
      if (basis != w.first_plain && !LinearMap::of(image).invert(solver[i])) words(&bad)[i] = 1;
      set(v, i, solver[i](element(v, i)));
    }
    if (w.op == Wire::DECOMPOSE) basis = w.first_plain;
    v = apply(w.k, v), lanes[w.lane[0]] = v.lo, lanes[w.lane[2]] = v.hi;
    out = apply(w.map, {lanes[w.lane[0]] ^ lanes[lane(w.lane[1])], lanes[w.lane[2]] ^ lanes[lane(w.lane[3])]});
  }
  Simd fill_wires(const u8* const* record) {
    Simd bad = zero(), singular = zero();
    const Simd* L = lanes;
    basis = NO_LANE;
    for (const u32 *q = code.data(), *end = q + code.size(); q < end;) {
      u32 type = q[0] % 4, tested = q[0] / 4;
      Pair& out = slots[q[1]];
      if (type == Wire::SUM) {
        u32 plain = q[2], n = q[3];
        Simd lo = zero(), hi = zero();
        for (q += 4; plain--; q++) lo ^= slots[*q].lo, hi ^= slots[*q].hi;
        if (n) {
          Pair s = products(q, n);
          lo ^= s.lo, hi ^= s.hi, q += 2 * n;
        }
        out.lo = lo, out.hi = hi;
      } else if (type == Wire::VIEW) {
        out = apply(q[2], {L[q[3]] ^ L[q[4]], L[q[5]] ^ L[q[6]]}), q += 7;
      } else if (type == Wire::PUBLIC) {
        out = {read(record, 8 * p.wires[q[2]].k, 8), zero()}, q += 3;
      } else {
        const Wire& w = p.wires[q[2]];
        hint(w, q + 3, out, singular), q += w.op == Wire::DECOMPOSE ? 12 : 4;
      }
      if (tested) bad |= out.lo | out.hi;
    }
    return bad | singular;
  }
};
}  // namespace wallet
