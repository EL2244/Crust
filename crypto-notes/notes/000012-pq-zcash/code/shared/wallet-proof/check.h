// check.h: runs a program on a record, as Lean's KeccakPrograms.ByteWires.check does.
#pragma once
#include <algorithm>
#include "keccak.h"
#include "program.h"

namespace wallet {
class Checker {
 public:
  Program program;
  std::vector<u64> lanes;  // after a run: all lanes, hints included
  std::vector<F> values;   // and all wires

  explicit Checker(const std::string& path) {
    program.read(path);
    validate();
    lanes.assign(program.lanes() + 1, 0), values.resize(program.wires.size());
    for (size_t m = 0; m < program.maps.size() / 128; m++) {  // a map as one table for each 4 bits that it reads
      first_table.push_back(nibble.size());
      for (int j = 0; j < 32; j++) {
        const F* image = &program.maps[128 * m + 4 * j];
        if (std::all_of(image, image + 4, [](const F& x) { return x.zero(); })) continue;
        nibble.push_back(j), tables.emplace_back();
        for (int i = 1; i < 16; i++) tables.back()[i] = tables.back()[i & (i - 1)] + image[__builtin_ctz(i)];
      }
    }
    first_table.push_back(nibble.size());
  }

  bool accepts(const u8* record, size_t bytes) { return bytes == program.record_bytes && fill_lanes(record) && fill_wires(record); }

 private:
  std::vector<u32> first_table;
  std::vector<u8> nibble;
  std::vector<std::array<F, 16>> tables;

  u64 lane(u32 l) const { return l == NO_LANE ? 0 : lanes[l]; }
  static u64 word(const u8* p, int n) {
    u64 w = 0;
    return memcpy(&w, p, n), w;
  }
  F apply(u32 map, const F& x) const {
    if (!map) return x;
    F r;
    for (u32 t = first_table[map]; t < first_table[map + 1]; t++) r += tables[t][(nibble[t] < 16 ? x.lo : x.hi) >> 4 * (nibble[t] & 15) & 15];
    return r;
  }
  bool fill_lanes(const u8* record) {
    for (const LaneOp& o : program.ops) switch (o.type) {
        case LaneOp::READ: lanes[o.d] = word(record + o.a, o.c & 15) ^ lane(o.b); break;
        case LaneOp::XOR: lanes[o.d] = o.c ^ lane(o.a) ^ lane(o.b); break;
        case LaneOp::CALL: {
          u64 x[25], *p = &lanes[in_lane(o.d, 0)];
          for (int l = 0; l < 25; l++) x[l] = p[2 * l];
          keccak_f(x);
          for (int l = 0; l < 25; l++) p[2 * l + 1] = x[l];
          break;
        }
        case LaneOp::SWAP:
          if (lanes[o.a] >> o.c & 1)
            for (int i = 0; i < 8; i += 2) std::swap(lanes[o.d + i], lanes[o.b + i]);
          break;
        case LaneOp::COMPARE:
          if (lanes[o.a] != word(record + o.b, 8)) return false;
          break;
        default: lanes[o.d] = o.c ^ (lanes[o.a] >> (o.b & 63) & ((1ull << (o.b >> 8)) - 1));
      }
    for (const FixedRow& r : program.fixed)
      if (F(lane(r.lane[0]) ^ lane(r.lane[1]) ^ lane(r.lane[4]), lane(r.lane[2]) ^ lane(r.lane[3]) ^ lane(r.lane[5])) != r.value) return false;
    return true;
  }
  bool fill_wires(const u8* record) {
    const Program& p = program;
    LinearMap solver;
    u32 basis = NO_LANE;
    for (size_t i = 0; i < p.wires.size(); i++) {
      const Wire& w = p.wires[i];
      if (w.type == Wire::SUM) {
        F linear = p.constants[w.k];
        ProductSum s;
        for (u32 j = w.first_plain; j < w.first_plain + w.plain; j++) linear += values[p.plain[j]];
        for (u32 j = w.first_scaled; j < w.first_scaled + w.scaled; j++) s.add(values[p.scaled[j].wire], p.constants[p.scaled[j].constant]);
        for (u32 j = w.first_product; j < w.first_product + w.products; j++) s.add(values[p.products[j].u], values[p.products[j].v]);
        values[i] = linear + s.value();
      } else if (w.type == Wire::PUBLIC) {
        values[i] = F(word(record + 8 * w.k, 8));
      } else {
        if (w.type == Wire::HINT) {
          F x = values[w.source];
          if (w.op == Wire::INVERT) x = inv(x);
          if (w.op == Wire::DECOMPOSE) {
            if (basis != w.first_plain && !LinearMap::of([&](int j) { return p.maps[128 * p.symbol_map + j % 16] * values[p.plain[w.first_plain + j / 16]]; }).invert(solver)) return false;
            basis = w.first_plain, x = solver(x);
          }
          x = apply(w.k, x), lanes[w.lane[0]] = x.lo, lanes[w.lane[2]] = x.hi;
        }
        values[i] = apply(w.map, F(lane(w.lane[0]) ^ lane(w.lane[1]), lane(w.lane[2]) ^ lane(w.lane[3])));
      }
    }
    return std::all_of(p.zero.begin(), p.zero.end(), [&](u32 i) { return values[i].zero(); });
  }
  void validate() const {  // every index is in range, and wires read only earlier wires
    const Program& p = program;
    size_t maps = p.maps.size() / 128, n = p.lanes();
    auto ok_lane = [&](u32 l) { return l == NO_LANE || l < n; };
    bool ok = p.calls <= 4096 && p.hints <= 49152 && maps && p.symbol_map < maps && 8 * p.public_words <= p.record_bytes && p.public_words <= 64;
    for (const LaneOp& o : p.ops)
      ok &= o.type == LaneOp::READ      ? o.d < n && ok_lane(o.b) && (o.c & 15) <= 8 && o.a + (o.c & 15) <= p.record_bytes
            : o.type == LaneOp::XOR     ? o.d < n && ok_lane(o.a) && ok_lane(o.b)
            : o.type == LaneOp::CALL    ? o.d < p.calls
            : o.type == LaneOp::SWAP    ? o.d + 6ull < n && o.b + 6ull < n && o.a < n && o.c < 64
            : o.type == LaneOp::COMPARE ? o.a < n && o.b + 8ull <= p.record_bytes
                                        : o.type == LaneOp::BITS && o.d < n && o.a < n && o.b >> 8 < 31;
    for (u32 i = 0; i < p.wires.size() && ok; i++) {
      const Wire& w = p.wires[i];
      u32 plain = w.type == Wire::SUM ? w.plain : w.type == Wire::HINT && w.op == Wire::DECOMPOSE ? 8 : 0;
      ok &= w.type <= Wire::HINT && u64(w.first_plain) + plain <= p.plain.size();
      for (u32 j = 0; j < plain && ok; j++) ok &= p.plain[w.first_plain + j] < i;
      if (w.type == Wire::PUBLIC) ok &= w.k < p.public_words;
      if (w.type == Wire::VIEW || w.type == Wire::HINT) ok &= w.map < maps && std::all_of(w.lane, w.lane + 4, ok_lane);
      if (w.type == Wire::HINT) ok &= w.op <= Wire::DECOMPOSE && w.source < i && w.k < maps && w.lane[0] < n && w.lane[2] < n;
      if (w.type != Wire::SUM) continue;
      ok &= w.k < p.constants.size() && u64(w.first_scaled) + w.scaled <= p.scaled.size() && u64(w.first_product) + w.products <= p.products.size();
      for (u32 j = w.first_scaled; ok && j < w.first_scaled + w.scaled; j++) ok &= p.scaled[j].wire < i && p.scaled[j].constant < p.constants.size();
      for (u32 j = w.first_product; ok && j < w.first_product + w.products; j++) ok &= p.products[j].u < i && p.products[j].v < i;
    }
    for (u32 z : p.zero) ok &= z < p.wires.size();
    for (const FixedRow& r : p.fixed) ok &= std::all_of(r.lane, r.lane + 6, ok_lane);
    if (!ok) throw std::runtime_error("malformed program file");
  }
};
}  // namespace wallet
