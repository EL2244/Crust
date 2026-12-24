// program.h: the verifier as a file of hash calls and field operations, in the format that Lean's KeccakPrograms.ByteWires.parse reads.
// It is the format of ../flat-proof/program.h with a sixth header word and a third kind of hint.
// Lane (25 slot + l) 2 is input lane l of a slot, and the next number is its output lane. Slots below calls hold one call each;
// hint h has input lanes 2 (h mod 12) and the next of slot calls + h / 12.
#pragma once
#include <cstdio>
#include <stdexcept>
#include <string>
#include "field.h"

namespace wallet {
constexpr u32 NO_LANE = ~0u;
inline u32 in_lane(u32 slot, u32 l) { return (25 * slot + l) * 2; }
inline u32 out_lane(u32 slot, u32 l) { return in_lane(slot, l) + 1; }

// Phase 1 fills the lanes from the record, in order.
struct LaneOp {
  enum : u32 {
    READ,     // d = bytes [a, a + c) of the record, xor lane b
    XOR,      // d = c xor lane a xor lane b
    CALL,     // outputs of slot d = Keccak-f of its inputs
    SWAP,     // if bit c of lane a is set, four input lanes from d change places with four from b
    COMPARE,  // refuse unless lane a equals bytes [b, b + 8) of the record
    BITS      // d = c xor bits [b mod 64, + b / 256) of lane a
  };
  u32 type, d, a, b;
  u64 c;
};
// Phase 2 computes the wires, in order.
struct Wire {
  enum : u8 {
    VIEW,    // map of (lane0 xor lane1) + x^64 (lane2 xor lane3)
    SUM,     // constant k, wires, multiples of wires and products of two wires
    PUBLIC,  // word k of the statement
    HINT     // writes lanes 0 and 2, and is then a view of them
  };
  enum : u8 { COPY, INVERT, DECOMPOSE };  // a hint holds wire source, its inverse, or its 8 symbols over the wires plain[first_plain..]
  u8 type = 0, depth = 0, op = 0, live = 1;
  u32 map = 0, k = 0, source = 0, lane[4] = {NO_LANE, NO_LANE, NO_LANE, NO_LANE};
  u32 first_plain = 0, plain = 0, first_scaled = 0, scaled = 0, first_product = 0, products = 0;
};
struct Scaled { u32 wire, constant; };
struct Product { u32 u, v; };
struct FixedRow {  // (lane0 xor lane1 xor lane4) + x^64 (lane2 xor lane3 xor lane5) = value
  u32 lane[6], unused[2];
  F value;
};

struct Program {
  u32 calls = 0, hints = 0, public_words = 0, record_bytes = 0, depth = 0, symbol_map = 0;
  std::vector<LaneOp> ops;
  std::vector<Wire> wires;
  std::vector<u32> plain, zero;  // zero: the wires that must vanish
  std::vector<Scaled> scaled;
  std::vector<Product> products;
  std::vector<F> constants, maps;  // constant 0 is zero; a map is 128 images, and map 0 is the identity
  std::vector<FixedRow> fixed;

  u32 lanes() const { return 50 * (calls + hints / 12 + 1); }
  u32 hint_lane(u32 h) const { return in_lane(calls + h / 12, h % 12 * 2); }
  void write(const std::string& path) { transfer(path, true); }
  void read(const std::string& path) { transfer(path, false); }

 private:
  void transfer(const std::string& path, bool out) {
    FILE* f = fopen(path.c_str(), out ? "wb" : "rb");
    if (!f) throw std::runtime_error("cannot open " + path);
    auto bytes = [&](void* p, size_t n) {
      if (n && (out ? fwrite(p, n, 1, f) : fread(p, n, 1, f)) != 1) throw std::runtime_error("short program file");
    };
    auto section = [&](auto& v) {
      u64 n = v.size();
      bytes(&n, 8);
      if (n >> 28) throw std::runtime_error("malformed program file");
      v.resize(n);
      bytes(v.data(), n * sizeof v[0]);
    };
    bytes(&calls, 24);
    section(ops), section(wires), section(plain), section(zero), section(scaled), section(products), section(constants), section(maps), section(fixed);
    fclose(f);
  }
};
static_assert(sizeof(LaneOp) == 24 && sizeof(Wire) == 56 && sizeof(FixedRow) == 48);
}  // namespace wallet
