// shape.h: the parameters of a wallet proof and the sizes that follow from them.
// The names in brackets are those of the Lean reference verifier (ReferenceVerifier.NL).
#pragma once
#include <algorithm>
#include <cstdio>
#include <stdexcept>
#include <string>
#include "keccak.h"

namespace wallet {
// Fourteen numbers, in the order in which the circuit digest reads them.
struct Shape {
  int block_bits = 1;    // [cb] a coefficient holds 2^block_bits blocks
  int queries = 25;      // [t] opened columns, one in each stratum
  int depth = 10;        // [dd] bits of a point below its root
  int root_bits = 1;     // [cf] a stratum has 2^root_bits roots
  int seeds = 177;       // [rho] pairs of seeds, r0 + 1
  int agreement = 1878;  // n1
  int point_grind = 13;  // [gq]
  u64 id = 0;            // number for the type of proof, public word 5
  int mode = 15;         // [md] SHAKE128 calls, salted columns with their key in the first steps
  u64 network = 0, branch = 0, chain_id = 0;
  int extra_words = 0;  // [xq] public words after the first four
  int margin = 4;       // [X] rounds are ground to an error of 2^-(128 + margin)

  // "cb,t,dd,cf,rho,n1,gq,id[,md,network,branch,chain,xq,X]"
  static Shape parse(const std::string& text) {
    u64 v[14] = {0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 4};
    int n = 0;
    for (const char* p = text.c_str(); *p && n < 14; p += *p == ',') v[n++] = strtoull(p, (char**)&p, 0);
    if (n < 8) throw std::runtime_error("a shape has at least eight numbers");
    return Shape{int(v[0]), int(v[1]), int(v[2]), int(v[3]), int(v[4]), int(v[5]), int(v[6]), v[7], int(v[8]), v[9], v[10], v[11], int(v[12]), int(v[13])};
  }
};

// A shape together with the header of an expanded circuit.
struct Format : Shape {
  int blocks = 0;         // [NB]
  int instance_bits = 0;  // [NI]
  int words = 0;          // [nwd] words of a block besides its 44 words of wires
  int copy_bits = 0;      // [kb] a repeated row has 2^copy_bits copies
  // For proofs built on this one: 16 * domain is added to the kind of every call, and there may be further pads and rounds.
  // Its table may be laid out otherwise: 'blocks' rows of table_cells cells, with kind_bits more bits of index, that hold call_blocks hash calls among other data.
  int domain = 0, more_pads = 0, more_rounds = 0, kind_bits = 0, table_cells = 0, call_blocks = 0;
  int hash_blocks() const { return call_blocks ? call_blocks : blocks; }
  int call_cells() const { return 22 + words / 2; }
  int layer_bits() const { return instance_bits - kind_bits; }
  u64 tag(u64 kind, u64 number, u64 index = 0) const { return wallet::tag(kind + 16 * domain, number, index); }

  int salt_words() const { return mode / 2 % 2 * 8 + mode / 8 * 2; }                                           // [CS]
  int block_cells() const { return table_cells ? table_cells : call_cells(); }                                                           // [CLB]
  int data_cells() const { return block_cells() << block_bits; }                                               // [CX]
  int column_cells() const { return data_cells() + 3; }                                                        // and ring rows with the offset, pads, masks
  int column_words() const { return 2 * column_cells() + salt_words(); }
  int key_words() const { return mode / 4 % 2 ? (2 * column_cells() + salt_words() + 1) / 4 * 4 : 0; }         // [CK]
  std::array<int, 4> symbol_radix() const { return {table_cells ? (8 * table_cells + 67) / 64 : 5, 8 * block_cells() + 4 > 320 ? 5 : 4, 4, 4}; }           // [RD]
  int mask_places() const { return std::max(32, (queries + 17) / 16 * 16); }                                   // [ZN]
  int pads() const {
    auto r = symbol_radix();
    return 2 + 4 * (8 * (instance_bits / 2) + 2 * (instance_bits % 2) + 55) + 4 * (r[0] + r[1] + r[2] + r[3] - 4) + 2 * ((1 << block_bits) - 1) + more_pads;
  }
  int pad_place(int i) const { return i ? mask_places() + i : mask_places() - 1; }  // coefficient that holds pad i
  int dimension() const {                                                           // [kd] k
    return (std::max(mask_places() + ((blocks + (1 << block_bits) - 1) >> block_bits), mask_places() + 1 + pads()) + 15) / 16 * 16;
  }
  int folded_length() const { return dimension() / 16; }               // [HH]
  int response_length() const { return dimension() + seeds - 1; }      // [K1] words of g
  int packed_length() const { return dimension() + 127; }              // symbols of g2
  int tested_rows() const { return 8 * data_cells() + 20; }            // [NKR]
  static int bits_for(int n) { return n > 1 ? 32 - __builtin_clz(n - 1) : 0; }
  // The last five rounds fold indices modulo 1,024. What was sent and the rows come in parts of that length.
  int sent_bits() const { return std::max(11, bits_for(std::max(response_length(), packed_length()))); }  // 2^sent_bits points fix g and g2
  int sent_parts() const { return std::max(2, (std::max(response_length(), packed_length()) + 1023) / 1024); }
  int row_parts() const { return (tested_rows() + 1023) / 1024; }
  int seed_bits() const { return std::max(8, bits_for(seeds)); }
  int stratum_bits() const { return depth + root_bits; }               // [nb]
  int points() const { return queries << stratum_bits(); }             // n0
  int lane_points() const { return queries > 56 ? 6 : 4; }             // an answer's lanes 6 to 19 name the points, this many each
  int point_lane(int i) const { return 6 + i / lane_points(); }
  int point_shift(int i) const { return 64 / lane_points() * (i % lane_points()); }
  int roots() const { return queries << root_bits; }
  int levels() const { return depth / 2; }                             // of 4-ary nodes
  int head_words() const { return 4 + extra_words + key_words(); }     // absorbed before the roots
  int cap_words() const { return head_words() + 4 * roots(); }         // [nc]
  static int calls_for(int lanes) { return std::max(1, (lanes + MESSAGE_LANES - 1) / MESSAGE_LANES); }  // [nblk]
  int column_calls() const { return 1 + (column_words() - 5) / MESSAGE_LANES; }
  int seed_calls() const { return (2 * seeds + MESSAGE_LANES + 3) / (MESSAGE_LANES + 4); }
  int first_steps() const { return (layer_bits() + 6) / 8; }  // empty steps that draw the first challenges
  int grind(int degree) const {                                // [gx] ground bits for a round of this degree
    int g = 0;
    while ((1 << g) < degree) g++;
    return 4 + g + std::min(std::max(margin - 4, 0), 8);
  }
  enum { RESPONSE_LAG = 4, NONCE_BYTES = 4 };
  int rounds() const { return 1 + first_steps() + 1 + 4 * ((instance_bits + 1) / 2 + 7) + 4 + 1 + 4 + (block_bits > 0) + 1 + 2 + 1 + 1 + 5 + more_rounds; }
  int query_bytes() const { return 8 * column_words() + 96 * levels() + 32 * root_bits; }
  // Record: item | extra words | key | digest of the first steps | messages, each with its nonce | openings.
  long record_bytes() const {
    long clear = 4 + 16 + 3 + 12 + folded_length() + 30;  // a, s, cross terms, two rounds, h, five rounds
    return 8L * head_words() + 32 + 8L * response_length() + 16 * (pads() - 4 + clear) + 2 * packed_length() + NONCE_BYTES * rounds() + long(queries) * query_bytes();
  }
  enum { MAX_BLOCK_BITS = 5, MAX_INSTANCE_BITS = 20 };
  void validate() const {
    bool ok = mode == 15 && block_bits <= MAX_BLOCK_BITS && root_bits <= 1 && depth % 2 == 0 && depth >= 2 && stratum_bits() <= 16 && points() <= 65536 && queries >= 1 &&
              queries <= 84 && seeds >= 1 && seeds <= 4096 && words % 2 == 0 && words >= 28 && words <= 34 && block_bits + 7 <= instance_bits &&
              instance_bits <= MAX_INSTANCE_BITS && copy_bits <= instance_bits && blocks <= 1 << instance_bits && extra_words % 4 == 0 && extra_words <= 8 &&
              points() >= 2048 && 1 << sent_bits() <= (points() + 4095) / 4096 * 4096 && point_grind <= 24;
    if (!ok) throw std::runtime_error("shape out of range");
  }
};
}  // namespace wallet
