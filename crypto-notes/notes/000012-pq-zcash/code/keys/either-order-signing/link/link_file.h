// The link's circuit file: a header, the shape of the proof, the circuit of the hash calls, and the section that describes the lane.
// Words: "link", 14 numbers of the shape, the lengths of the two parts, the parts. The section is the one that Lean's laneOk reads.
#pragma once
#include <memory>
#include "../../../shared/wallet-proof/circuit.h"
#include "lane_prover.h"

namespace link_proof {
using wallet::Digest;
constexpr u64 MAGIC = 0x6b6e696c, LANE = 0x656e616c;
constexpr int DOMAIN = 1;                               // of the link's calls of Keccak
constexpr int HASH_BITS = 8, LANE_BLOCKS = lane::ND;    // bits of a block's index
constexpr int ROW_WORDS = 42, KINDS = 3;                // a row of the table holds a lane block, or the first or second part of a hash block
constexpr int KD_WORDS = 8, CHAIN_BYTES = 128;
enum { PUBLIC = 2, HASHED = 1, FIRST_HASHED = 17, FREE = 0 };

inline std::vector<u64> write_section(const lane::Spec& s, const u64 pid[4]) {
  size_t out = s.w_t.size() + s.w_h.size() + s.w_e.size();
  std::vector<u64> w{LANE, 1, lane::Q, s.psi, u64(s.rows), u64(s.cols + 65536 * s.degree), s.w_r.size(), out, s.cap, pid[0], pid[1], pid[2], pid[3]};
  for (long v : s.w_r) w.push_back(v);
  for (long v : s.w_t) w.insert(w.end(), {u64(v), PUBLIC});
  for (size_t i = 0; i < s.w_h.size(); i++) w.insert(w.end(), {u64(long(s.w_h[i])), u64(i ? HASHED : FIRST_HASHED)});
  for (long v : s.w_e) w.insert(w.end(), {u64(v), FREE});
  for (auto& b : s.hash_blocks) w.insert(w.end(), b.begin(), b.end());
  w.insert(w.end(), s.matrix.begin(), s.matrix.end());
  return w;
}

struct File {
  wallet::Shape shape;
  std::vector<u64> circuit_words, section;
  std::vector<u64> words() const {
    const auto& s = shape;
    std::vector<u64> w{MAGIC, u64(s.block_bits), u64(s.queries), u64(s.depth), u64(s.root_bits), u64(s.seeds), u64(s.agreement), u64(s.point_grind), s.id,
                       u64(s.mode), s.network, s.branch, s.chain_id, u64(s.extra_words), u64(s.margin), circuit_words.size(), section.size()};
    w.insert(w.end(), circuit_words.begin(), circuit_words.end()), w.insert(w.end(), section.begin(), section.end());
    return w;
  }
  static File parse(const std::vector<u64>& w) {
    if (w.size() < 17 || w[0] != MAGIC || w[15] > w.size() || w[16] > w.size() || 17 + w[15] + w[16] != w.size()) throw std::runtime_error("malformed link file");
    for (int i : {1, 2, 3, 4, 5, 6, 7, 9, 13, 14}) if (w[i] >> 16) throw std::runtime_error("shape out of range");
    File f{{int(w[1]), int(w[2]), int(w[3]), int(w[4]), int(w[5]), int(w[6]), int(w[7]), w[8], int(w[9]), w[10], w[11], w[12], int(w[13]), int(w[14])}, {}, {}};
    f.circuit_words.assign(w.begin() + 17, w.begin() + 17 + w[15]), f.section.assign(w.begin() + 17 + w[15], w.end());
    return f;
  }
};

// A loaded file. The circuit's format is that of the committed table, with the lane's blocks, and its digest covers the whole file.
struct Link {
  wallet::Circuit circuit;
  wallet::Format& table = circuit.format;
  int hash_blocks = circuit.format.blocks;
  lane::Lane lane;
  Digest pid;
  int pads = 0, rounds = 0;
  bool tie = true;  // tests: false leaves out the constraints on t1

  // Throws if the file is malformed or fails one of (N1)-(N3).
  explicit Link(const File& f, int force_quotient = 0) : circuit(plain(f.shape), f.circuit_words) {
    const auto& s = f.section;
    auto require = [](bool ok, const std::string& why = "malformed lane section") { if (!ok) throw std::runtime_error(why); };
    require(s.size() > 13 && s[0] == LANE && s[1] == 1 && s[2] == lane::Q && s[4] <= 8 && s[5] >> 18 == 0 && s[6] <= 23 && s[7] <= 69 && s[8] >> 27 == 0 && s[3] < lane::Q);
    lane::Spec spec;
    spec.psi = s[3], spec.rows = s[4], spec.cols = s[5] & 65535, spec.degree = s[5] >> 16, spec.cap = s[8], spec.force_quotient = force_quotient;
    size_t at = 13, out = 13 + s[6];
    require(spec.cols <= 16 && s.size() > out + 2 * s[7]);
    auto weight = [&](u64 v) { require(long(v) > -(1 << 23) && long(v) < 1 << 23); return int(long(v)); };
    for (; at < out; at++) spec.w_r.push_back(weight(s[at]));
    for (size_t i = 0; i < s[7]; i++, at += 2) (s[at + 1] == PUBLIC ? spec.w_t : s[at + 1] == FREE ? spec.w_e : spec.w_h).push_back(weight(s[at]));
    size_t blocks = 4 * ((spec.rows * spec.w_h.size() + 7) / 8);
    require(s.size() == at + 2 * blocks + 256 * spec.rows * spec.cols);
    for (auto& b : spec.hash_blocks)
      for (size_t i = 0; i < blocks; i++, at++) require(s[at] < u64(circuit.format.blocks)), b.push_back(s[at]);
    for (; at < s.size(); at++) require(s[at] < lane::Q), spec.matrix.push_back(s[at]);
    require(write_section(spec, &s[9]) == s);  // the tags and their order
    std::string why = lane.load(spec);
    require(why.empty(), why);
    std::copy(&s[9], &s[13], pid.begin());
    require(circuit.format.instance_bits == HASH_BITS && f.shape.block_bits == 0 && f.shape.extra_words == KD_WORDS, "shape out of range");
    table.extra_words = KD_WORDS, table.call_blocks = hash_blocks, table.blocks = first_row(KINDS), table.table_cells = ROW_WORDS / 2;
    table.instance_bits = HASH_BITS + 2, table.kind_bits = 2, table.domain = DOMAIN;
    require(lane.bits <= 64 * ROW_WORDS && wallet::WIRES + table.words <= 2 * ROW_WORDS, "the lane does not fit its blocks");
    // quotient of step 1; the lane's steps, with three pads for the wallet proof's values a; layer 0; the round on the kind of block; step 3
    int lane_words = 0, radix = 0;
    for (auto& st : lane::steps()) lane_words += st.words;
    for (int m : table.symbol_radix()) radix += m - 1;
    pads = 2 + lane_words + 3 + 8 * (HASH_BITS / 2) + 55 + 2 * (KINDS - 1) + 4 * radix;
    rounds = 1 + table.first_steps() + 1 + lane::STEPS + HASH_BITS / 2 + 7 + 1 + 4 + 1 + 4 + 1 + 2 + 1 + 1 + 5;
    table.more_pads = pads - table.pads(), table.more_rounds = rounds - table.rounds();
    table.validate();
    std::vector<u64> all = f.words();
    wallet::chain(circuit.digest, wallet::CIRCUIT, all.data(), all.size());
  }
  Link(const Link&) = delete;
  int first_row(int kind) const { return kind ? LANE_BLOCKS + (kind - 1) * ((hash_blocks + 15) / 16 * 16) : 0; }
  int key_bytes() const { return 16 * lane.packs(); }                            // planes of one shifted key
  int chain_calls() const { return key_bytes() / CHAIN_BYTES; }
  long proof_bytes() const { return table.record_bytes() - 8 * (4 + KD_WORDS); } // without the item and the digests of the keys

 private:
  static wallet::Shape plain(wallet::Shape s) { return s.extra_words = 0, s; }
};

// The digest of a shifted key: a chain of calls over its planes, from pid
inline Digest key_digest(const Link& l, int row, const u8* planes) {
  Digest s = l.pid;
  for (int i = 0; i < l.chain_calls(); i++) {
    u64 x[25] = {s[0], s[1], s[2], s[3]};
    memcpy(x + 4, planes + CHAIN_BYTES * i, CHAIN_BYTES);
    x[wallet::TAG_LANE] = wallet::tag(0, 0, 16 | row << 8 | i << 16);
    wallet::keccak_f(x);
    memcpy(s.data(), x, 32);
  }
  return s;
}
}  // namespace link_proof
