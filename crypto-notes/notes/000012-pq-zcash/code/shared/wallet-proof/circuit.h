// circuit.h: loads a circuit file, expands it, and computes the digest that starts the transcript.
// File: 8 header words (id, first block, end of blocks, words a block, lg copies, first moved block, 1, capacity), then 32 sections
// of rows that repeat over the copies and 32 of single rows. Sections 0-2: a b = c; 3: linear; 8, 16-23, 24-31: c = sum a_i b_i.
// An entry is (block << 8 | word, three coefficients). ../flat-proof/sample_circuit.py writes small files of this kind.
#pragma once
#include <fstream>
#include <iterator>
#include "shape.h"

namespace wallet {
// Words of a block. The file numbers them from 166 on; here they follow the 44 words of committed wires.
enum Word { WIRES = 44, COUNTER = 44, FLAGS = 45, MESSAGE = 46, KEY = 54, CURRENT = 58, OUT = 62, X = 66, Y = 67, CARRY = 68, CARRY_OUT = 69, AND = 70, FILE_WORD = 166 };
enum { POSITIONS = 4096, GLUE_ROW = 62, GLUE_SLOTS = 44, PRODUCT_SLOTS = 36, IDLE = 4095, MAX_WORDS = 100, FIRST_NODE = POSITIONS + 64 * MAX_WORDS };

struct Entry {
  u32 block, word;
  bool moved;  // in a repeated row, the block moves with the copy
  u64 coefficient[3];
};
// One form of the glue: kind 0, 1, 2 for A, B, C; slots 0-31 make four sums of eight terms, 32-35 products, 36-43 linear rows.
struct GlueRow {
  int kind, slot;
  bool repeated;
  u32 instance;
  std::vector<Entry> entries;
};
inline int glue_constraint(int slot) { return slot < 32 ? slot / 8 : slot - 28; }

// The forms of one layer as a graph of XORs. Variable p < 4096 is entry p of the layer below, variable 4096 + 64 w + b is
// bit b of word w, and FIRST_NODE + i is node i; -1 is none. At position p, A = g0 + g3, B = g1 + g3 and C = g2 + g3 + g4.
struct Layer {
  std::vector<std::array<int, 3>> nodes;
  std::array<std::array<int, POSITIONS>, 5> gate;
  std::array<u8, POSITIONS> check{};
};

inline int position(int group, int nibble) { return 7 - nibble / 2 + 8 * (nibble % 2) + 16 * group; }
inline constexpr u32 BLAKE3_IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
inline constexpr u8 BLAKE3_PERMUTATION[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
inline int state_index(int g, int t) { return 4 * t + (g + g % 8 / 4 * t) % 4; }  // word t of G number g
// Place (word * 64 + bit) of the committed wire of plane 0 for G number g: the carry into nibble j of adder a < 6, or nibble j of the rotated word (a = 6).
inline int wire_place(int g, int a, int j) {
  auto carry = [&](int adder, int nibble) { return 192 * (g / 4) + position(g % 4 / 2 + 2 * adder, 8 * (g % 2) + nibble); };
  if (a < 6) return carry(a, j);
  return j < 6 ? carry(j, 0) : 64 * (42 + g % 4 / 2) + 32 * (g % 2) + 2 * (g / 4) + j - 6;
}

// Layer l reads plane l, the bits congruent to l modulo 4; a word of the state is then 8 forms.
inline Layer build_layer(int l) {
  Layer L;
  for (auto& g : L.gate) g.fill(-1);
  using Plane = std::array<int, 8>;
  auto node = [&](int a, int b, int c) { return L.nodes.push_back({a, b, c}), FIRST_NODE + int(L.nodes.size()) - 1; };
  auto sum = [&](int a, int b) { return a < 0 ? b : b < 0 ? a : node(a, b, -1); };
  auto bit = [](int word, int b) { return POSITIONS + 64 * word + b; };
  auto half = [&](int word, int i) {  // 32-bit half i from this word on
    Plane p;
    for (int j = 0; j < 8; j++) p[j] = bit(word + i / 2, 32 * (i % 2) + 4 * j + l);
    return p;
  };
  auto xor_rotate = [&](const Plane& a, const Plane& b, int nibbles) {
    Plane p;
    for (int j = 0; j < 8; j++) p[(j + 8 - nibbles) % 8] = sum(a[j], b[j]);
    return p;
  };
  Plane v[16];
  for (int i = 0; i < 8; i++) v[i] = half(KEY, i);
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 8; j++) v[8 + i][j] = BLAKE3_IV[i] >> (4 * j + l) & 1 ? bit(FLAGS, 56) : -1;
  for (int i = 0; i < 4; i++) v[12 + i] = half(COUNTER, i);
  for (int j = 2; j < 8; j++) v[14][j] = v[15][j] = -1;  // length and flags have 8 bits
  int order[16];
  for (int i = 0; i < 16; i++) order[i] = i;
  for (int g = 0; g < 56; g++) {
    auto at = [&](int a, int j) { return position(g % 4 / 2 + 2 * a + 16 * (g / 4), 8 * (g % 2) + j); };
    auto committed = [&](int a, int j) { return POSITIONS + wire_place(g, a, j); };
    auto add = [&](int a, const Plane& p, const Plane& q) {
      Plane s;
      for (int j = 0; j < 8; j++) {
        int z = at(a, j), carry = l ? z : j ? committed(a, j) : -1;
        s[j] = node(p[j], q[j], carry);
        if (l == 3 && j == 7) continue;  // the carry out of bit 31 is dropped
        L.gate[0][z] = p[j], L.gate[1][z] = q[j], L.gate[3][z] = carry;
        if (l == 3) L.gate[2][z] = committed(a, j + 1);
      }
      return s;
    };
    Plane &a = v[state_index(g, 0)], &b = v[state_index(g, 1)], &c = v[state_index(g, 2)], &d = v[state_index(g, 3)];
    a = add(1, add(0, a, b), half(MESSAGE, order[2 * (g % 8)]));
    d = xor_rotate(d, a, 4), c = add(2, c, d), b = xor_rotate(b, c, 3);
    a = add(4, add(3, a, b), half(MESSAGE, order[2 * (g % 8) + 1]));
    d = xor_rotate(d, a, 2), c = add(5, c, d);
    Plane before = b;
    for (int j = 0; j < 8; j++) {  // rotation by 7: bit i + 8 becomes bit i + 1, one plane up
      int z = at(6, j);
      L.gate[2][z] = l < 3 ? before[(j + 2) % 8] : sum(before[(j + 2) % 8], committed(6, (j + 1) % 8));
      L.gate[4][z] = c[(j + 2) % 8];
      b[j] = l ? z : committed(6, j);
    }
    if (g % 8 == 7) {
      int next[16];
      for (int i = 0; i < 16; i++) next[i] = order[BLAKE3_PERMUTATION[i]];
      memcpy(order, next, sizeof order);
    }
  }
  for (int n = 0; n < 16; n++) {  // check positions: selectors, upper output half, adder, AND, output
    int b = 4 * n + l;
    auto put = [&](int group, int A, int B, int C) {
      int z = position(224 + group, n);
      L.gate[0][z] = A, L.gate[1][z] = B, L.gate[2][z] = C, L.check[z] = 1;
    };
    for (int w = 0; w < 4; w++) {
      for (int j = 0; j < 3; j++) put(4 * j + w, bit(FLAGS, 57 + 2 * j + w / 2), sum(bit(CURRENT + w, b), bit((j ? MESSAGE + 4 * j - 4 : KEY) + w, b)), -1);
      int low = v[2 * w + n / 8][n % 8], high = v[8 + 2 * w + n / 8][n % 8];
      put(12 + w, bit(FLAGS, 63), node(bit(CURRENT + w, b), bit(KEY + w, b), high), -1);
      put(20 + w, -1, -1, node(bit(OUT + w, b), low, high));
    }
    int x = sum(bit(X, b), bit(CARRY, b)), y = sum(bit(Y, b), bit(CARRY, b));
    put(16, x, y, sum(bit(CARRY, b), b < 63 ? bit(CARRY, b + 1) : bit(CARRY_OUT, 0)));
    put(17, bit(X, b), bit(Y, b), bit(AND, b));
    if (b) put(18, -1, -1, b == 1 ? sum(bit(CARRY, 0), bit(CARRY_OUT, 1)) : bit(CARRY_OUT, b));
  }
  return L;
}

inline std::vector<u64> read_words(const std::string& path) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f) throw std::runtime_error("cannot read " + path);
  std::vector<u64> w(size_t(f.tellg()) / 8);
  f.seekg(0), f.read((char*)w.data(), 8 * w.size());
  return w;
}

struct Circuit {
  Format format;
  std::vector<GlueRow> rows;
  std::array<Layer, 4> layers;
  std::vector<u64> expanded;  // the expanded circuit as Lean's nlOf reads it
  Digest digest{};            // cid: the first state of the transcript

  Circuit(const Shape& shape, const std::vector<u64>& file) {
    static_cast<Shape&>(format) = shape;
    read_rows(file);
    for (int l = 0; l < 4; l++) layers[l] = build_layer(l);
    format.validate();
    expand();
    compute_digest(file);
  }
  int copies(const GlueRow& r) const { return r.repeated ? 1 << format.copy_bits : 1; }

 private:
  static void require(bool ok) {
    if (!ok) throw std::runtime_error("malformed circuit file");
  }
  void read_rows(const std::vector<u64>& file) {
    require(file.size() >= 8 && file[6] == 1 && file[4] <= 13 && file[1] <= file[2] && file[2] - file[1] <= 1 << Format::MAX_INSTANCE_BITS && file[3] <= 56);
    u64 first = file[1], moved = file[5], kb = file[4], mask = (1ull << kb) - 1, repeated[32], used = 0;
    require(first % (mask + 1) == 0 && moved % (mask + 1) == 0);
    format.blocks = file[2] - first, format.words = file[3], format.copy_bits = kb;
    size_t o = 8;
    for (int single = 0; single < 2; single++)
      for (int s = 0; s < 32; s++) {
        require(o + 2 <= file.size() && file[o] <= file.size() && file[o + 1] <= file.size() && o + 2 + file[o] + 4 * file[o + 1] <= file.size());
        u64 count = file[o], total = file[o + 1];
        const u64 *end = file.data() + o + 2, *entry = end + count;
        o += 2 + count + 4 * total;
        require(!count || s <= 3 || s == 8 || s >= 16);
        require(total == (count ? end[count - 1] : 0));
        if (!single) repeated[s] = count << kb;
        u64 per_instance = s == 3 ? 8 : 4;
        for (u64 r = 0; r < count; r++) {
          u64 from = r ? end[r - 1] : 0, number = single ? repeated[s] + r : r << kb, group = number >> kb;
          require(from <= end[r] && end[r] <= total && end[r] - from < 1 << 20 && number >> 32 == 0);
          if (from == end[r]) continue;
          int place = group % per_instance;
          GlueRow row{s < 3 ? s : s < 16 ? 2 : s >= 24, s < 3 ? 32 + place : s == 3 ? 36 + place : 8 * place + (s > 8 ? s % 8 : 0), !single,
                      u32((group / per_instance << kb) + (number & mask)), {}};
          row.entries.reserve(end[r] - from);
          for (u64 i = from; i < end[r]; i++) {
            const u64* x = entry + 4 * i;
            u64 block = (x[0] >> 8) - first, word = (x[0] & 255) - FILE_WORD;
            bool moves = !single && x[0] >> 8 >= moved;
            require(block + (moves ? mask : 0) < u64(format.blocks) && word < u64(format.words) && (!moves || block % (mask + 1) == 0));
            row.entries.push_back({u32(block), u32(WIRES + word), moves, {x[1], x[2], x[3]}});
          }
          used = std::max<u64>(used, row.instance + copies(row));
          rows.push_back(std::move(row));
        }
      }
    require(o == file.size());
    format.instance_bits = format.block_bits + 7;
    while ((1ull << format.instance_bits) < std::max<u64>(used, format.blocks)) format.instance_bits++;
  }
  void expand() {
    auto& w = expanded;
    w = {u64(format.blocks), u64(format.instance_bits), u64(format.words), u64(format.copy_bits), rows.size()};
    for (auto& r : rows) {
      w.push_back(r.kind | r.slot << 8 | r.repeated << 16 | u64(r.instance) << 24 | u64(r.entries.size()) << 44);
      for (auto& e : r.entries) w.insert(w.end(), {u64(e.block) << 16 | e.word << 1 | e.moved, e.coefficient[0], e.coefficient[1], e.coefficient[2]});
    }
    auto pack = [&](int a, int b, int c) { w.push_back(u64(a + 1) | u64(b + 1) << 21 | u64(c + 1) << 42); };
    for (auto& L : layers) {
      w.push_back(L.nodes.size());
      for (auto& n : L.nodes) pack(n[0], n[1], n[2]);
      for (int p = 0; p < POSITIONS; p++) pack(L.gate[0][p], L.gate[1][p], L.gate[2][p]), pack(L.gate[3][p], L.gate[4][p], L.check[p]);
    }
  }
  void compute_digest(const std::vector<u64>& file) {
    const Format& f = format;
    u64 options = 4 + 32 * f.salt_words() + 512 * (f.mode / 4 % 2) + 1024 * f.extra_words;
    u64 shape[16] = {0x4c4e, u64(f.block_bits), u64(f.queries), u64(f.depth), u64(f.root_bits), u64(f.seeds), u64(f.agreement), u64(f.point_grind),
                     u64(std::max(4, f.margin)), file.size(), 24, f.id, options, f.network, f.branch, f.chain_id};
    u64 lengths[2] = {file.size(), expanded.size()};
    chain(digest, SHAPE, shape, 16);
    chain(digest, CIRCUIT, file.data(), file.size());
    chain(digest, EXPANDED, expanded.data(), expanded.size());
    chain(digest, LENGTHS, lengths, f.network ? 2 : 0);
  }
};

// The transposed pass of a layer: w holds weights on the variables below FIRST_NODE; in(k, p) is the weight on A, B, C (k = 0, 1, 2)
// or their sum (k = 3) at position p. Weights on bits of words accumulate; those on the layer below are replaced.
template <class T, class In>
void pull_back(const Layer& L, std::vector<T>& w, In in) {
  w.resize(FIRST_NODE);
  w.resize(FIRST_NODE + L.nodes.size());
  std::fill(w.begin(), w.begin() + POSITIONS, T());
  for (int k = 0; k < 5; k++)
    for (int p = 0; p < POSITIONS; p++)
      if (L.gate[k][p] >= 0) w[L.gate[k][p]] += in(k < 4 ? k : 2, p);
  for (size_t i = L.nodes.size(); i--;)
    for (int c : L.nodes[i])
      if (c >= 0) w[c] += w[FIRST_NODE + i];
}
}  // namespace wallet
