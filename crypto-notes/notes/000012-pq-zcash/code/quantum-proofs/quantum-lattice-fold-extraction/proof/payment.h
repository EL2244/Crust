// The relation of a payment with two inputs and two outputs: 17 BLAKE3 calls, two paths in a tree
// whose hash is an SIS map, the balance of the values, and filler.
#pragma once
#include "relation.h"

namespace fold {

using u32 = uint32_t;
using Digest = std::array<u32, 8>;
constexpr u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
enum { START = 1, END = 2, ROOT = 8, KEYED = 16 };
constexpr int VALUE_BITS = 51, DEPTH = 30, CALLS = 17;

// A linear form in the relation's atoms, with its value when a witness is being written.
struct Wire {
  i64 value = 0;
  std::vector<std::pair<int, u64>> form;
  bool fresh = false;  // a private message word, which its first use defines
  Wire &add(const Wire &o, i64 scale = 1) {
    value += scale * o.value;
    for (auto [atom, c] : o.form) form.push_back({atom, mul(c, from_int(scale))});
    return *this;
  }
};
using Words = std::array<Wire, 8>;

// A node of the tree is a vector of residues, read as 36 bits each. A leaf holds the eight words of a
// note commitment in its first eight residues, and zeros after them.
using Node = std::vector<u64>;
struct TreeHash {
  int rows, bits, elements, padded;
  Lanes<u64> by_column, by_row;
  TreeHash(int rows, Stream s) : rows(rows), bits(36 * rows), elements((bits + D - 1) / D), padded((rows + 7) / 8 * 8) {
    by_column.resize(2 * elements * D * padded), by_row.resize(rows * 2 * elements * D);
    for (int r = 0; r < rows; r++)
      for (int side = 0; side < 2; side++)
        for (int i = 0; i < bits; i++) {
          int c = side * elements * D + i;
          by_column[c * padded + r] = by_row[r * 2 * elements * D + c] = s.residue();
        }
  }
  Node operator()(const Node &left, const Node &right) const {
    Lanes<V> sum(padded / 8);
    for (int side = 0; side < 2; side++)
      for (int r = 0; r < rows; r++)
        for (u64 x = (side ? right : left)[r]; x; x &= x - 1) {
          const V *c = (const V *)&by_column[(side * elements * D + 36 * r + __builtin_ctzll(x)) * padded];
          for (int v = 0; v < padded / 8; v++) sum[v] = vadd(sum[v], c[v]);
        }
    Node out(rows);
    for (int r = 0; r < rows; r++) out[r] = lane(sum[r / 8], r % 8) % P;
    return out;
  }
  // The weight of each input bit when row r has the weight row[r].
  void transpose(const K *row, std::vector<K> &out) const {
    out.resize(2 * elements * D);
    for (size_t c = 0; c < out.size(); c += 8) {
      KVSum s;
      for (int r = 0; r < rows; r++) s.add(montgomery(row[r]), _mm512_load_si512(&by_row[r * out.size() + c]));
      KV v = s.get();
      for (int l = 0; l < 8; l++)
        for (int j = 0; j < 4; j++) out[c + l].c[j] = lane(v.c[j], l) % P;
    }
  }
};

struct Spend {
  Digest nullifier_key, approval_key, diversifier, rho, randomness, salt;
  u64 value;
  u32 position;
  std::vector<Node> siblings;
};
struct Output {
  Digest address, randomness;
  u64 value;
};
struct Secrets {
  Spend in[2];
  Output out[2];
  std::vector<uint8_t> filler;  // bits
};

// The public input is a list of residues: the anchor, two nullifiers, two commitments to approval keys,
// two note commitments, the recovery tag, the image of the filler, and what the balance needs.
class Payment : public Relation {
 public:
  TreeHash tree;
  int filler_bits, entries = 0;  // entries counts those in use
  // Faults that a test plants in the writer. Each changes one word and computes on, so that one constraint fails.
  enum { HONEST, INPUT_D, INPUT_B, STATE_LOW, STATE_HIGH, LEAF, NULLIFIER_KEY, APPROVAL_KEY, OUTPUT_RHO } tamper = HONEST;

  Payment(int tree_rows, int filler_bits, const std::string &label = "payment")
      : tree(tree_rows, key_stream(Bytes(label.begin(), label.end()), "tree")), filler_bits(filler_bits) {
    name = label + " " + std::to_string(tree_rows) + " " + std::to_string(filler_bits);
    h1 = 20;
    Stream s = key_stream(Bytes(name.begin(), name.end()), "filler");
    std::vector<u64> key(2 * filler_elements() * D);
    for (u64 &a : key) a = s.residue();
    if (filler_bits) filler_map = RingMap(key, filler_elements(), 2 * D);
  }

  // Lays out the strips and records the constraints. Call it once, after construction.
  void compile() {
    tree_first = G_STRIPS + FEED_STRIPS;
    int first = tree_first + tree.elements * 2 * DEPTH / h1;
    Secrets none{};
    for (Spend &s : none.in) s.siblings.assign(DEPTH, Node(tree.rows));
    none.filler.resize(filler_bits);
    run(none, nullptr);
    bits = DenseRegion(first * h1, next_cell, h1, {BIT0, BIT1, BIT2});
    strips = (bits.end() + h1 - 1) / h1, groups = scalar_group(scalar.size() - 1) + 1, rows = std::max(rows, 128);
    word_weight.resize((G_STRIPS * 10 + FEED_STRIPS * 6) * h1);
    entries = (56 * CALLS + 4 * CALLS) * D + 2 * DEPTH * tree.bits + (bits.cells + 2) / 3;
    for (int rot = 0; rot < 32; rot++)
      for (int i = 0; i < 32; i++) powers[rot][i] = 1ULL << (i + 32 - rot) % 32;
  }
  // Writes the witness, and returns the public input that it satisfies.
  Bytes write(const Secrets &s, Witness &w) {
    run(s, &w);
    BitWriter out;
    for (u64 x : pub) out.put(x, 36);
    return out.finish();
  }
  Digest note_commitment(const Spend &s) {
    Secrets probe{{s, s}, {}, std::vector<uint8_t>(filler_bits)};
    Witness w(strips, h1);
    for (Spend &t : probe.in) t.siblings.assign(DEPTH, Node(tree.rows));
    run(probe, &w);
    return spent[0];
  }

  bool weigh(const Bytes &x, const Batch &batch, std::vector<Strip> &out, K &target) override {
    BitReader in(x.data(), x.size());
    std::vector<u64> value(pub.size());
    for (u64 &v : value) v = in.residue();
    in.align();
    if (!in.ok || in.p != in.end || !well_formed(value)) return false;
    bits.clear();
    std::fill(word_weight.begin(), word_weight.end(), K());
    KSum constant;
    auto apply = [&](const Wire &w, const K &weight) {
      for (auto [atom, c] : w.form)
        if (atom >= PUBLIC) constant.add(weight, atom == ONE ? c : mul(c, value[atom - PUBLIC]));
        else (atom >= CELL ? bits.weight[atom - CELL] : word_weight[atom]) += weight * c;
    };
    for (size_t i = 0; i < scalar.size(); i++) apply(scalar[i], batch(scalar_group(i), i % 64));
    for (const Placed &c : placed) apply(c.wire, batch(c.group, c.row));

    static const int shift[10] = {0, 0, 16, 16, 24, 0, 0, 12, 12, 19}, fn[5] = {BIT0, BIT1, XOR01, BIT2, XOR012};
    for (int s = 0; s < G_STRIPS; s++)
      for (int t = 0; t < 10; t++)
        out[s].push_back({fn[t % 5], t / 5 * 32, 32, powers[shift[t]], nullptr, -1, &word_weight[g_atom(s * h1, t)]});
    for (int s = 0; s < FEED_STRIPS; s++)
      for (int t = 0; t < 6; t++)
        out[G_STRIPS + s].push_back({fn[t % 3], t / 3 * 32, 32, powers[0], nullptr, -1, &word_weight[feed_atom(s * h1, t)]});
    weigh_tree(batch, out);
    if (filler_bits) {
      std::vector<K> weight(128);
      for (int r = 0; r < 128; r++) weight[r] = batch(FILLER, r);
      filler_map.transpose(weight.data(), &bits.weight[filler_first]);
    }
    weigh_more(batch);
    bits.terms(out);
    target = K() - constant.get();
    return true;
  }

 protected:
  enum { CELL = 1 << 24, PUBLIC = 1 << 25, ONE = (1 << 26) };
  enum { G_STRIPS = 48, FEED_STRIPS = 4 };
  // Groups of constraints: nodes of the two paths, copies of the path bits, filler, one spare, then the scalar ones.
  enum { NODE = 0, COPY = 2 * (DEPTH + 1), FILLER = COPY + 2 * DEPTH, SPARE, SCALAR };
  struct Placed {
    int group, row;
    Wire wire;
  };
  DenseRegion bits;
  Witness *out = nullptr;
  std::vector<u64> pub;
  int next_cell = 0;

  Wire atom(int id, i64 value, u64 scale = 1) const {
    Wire w{value};
    if (!out) w.form.push_back({id, scale});
    return w;
  }
  Wire constant(i64 c) const { return c ? atom(ONE, c, from_int(c)) : Wire{}; }
  Wire publish(u64 value) {
    pub.push_back(value);
    return atom(PUBLIC + pub.size() - 1, value);
  }
  // A number of n bits, in n new cells.
  Wire number(u64 value, int n) {
    Wire w;
    for (int i = 0; i < n; i++, next_cell++) {
      if (out) bits.set(*out, next_cell, value >> i & 1);
      w.add(atom(CELL + next_cell, value >> i & 1), 1LL << i);
    }
    return w;
  }
  int align_cells() { return next_cell = (next_cell + D - 1) / D * D; }
  void require_zero(const Wire &w) {
    if (!out) scalar.push_back(w);
  }
  void require_zero(int group, int row, const Wire &w) {
    if (!out) placed.push_back({group, row, w});
  }
  // The inputs' values less the outputs' equal a public fee, of two 32-bit words. Each value comes as its bits.
  virtual void balance(const std::vector<Wire> value[4]) {
    Wire low, high;
    for (int n = 0; n < 4; n++)
      for (int i = 0; i < VALUE_BITS; i++) (i < 32 ? low : high).add(value[n][i], (n < 2 ? 1 : -1) * (1LL << i % 32));
    i64 fee = low.value + high.value * (1LL << 32);
    low.add(publish(fee & 0xffffffff), -1), high.add(publish(fee >> 32 & 0xffffffff), -1);
    Wire carry = number((low.value >> 32) + 4, 3).add(constant(-4));
    require_zero(low.add(carry, -(1LL << 32))), require_zero(high.add(carry));
  }
  virtual bool well_formed(const std::vector<u64> &x) const { return (x.back() | x[x.size() - 2]) >> 32 == 0; }
  virtual void weigh_more(const Batch &) {}

 private:
  std::vector<Wire> scalar;
  std::vector<Placed> placed;
  std::vector<K> word_weight, tree_in, tree_out, level_weight;
  RingMap filler_map;
  u64 powers[32][32], ones[D];
  int tree_first = 0, filler_first = 0, next_g = 0, next_feed = 0;
  Digest spent[2];

  int filler_elements() const { return (filler_bits + D - 1) / D; }
  static int scalar_group(int i) { return SCALAR + i / 64; }
  int g_atom(int g, int term) const { return (g / h1 * 10 + term) * h1 + g % h1; }
  int feed_atom(int e, int term) const { return (G_STRIPS * 10 + e / h1 * 6 + term) * h1 + e % h1; }
  static u32 rotr(u32 x, int n) { return x >> n | x << (32 - n); }

  // Requires sum = the terms, modulo 2^32, with a carry of n bits. A fresh message word is defined by this equation.
  void addition(const Wire &sum, const Wire &x, const Wire &y, Wire *message, int n) {
    i64 total = x.value + y.value + (message ? message->value : 0);
    Wire gap = number(total >> 32, n);
    gap = Wire().add(gap, 1LL << 32).add(sum).add(x, -1).add(y, -1);
    if (message && message->fresh) message->form = gap.form, message->fresh = false;
    else require_zero(message ? gap.add(*message, -1) : gap);
  }
  // One G function fills one ring element. Entry i < 32 holds bit i of d and of a', and bit i - 16 of a''.
  // Entry 32 + i holds bit i of b and of c', and bit i - 12 of c''.
  void mix(Wire &a, Wire &b, Wire &c, Wire &d, Wire &x, Wire &y) {
    int g = next_g++;
    if (g == 56 * CALLS - 20) d.value ^= tamper == INPUT_D, b.value ^= tamper == INPUT_B;
    u32 a1 = a.value + b.value + x.value, d1 = rotr(d.value ^ a1, 16), c1 = c.value + d1, b1 = rotr(b.value ^ c1, 12);
    u32 a2 = a1 + b1 + y.value, d2 = rotr(d1 ^ a2, 8), c2 = c1 + d2, b2 = rotr(b1 ^ c2, 7);
    if (out)
      for (int i = 0; i < 32; i++) {
        Entry *e = out->slot(g / h1, g % h1);
        e[i] = (d.value >> i & 1) | (a1 >> i & 1) << 1 | (rotr(a2, 16) >> i & 1) << 2;
        e[32 + i] = (b.value >> i & 1) | (c1 >> i & 1) << 1 | (rotr(c2, 20) >> i & 1) << 2;
      }
    i64 value[10] = {d.value, a1, d1, a2, d2, b.value, c1, b1, c2, b2};
    Wire w[10];
    for (int t = 0; t < 10; t++) w[t] = atom(g_atom(g, t), value[t]);
    require_zero(d.add(w[0], -1)), require_zero(b.add(w[5], -1));
    addition(w[1], a, w[5], &x, 2), addition(w[6], c, w[2], nullptr, 1);
    addition(w[3], w[1], w[7], &y, 2), addition(w[8], w[6], w[4], nullptr, 1);
    a = w[3], b = w[9], c = w[8], d = w[4];
  }
  Words compress(const Words &cv, Words &first, Words &second, int length, int flags) {
    static const int permute[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    Wire v[16], *m[16], *next[16];
    for (int i = 0; i < 8; i++) v[i] = cv[i], m[i] = &first[i], m[8 + i] = &second[i];
    for (int i = 0; i < 4; i++) v[8 + i] = constant(IV[i]);
    v[14] = constant(length), v[15] = constant(flags);
    for (int r = 0; r < 7; r++) {
      for (int i = 0; i < 4; i++) mix(v[i], v[4 + i], v[8 + i], v[12 + i], *m[2 * i], *m[2 * i + 1]);
      for (int i = 0; i < 4; i++)
        mix(v[i], v[4 + (i + 1) % 4], v[8 + (i + 2) % 4], v[12 + (i + 3) % 4], *m[8 + 2 * i], *m[9 + 2 * i]);
      for (int i = 0; i < 16; i++) next[i] = m[permute[i]];
      memcpy(m, next, sizeof m);
    }
    Words result;
    for (int i = 0; i < 8; i++) {  // half a ring element holds the bits of v_i and v_{i+8}
      int e = next_feed / 2, side = next_feed++ % 2;
      if (next_feed == 8 * CALLS) v[i].value ^= tamper == STATE_LOW, v[i + 8].value ^= tamper == STATE_HIGH;
      for (int t = 0; out && t < 32; t++)
        out->slot(G_STRIPS + e / h1, e % h1)[32 * side + t] = (v[i].value >> t & 1) | (v[i + 8].value >> t & 1) << 1;
      result[i] = atom(feed_atom(e, 3 * side + 2), v[i].value ^ v[i + 8].value);
      require_zero(v[i].add(atom(feed_atom(e, 3 * side), 0), -1));
      require_zero(v[i + 8].add(atom(feed_atom(e, 3 * side + 1), 0), -1));
    }
    return result;
  }
  // Every hash is keyed BLAKE3, under a secret key or under a constant that names its role.
  Words role(u32 r) const {
    Words k;
    for (int i = 0; i < 8; i++) k[i] = constant(IV[i] ^ r);
    return k;
  }
  static Words secret(const Digest &d) {
    Words w;
    for (int i = 0; i < 8; i++) w[i].value = d[i], w[i].fresh = true;
    return w;
  }
  Words hash(const Words &key, Words &x, Words &y) { return compress(key, x, y, 64, START | END | ROOT | KEYED); }
  Words commitment(Words &address, Words &rho, Words &randomness, const std::vector<Wire> &value) {
    Words cv = compress(role(3), address, rho, 64, START | KEYED), tail;
    for (int i = 0; i < VALUE_BITS; i++) tail[i / 32].add(value[i], 1LL << i % 32);
    return compress(cv, randomness, tail, 40, END | ROOT | KEYED);
  }
  Words reveal(const Words &w) {
    Words shown;
    for (int i = 0; i < 8; i++) require_zero(Wire(w[i]).add(shown[i] = publish(w[i].value), -1));
    return shown;
  }

  void run(const Secrets &s, Witness *w) {
    out = w, next_g = next_feed = next_cell = 0;
    pub.assign(tree.rows, 0);
    std::vector<Wire> value[4];
    for (int n = 0; n < 4; n++)
      for (int i = 0; i < VALUE_BITS; i++)
        value[n].push_back(number((n < 2 ? s.in[n].value : s.out[n - 2].value) >> i & 1, 1));
    Words nullifier[2], randomness[2];
    for (int n = 0; n < 2; n++) {
      const Spend &in = s.in[n];
      Words nk = secret(in.nullifier_key), ak = secret(in.approval_key), d = secret(in.diversifier);
      Words rho = secret(in.rho), r = secret(in.randomness), salt = secret(in.salt);
      Words owner = hash(role(1), nk, ak), address = hash(role(2), owner, d);
      Words cm = commitment(address, rho, r, value[n]);
      nk[4].value ^= tamper == NULLIFIER_KEY, ak[0].value ^= tamper == APPROVAL_KEY;
      nullifier[n] = reveal(hash(nk, rho, cm));
      reveal(hash(role(4), ak, salt));
      for (int i = 0; i < 8; i++) require_zero(NODE + n * (DEPTH + 1), i, cm[i]), spent[n][i] = cm[i].value;
      spent[n][0] ^= tamper == LEAF;
      for (int i = 0; i < tree.rows; i++) require_zero(NODE + n * (DEPTH + 1) + DEPTH, i, atom(PUBLIC + i, 0, P - 1));
      if (out) write_path(n, in);
    }
    for (int n = 0; n < 2; n++) {
      Words address = secret(s.out[n].address);
      randomness[n] = secret(s.out[n].randomness);
      nullifier[n][0].value ^= tamper == OUTPUT_RHO;
      reveal(commitment(address, nullifier[n], randomness[n], value[2 + n]));
    }
    reveal(hash(role(5), randomness[0], randomness[1]));
    if (filler_bits) fill(s.filler);
    balance(value);
  }

  // Level j of path n has one entry per bit of a node: the path bit, and the bits of the left and right children.
  void write_path(int n, const Spend &in) {
    Node node(tree.rows);
    std::copy(spent[n].begin(), spent[n].end(), node.begin());
    for (int j = 0; j < DEPTH; j++) {
      int b = in.position >> j & 1, level = n * DEPTH + j;
      const Node &left = b ? in.siblings[j] : node, &right = b ? node : in.siblings[j];
      for (int i = 0; i < tree.elements * D; i++) {
        int l = i < tree.bits ? left[i / 36] >> i % 36 & 1 : 1, r = i < tree.bits ? right[i / 36] >> i % 36 & 1 : 0;
        out->slot(tree_first + level / h1 * tree.elements + i / D, level % h1)[i % D] = b | l << 1 | r << 2;
      }
      node = tree(left, right);
    }
    if (n == 0) std::copy(node.begin(), node.end(), pub.begin());
  }
  void weigh_tree(const Batch &batch, std::vector<Strip> &strip) {
    int e = tree.elements, levels = 2 * DEPTH;
    tree.transpose(batch.row.data(), tree_in);
    tree_out.assign(e * D, K());
    for (int i = 0; i < tree.bits; i++) tree_out[i] = batch.row[i / 36] * (1ULL << i % 36);
    std::fill(ones, ones + D, 1);
    K rows_sum;
    for (int j = 0; j < e; j++) rows_sum += batch.row[j];
    level_weight.resize((3 + e) * levels);
    K *above = &level_weight[0], *here = above + levels, *first = here + levels, *copy = first + levels;
    for (int l = 0; l < levels; l++) {
      int node = NODE + l / DEPTH * (DEPTH + 1) + l % DEPTH;
      above[l] = batch.group[node + 1], here[l] = K() - batch.group[node];
      first[l] = batch.group[COPY + l] * rows_sum * (P - D);
      for (int j = 0; j < e; j++) copy[j * levels + l] = batch(COPY + l, j);
    }
    for (int l = 0; l < levels; l += h1)
      for (int j = 0; j < e; j++) {
        Strip &s = strip[tree_first + l / h1 * e + j];
        s.push_back({BIT1, 0, D, nullptr, &tree_in[j * D], -1, above + l});
        s.push_back({BIT2, 0, D, nullptr, &tree_in[(e + j) * D], -1, above + l});
        s.push_back({SELECT, 0, D, nullptr, &tree_out[j * D], -1, here + l});
        // The path bits of each ring element add up to 64 times the first path bit of the level.
        s.push_back({BIT0, 0, D, ones, nullptr, -1, copy + j * levels + l});
        if (j == 0) s.push_back({BIT0, 0, 1, ones, nullptr, -1, first + l});
      }
  }

  // The filler is a string of secret bits whose image under a ring matrix of rank 2 is public.
  void fill(const std::vector<uint8_t> &f) {
    filler_first = align_cells();
    int n = filler_elements();
    next_cell += n * D;
    i64 image[2][2 * D] = {};
    for (int i = 0; out && i < n * D; i++) {
      int b = i < filler_bits ? f[i] : 0;
      bits.set(*out, filler_first + i, b);
      for (int r = 0; b && r < 2; r++)
        for (int t = 0; t < D; t++) image[r][i % D + t] += filler_map.key[((size_t)r * n + i / D) * D + t];
    }
    for (int i = 0; i < 2 * D; i++)
      require_zero(FILLER, i, Wire().add(publish(from_int(image[i / D][i % D] - image[i / D][D + i % D])), -1));
  }
};

// A random payment. The two paths meet at the root.
inline Secrets random_payment(Payment &rel, Stream &s) {
  Secrets x;
  Node top[2];
  for (int n = 0; n < 2; n++) {
    Spend &in = x.in[n];
    for (Digest *d : {&in.nullifier_key, &in.approval_key, &in.diversifier, &in.rho, &in.randomness, &in.salt,
                      &x.out[n].address, &x.out[n].randomness})
      s.fill(d->data(), 32);
    in.value = s.word() >> 14 | 1ULL << 50, x.out[n].value = s.word() >> 14;
    in.position = (s.word() & ((1u << (DEPTH - 1)) - 1)) | n << (DEPTH - 1);
    Digest cm = rel.note_commitment(in);
    Node node(rel.tree.rows);
    std::copy(cm.begin(), cm.end(), node.begin());
    for (int j = 0; j < DEPTH - 1; j++) {
      Node sibling(rel.tree.rows);
      for (int r = 0; r < (j ? rel.tree.rows : 8); r++) sibling[r] = j ? s.residue() : (u32)s.word();
      in.siblings.push_back(sibling);
      node = in.position >> j & 1 ? rel.tree(sibling, node) : rel.tree(node, sibling);
    }
    top[n] = node;
  }
  x.in[0].siblings.push_back(top[1]), x.in[1].siblings.push_back(top[0]);
  for (int i = 0; i < rel.filler_bits; i++) x.filler.push_back(s.word() & 1);
  return x;
}

// The same payment in a tree that holds only its two notes, side by side. Every other leaf is the given one.
inline Secrets lone_payment(Payment &rel, Stream &s, Node empty) {
  Secrets x = random_payment(rel, s);
  for (int n = 0; n < 2; n++) {
    Digest other = rel.note_commitment(x.in[1 - n]);
    x.in[n].position = n;
    x.in[n].siblings[0].assign(rel.tree.rows, 0);
    std::copy(other.begin(), other.end(), x.in[n].siblings[0].begin());
  }
  for (int j = 1; j < DEPTH; j++) empty = rel.tree(empty, empty), x.in[0].siblings[j] = x.in[1].siblings[j] = empty;
  return x;
}

}  // namespace fold
