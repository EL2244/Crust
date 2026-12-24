// The leaf, root close and transfer close of Section B, as relations of the four-round proof.
#pragma once
#include "payment.h"

extern "C" {
void vc_set_key(const uint64_t *key);
void vc_commit(int64_t value, int8_t *r, int64_t *x, int64_t *cv);
int vc_check(int p, int weight, int64_t (*cv)[200], const int8_t *r, const int64_t *x);
}

namespace fold {

constexpr int M = 11072, ROWS = 132, TOP = 128, ARITY = 7;
constexpr i64 BETA = 1 << 16;

// The key K, expanded from a label like the keys of the proof. All three relations share it.
inline const RingMap &commitment_key() {
  static const RingMap key = [] {
    std::string label = "value commitment 2 11072";
    Stream s = key_stream(Bytes(label.begin(), label.end()), "commitment key");
    std::vector<u64> k(3 * M);
    for (u64 &a : k) a = s.residue();
    vc_set_key(k.data());
    return RingMap(k, M / D, ROWS);
  }();
  return key;
}

// A commitment with its opening, or a sum of them.
struct Opening {
  std::vector<int8_t> r = std::vector<int8_t>(M);
  i64 x[4] = {0}, cv[200] = {0};
  Opening() = default;
  explicit Opening(i64 value) { commitment_key(), vc_commit(value, r.data(), x, cv); }
  void add(const Opening &o) {
    for (int i = 0; i < M; i++) r[i] += o.r[i];
    for (int i = 0; i < 4; i++) x[i] += o.x[i];
    for (int i = 0; i < ROWS; i++) cv[i] = (cv[i] + o.cv[i]) % P;
  }
  i64 value() const { return x[0] + BETA * (x[1] + BETA * (x[2] + BETA * x[3])); }
};

// The carries k with x = u + Lambda k, for limbs x and u of one value.
inline std::array<i64, 3> carries(const i64 *x, const i64 *u) {
  std::array<i64, 3> k;
  for (int j = 0; j < 3; j++) k[j] = (u[j] + (j ? k[j - 1] : 0) - x[j]) / BETA;
  return k;
}
inline std::array<i64, 4> limbs(i64 b) {
  std::array<i64, 4> u;
  for (int j = 0; j < 4; j++) u[j] = (b < 0 ? -1 : 1) * (std::llabs(b) >> 16 * j & 0xffff);
  return u;
}

// A leaf of two spends and two outputs. In place of a balance it has a commitment to its net value.
// Limbs have 25 bits, and the carries of val(x) = v(w) have 10.
class Leaf : public Payment {
 public:
  Opening opening;
  Leaf(int filler_bits) : Payment(37, filler_bits, "leaf") { rows = ROWS; }

 private:
  int first = 0;
  void balance(const std::vector<Wire> value[4]) override {
    Wire u[4], x[4], k[3];
    i64 plain[4];
    for (int n = 0; n < 4; n++)
      for (int i = 0; i < VALUE_BITS; i++) u[i / 16].add(value[n][i], (n < 2 ? 1 : -1) * (1LL << i % 16));
    for (int j = 0; j < 4; j++) plain[j] = u[j].value;
    auto carry = carries(opening.x, plain);
    for (int j = 0; j < 4; j++) x[j] = number(opening.x[j] + (1 << 24), 25).add(constant(-(1 << 24)));
    for (int j = 0; j < 3; j++) k[j] = number(carry[j] + 512, 10).add(constant(-512));
    for (int j = 0; j < 4; j++) {
      if (j > 0) u[j].add(k[j - 1]);
      if (j < 3) u[j].add(k[j], -BETA);
      require_zero(u[j].add(x[j], -1));
    }
    first = align_cells(), next_cell += M;
    for (int i = 0; out && i < M; i++) bits.set(*out, first + i, opening.r[i]);
    for (int i = 0; i < ROWS; i++)
      require_zero(SPARE, i, (i < TOP ? Wire() : x[i - TOP]).add(publish(opening.cv[i]), -1));
  }
  bool well_formed(const std::vector<u64> &) const override { return true; }
  void weigh_more(const Batch &batch) override {
    K weight[ROWS];
    for (int i = 0; i < ROWS; i++) weight[i] = batch(SPARE, i);
    commitment_key().transpose(weight, &bits.weight[first]);
  }
};

// A close. The entries of S are single digits. A carry has four digits, so that -2^11 <= k < 2^11, and a limb
// of x* has nine, so that -2^26 <= x < 2^26. Condition (W) holds for these ranges: 8 2^26 + (2^16 + 1) 2^11 < 2^30.
// The public input is the sighash, then b or pos in 8 bytes, then C and, for a transfer, cv*.
class Close : public Relation {
 public:
  bool transfer;
  int entries;
  Close(bool transfer, int nodes) : transfer(transfer) {
    name = transfer ? "transfer close" : "root close";
    h1 = nodes, groups = 2, rows = ROWS;
    digits = DenseRegion(0, M + (transfer ? 48 : 12), h1, {VALUE});
    bits = DenseRegion(digits.end(), transfer ? M : 0, h1, {BIT0, BIT1, BIT2});
    strips = (bits.end() + h1 - 1) / h1, entries = digits.cells + (bits.cells + 2) / 3;
  }
  Bytes write(const uint8_t sighash[32], i64 place, const Opening &sum, const Opening &fresh, Witness &w) const {
    auto u = limbs(place);
    if (transfer) std::copy(fresh.x, fresh.x + 4, u.begin());
    auto k = carries(sum.x, u.data());
    for (int i = 0; i < M; i++) digits.set(w, i, sum.r[i]);
    auto number = [&](int cell, int n, i64 value) {  // the top digit takes all that is left
      value += 1LL << (3 * n - 1);
      for (int i = 0; i < n; i++) digits.set(w, cell + i, value >> 3 * i & (i < n - 1 ? 7 : -1));
    };
    for (int j = 0; j < 3; j++) number(M + 4 * j, 4, k[j]);
    for (int j = 0; transfer && j < 4; j++) number(M + 12 + 9 * j, 9, u[j]);
    for (int i = 0; i < bits.cells; i++) bits.set(w, i, fresh.r[i]);
    BitWriter x;
    append(x.out, sighash, 32), append(x.out, &place, 8);
    for (int i = 0; i < ROWS; i++) x.put(sum.cv[i], 36);
    for (int i = 0; transfer && i < ROWS; i++) x.put(fresh.cv[i], 36);
    return x.finish();
  }
  bool weigh(const Bytes &x, const Batch &batch, std::vector<Strip> &out, K &target) override {
    if (x.size() != 40 + ROWS * 36 / 8 * (transfer ? 2u : 1u)) return false;
    i64 place;
    memcpy(&place, &x[32], 8);
    if (place == INT64_MIN) return false;
    BitReader in(&x[40], x.size() - 40);
    K weight[2][ROWS];
    target = K();
    for (int g = 0; g <= transfer; g++)
      for (int i = 0; i < ROWS; i++) target += (weight[g][i] = batch(g, i)) * in.residue();
    digits.clear(), bits.clear();
    commitment_key().transpose(weight[0], &digits.weight[0]);
    // A number enters with some weight: its digits take that weight by place, and its offset moves to the target.
    auto number = [&](int cell, int n, const K &w) {
      for (int i = 0; i < n; i++) digits.weight[cell + i] = w * (1ULL << 3 * i);
      target += w * (1ULL << (3 * n - 1));
    };
    const K *limb = weight[0] + TOP;
    for (int j = 0; j < 3; j++) number(M + 4 * j, 4, limb[j + 1] - limb[j] * BETA);
    if (transfer) {
      commitment_key().transpose(weight[1], &bits.weight[0]);
      for (int j = 0; j < 4; j++) number(M + 12 + 9 * j, 9, limb[j] + weight[1][TOP + j]);
    } else {
      for (int j = 0; j < 4; j++) target -= limb[j] * from_int(limbs(place)[j]);
    }
    digits.terms(out), bits.terms(out);
    return in.ok;
  }

 private:
  DenseRegion digits, bits;
};

}  // namespace fold
