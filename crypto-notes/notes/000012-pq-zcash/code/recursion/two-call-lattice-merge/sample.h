// Test data and a short way to merge it.
#pragma once
#include <cstdio>

#include "tree.h"

struct Random {  // SplitMix64
  u64 state;
  u64 next() {
    u64 z = state += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9, z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
  }
  double normal() {
    double u = (next() >> 11) * 0x1p-53 + 0x1p-54, v = (next() >> 11) * 0x1p-53;
    return std::sqrt(-2 * std::log(u)) * std::cos(2 * M_PI * v);
  }
  Fp field() {
    u64 x[4] = {next(), next(), next(), next() >> 2};
    return PALLAS.from_plain(x);
  }
};

struct Held {  // an input with its witness
  Input input;
  Matrix witness;
};

static Held leaf(const Table& table, int id, Matrix m) {
  Held out;
  out.input.instance.id = id;
  out.input.instance.commitment = table.key.commit(m);
#ifdef FLOAT_BOUND
  out.input.instance.bound = std::sqrt((double)table.ids[id].cap2);
#endif
  out.witness = std::move(m);
  return out;
}

template <class Coefficient>
Matrix matrix(const Table& table, Coefficient next) {
  Matrix m(table.rows * table.columns);
  for (size_t i = 0; i < m.size(); i++) m.c.p[i] = next();
  return m;
}

static Held gaussian_leaf(const Table& table, Random& random, double size, int id = 0) {
  return leaf(table, id, matrix(table, [&] { return std::lrint(size * random.normal()); }));
}

// A witness of field elements, eight in each ring element
static Matrix field_matrix(const Table& table, Random& random, std::vector<Fp>& values) {
  Matrix m(table.rows * table.columns);
  for (int e = 0; e < m.n; e++)
    for (int j = 0; j < 8; j++) {
      i32 g[32];
      values.push_back(random.field());
      PALLAS.represent(values.back(), g);
      for (int t = 0; t < 32; t++) m.at(e, 8 * t + j) = g[t];
    }
  return m;
}

static double typical(const Matrix& m) { return std::sqrt((double)norm2(m) / m.size()); }

struct Step {  // one merge: what the prover made and what the verifier said
  bool inputs_valid = true;
  std::vector<Bytes> encoded;
  Merged merged;
  const char* refusal = "inputs refused by the prover";
  Held out;  // the verifier's output instance, with the prover's witness
};

enum Mode { HONEST, UNCHECKED, RECKLESS };  // the last two skip the decider on the inputs

static Step merge(const Table& table, int id, const std::vector<const Held*>& held, Mode mode = HONEST,
                  Cheat cheat = {}) {
  Step step;
  std::vector<Input> inputs;
  std::vector<const Matrix*> witnesses;
  for (const Held* h : held) {
    inputs.push_back(h->input), witnesses.push_back(&h->witness);
    step.encoded.push_back(encode(table, h->input));
  }
  Pieces pieces;
  step.inputs_valid = split(table, table.ids[id], inputs, witnesses, mode == HONEST, pieces);
  if (!step.inputs_valid) return step;
  cheat.reckless = mode == RECKLESS;
  step.merged = fold(table, id, inputs, step.encoded, pieces, cheat);
  step.refusal = verify(table, step.encoded, step.merged.record, step.out.input.instance);
  step.out.witness = step.merged.witness;
  return step;
}

// Wide merges of fresh inputs with either test (Lemma 7(ii), Corollary 15), and a merge with one
// input and five digits that brings their output back under the cap 68 sqrt(N). The fresh scale
// is 21 beta, which both tests allow.
struct WideTable : Table {
  int fresh, wide, tensor, after;
  WideTable(int arity, int rank) : Table("wide " + std::to_string(arity), 16, 16, rank) {
    Identifier id;
    id.cap2 = 68 * 68 * coefficients(), id.scale_tenths = 4410;
    fresh = add(id);
    Identifier big = id, small = id;
    big.level = 1, big.arity = arity, big.digits = 1, big.base = 1, big.scale_tenths = 100;
    big.cap2 = id.cap2 * arity * WEIGHT * 5 / 4, big.side = ROW, big.claim_bits = 40;
    wide = add(big);
    big.tensor = true, big.claim_bits = 48;
    tensor = add(big);
    small.level = 2, small.arity = 1, small.digits = 5, small.base = 11, small.scale_tenths = 100;
    after = add(small);
    admit(wide, fresh, 111), admit(tensor, fresh, 460);
    admit(after, wide, 25), admit(after, tensor, 25);
    seal();
  }
};

// Leaves of field elements, whose cap is the worst case of rounding, and their first merge,
// with three digits in base 7. Returns the two identifiers.
static std::pair<int, int> add_field_leaves(NarrowTable& table) {
  Identifier id = table.ids[0];
  id.cap2 = (u64)PASTA_WORST2 * 8 * table.rows * table.columns;
  int fresh = table.add(id);
  id = table.ids[table.merge(1, COLUMN)];
  id.eta2.clear();
  id.digits = 3, id.base = 7;
  int first = table.add(id);
  table.admit(first, fresh, 25);
  table.admit(table.merge(1, COLUMN), fresh, 25);
  table.admit(table.merge(2, ROW), first, 25);
  return {fresh, first};
}
