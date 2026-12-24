// How a relation is described to the proof. A witness is a table of entries in 0, ..., 7, and every
// constraint says that a weighted sum of functions of single entries equals a public value.
#pragma once
#include "coding.h"
#include "ring.h"

namespace fold {

constexpr int DEGREE = 8;  // of the range check; a function of an entry has degree 7

// A polynomial in u = 2w - 7, for an entry w.
struct Function {
  u64 coef[DEGREE + 1] = {0};
};
enum { RANGE, VALUE, BIT0, BIT1, BIT2, XOR01, XOR012, SELECT, FUNCTIONS };

inline int evaluate(int f, int w) {
  int a = w & 1, b = w >> 1 & 1, c = w >> 2;
  switch (f) {
    case VALUE: return w;
    case BIT0: return a;
    case BIT1: return b;
    case BIT2: return c;
    case XOR01: return a ^ b;
    case XOR012: return a ^ b ^ c;
    case SELECT: return a ? c : b;  // bit 0 chooses between bits 1 and 2
  }
  return 0;
}

inline const std::array<Function, FUNCTIONS> functions = [] {
  auto product = [](int skip) {  // of u - u_j over the entries j other than skip
    Function p;
    p.coef[0] = 1;
    for (int j = 0; j < 8; j++)
      if (j != skip)
        for (int d = DEGREE; d >= 0; d--)
          p.coef[d] = sub(d ? p.coef[d - 1] : 0, mul(p.coef[d], from_int(2 * j - 7)));
    return p;
  };
  std::array<Function, FUNCTIONS> all;
  all[RANGE] = product(-1);
  for (int w = 0; w < 8; w++) {
    Function p = product(w);
    u64 den = 1;
    for (int j = 0; j < 8; j++)
      if (j != w) den = mul(den, from_int(2 * (w - j)));
    for (int f = VALUE; f < FUNCTIONS; f++)
      for (int d = 0; d < DEGREE; d++)
        all[f].coef[d] = add(all[f].coef[d], mul(p.coef[d], mul(inverse(den), evaluate(f, w))));
  }
  return all;
}();

// A strip is h1 ring elements of one column, its slots. A term gives the entry at coefficient t of
// slot a the weight slot_weight[a] * lane_weight[t - first] under one function. The lane weights lie
// in F_p (narrow) or in K (wide). If slot >= 0, the slot weights are 1 there and 0 elsewhere.
struct Term {
  int function, first, count;
  const u64 *narrow = nullptr;
  const K *wide = nullptr;
  int slot = -1;
  const K *slot_weight = nullptr;
};
using Strip = std::vector<Term>;

// Constraint (a, r) is batched with the weight group[a] * row[r].
struct Batch {
  std::vector<K> group, row;
  K operator()(int a, int r) const { return group[a] * row[r]; }
};

struct Relation {
  std::string name;
  int h1 = 0, strips = 0, groups = 0, rows = 0;
  virtual ~Relation() = default;
  // The terms of every strip, and the batched public value, for the public input x.
  // The terms point into the relation's own storage until the next call.
  virtual bool weigh(const Bytes &x, const Batch &batch, std::vector<Strip> &out, K &target) = 0;
};

// Entries by strip, slot and coefficient. Unused entries are 3. The type is wide so that tests can leave the range.
using Entry = int16_t;
struct Witness {
  int h1;
  std::vector<Entry> w;
  Witness(int strips, int h1) : h1(h1), w((size_t)strips * h1 * 64, 3) {}
  Entry *slot(int strip, int a) { return &w[((size_t)strip * h1 + a) * 64]; }
  const Entry *slot(int strip, int a) const { return &w[((size_t)strip * h1 + a) * 64]; }
};

// A run of ring elements in which every entry has weights of its own, under each of a few functions.
// With BIT0, BIT1 and BIT2 it holds three bits per entry, and with VALUE one digit. Each is a cell.
struct DenseRegion {
  int first = 0, cells = 0, h1 = 0;  // first counts ring elements, h1 to a strip
  std::vector<int> fns;
  std::vector<K> weight;  // by cell: [ring element][function][coefficient]
  DenseRegion() = default;
  DenseRegion(int first, int cells, int h1, std::vector<int> fns)
      : first(first), cells(cells), h1(h1), fns(fns), weight((cells + 63) / 64 * 64) {}
  int end() const { return first + (weight.size() / 64 + fns.size() - 1) / fns.size(); }
  void clear() { std::fill(weight.begin(), weight.end(), K()); }
  void terms(std::vector<Strip> &out) const {
    for (int c = 0; c < cells; c += 64) {
      int element = first + c / 64 / fns.size();
      out[element / h1].push_back({fns[c / 64 % fns.size()], 0, 64, nullptr, &weight[c], element % h1});
    }
  }
  void set(Witness &w, int cell, int value) const {
    int element = first + cell / 64 / fns.size(), bit = cell / 64 % fns.size();
    Entry &e = w.slot(element / h1, element % h1)[cell % 64];
    e = fns.size() == 1 ? value : (e & ~(1 << bit)) | value << bit;
  }
};

// A public linear map that sends x to the first coefficients of key * x, for a ring matrix key.
class RingMap {
  int rows = 0;
  std::vector<Hat> low, high;  // halves of the conjugate key a(1/X), by row
  u64 place[3] = {montgomery(1), montgomery(1ULL << 18), montgomery((1ULL << 36) % P)};

  static void split(i64 a, i64 &a0, i64 &a1) { a1 = (a + (1 << 17)) >> 18, a0 = a - a1 * (1 << 18); }

 public:
  int cols = 0, outputs = 0;
  std::vector<u64> key;  // [row][column][coefficient]
  RingMap() = default;
  RingMap(std::vector<u64> entries, int cols, int outputs)
      : rows((outputs + D - 1) / D), cols(cols), outputs(outputs), key(entries) {
    for (int r = 0; r < rows; r++) {
      Polys a0(cols), a1(cols);
      for (int j = 0; j < cols; j++)
        for (int t = 0; t < D; t++) {
          i64 a = centered(key[((size_t)r * cols + j) * D + (D - t) % D]);
          split(t ? -a : a, a0[j][t], a1[j][t]);
        }
      low.emplace_back(a0), high.emplace_back(a1);
    }
  }
  // The transpose, on weights in K: out[i] is the weight that the outputs together give to input i.
  void transpose(const K *weight, K *out) const {
    Polys halves(8 * rows, Poly{});  // [coordinate][half][row]
    for (int c = 0; c < 4; c++)
      for (int i = 0; i < outputs; i++)
        split(centered(weight[i].c[c]), halves[2 * c * rows + i / D][i % D], halves[(2 * c + 1) * rows + i / D][i % D]);
    Hat w(halves);
    auto at = [&](int t, int e) { return splat(lane(w.v[t * w.groups + e / 8], e % 8)); };
    const V stride = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0) * (4 * D), lift = splat(P << 9);
    int groups = low[0].groups;
    for (int g = 0; g < groups; g++)
      for (int c = 0; c < 4; c++) {
        V x[3][D];  // the parts of the product at 1, 2^18 and 2^36
        for (int t = 0; t < D; t++) {
          Sum<Q> s[3];
          for (int r = 0; r < rows; r++) {
            V a0 = low[r].v[t * groups + g], a1 = high[r].v[t * groups + g];
            V w0 = at(t, 2 * c * rows + r), w1 = at(t, (2 * c + 1) * rows + r);
            s[0].add(a0, w0), s[1].add(a0, w1), s[1].add(a1, w0), s[2].add(a1, w1);
          }
          for (int j = 0; j < 3; j++) x[j][t] = shrink(s[j].get());
        }
        __mmask8 live = cols - 8 * g >= 8 ? 0xff : (1 << (cols - 8 * g)) - 1;
        for (int j = 0; j < 3; j++) inverse_ntt(x[j]);
        for (int t = 0; t < D; t++) {
          VSum s;
          for (int j = 0; j < 3; j++) s.add(vadd(x[j][t], lift), splat(place[j]));
          _mm512_mask_i64scatter_epi64(&out[8 * g * D + t].c[c], live, stride, below(s.get(), P), 8);
        }
      }
  }
};

}  // namespace fold
