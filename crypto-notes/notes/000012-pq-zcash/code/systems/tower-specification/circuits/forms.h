// Linear forms over K = GF(2^64) in columns and symbols, and rows: a sum of products equals a form.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <tuple>
#include <vector>
#include "witness.h"
using std::vector;
typedef uint64_t u64;
typedef uint32_t u32;

// A name is a column (256 block + word) or, with the top bit set, a symbol that has no column yet.
const u32 SYMBOL = 1u << 31;
typedef std::pair<u32, u64> Term;
typedef vector<Term> Form;  // sorted by name, no zero coefficient

inline Form add(const Form& a, const Form& b, u64 c = 1) {  // a + c b
  Form o;
  o.reserve(a.size() + b.size());
  size_t i = 0, j = 0;
  while (i < a.size() || j < b.size()) {
    if (j == b.size() || (i < a.size() && a[i].first < b[j].first)) { o.push_back(a[i++]); continue; }
    u64 y = c == 1 ? b[j].second : wc_mul(c, b[j].second);
    if (i < a.size() && a[i].first == b[j].first) y ^= a[i++].second;
    if (y) o.push_back({b[j].first, y});
    j++;
  }
  return o;
}
inline Form scale(u64 c, const Form& a) { return add({}, a, c); }
inline Form constant(u64 c) { return c ? Form{{COL_ONE, c}} : Form{}; }
inline Form name(u32 n) { return {{n, 1}}; }

struct Row {  // over K
  vector<std::pair<Form, Form>> products;
  Form c;
  bool operator<(const Row& o) const { return std::tie(products, c) < std::tie(o.products, o.c); }
  bool operator==(const Row& o) const { return products == o.products && c == o.c; }
  bool trivial() const { return products.empty() && c.empty(); }
};

// A row over K[Y]/(Y^3 + Y + 1), each form given by its three coordinates; it stands for three rows over K.
typedef std::array<Form, 3> Wide;
struct WideRow {
  vector<std::pair<Wide, Wide>> products;
  Wide c;
  bool operator<(const WideRow& o) const { return std::tie(products, c) < std::tie(o.products, o.c); }
};
inline bool empty(const Wide& w) { return w[0].empty() && w[1].empty() && w[2].empty(); }

// Coordinate j of a wide row, without the products that have a zero factor.
inline Row coordinate(const WideRow& r, int j) {
  Row o{{}, r.c[j]};
  for (auto& [a, b] : r.products) {
    Form df = add(b[0], b[2]), ef = add(b[1], b[2]);
    const Form* right[3][3] = {{&b[0], &b[2], &b[1]}, {&b[1], &df, &ef}, {&b[2], &b[1], &df}};
    for (int i = 0; i < 3; i++)
      if (!a[i].empty() && !right[j][i]->empty()) o.products.push_back({a[i], *right[j][i]});
  }
  return o;
}
