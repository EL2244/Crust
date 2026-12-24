// table.h: the commitment of Wrap. Rows over F, given by coefficients in the basis X_e, are evaluated at the points
// 0 .. n - 1, with n = tops 2^height. A column is its rows' values as 32-bit words. Each of the trees has nodes of
// 2^arity children.
#pragma once
#include <array>
#include "sponge.h"

namespace wrap {
typedef std::array<u64, 4> Digest;
static inline Digest hash_node(int slice, int h, u32 index, const Digest *child, int n) { // h is the node's height
  u64 s[25] = {};
  memcpy(s, child, 32 * n), s[TAG] = tag(slice, NODE, h, index), keccak(s);
  return {s[0], s[1], s[2], s[3]};
}
static inline Digest hash_column(int slice, u32 x, const u64 *lane, int n) {
  u64 s[25] = {};
  for (int j = 0, at = 0; j < leaf_calls(n); j++) {
    memset(s + 4, 0, 168);
    for (int i = j ? 4 : 0; i < 20 && at < n; i++) s[i] = lane[at++];
    s[TAG] = tag(slice, LEAF, j, x), keccak(s);
  }
  return {s[0], s[1], s[2], s[3]};
}
struct Table {
  int slice, rows, k, tops, height, arity;
  int m, low;                  // blocks of 2^m points; digests are kept from height low up
  Big<__m512i> planes;         // coefficients by bytes, 64 rows to a vector
  vector<vector<Digest>> level; // by height
  // symbol[i * k + e] is coefficient e of row i; rows is a multiple of 4
  Table(int slice, const u32 *symbol, int rows, int k, int tops, int height, int arity);
  const vector<Digest> &roots() const { return level[height]; }
  // for each level from the leaves up, the children of the node above x
  vector<Digest> path(u32 x) const;
  void block(u32 b, Digest *top, vector<vector<Digest>> *all, __m512i *buffer) const;
};
} // namespace wrap
