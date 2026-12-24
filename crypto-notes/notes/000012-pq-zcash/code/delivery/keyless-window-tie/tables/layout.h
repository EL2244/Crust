// The layout of a list (Appendix B). A point has 51 coordinates, lowest bit first: x (37), then i (14).
#pragma once
enum { NT = 16, NPT = 3, XB = 37, IB = 14, PB_ = 51, VB = 17, PARTS = 128 };
struct TLayout {
  int lo;          // lg of the slots in a part
  int n[NPT][2];   // parts for terms and for items, at each point
  int vars() const { return lo + 9; } // of the packed table: slot, part, word
  int type(int b) const { // 2 point + kind, or -1 for an empty part
    for (int k = 0; k < 2 * NPT; b -= n[k / 2][k & 1], k++)
      if (b < n[k / 2][k & 1]) return k;
    return -1;
  }
  int first(int k) const { int b = 0; while (type(b) != k) b++; return b; }
  OpenShape open() const {
    int v = vars(), k0 = v > 22 ? 8 : 5, kf = v > 22 ? 12 : 10;
    return {2, {k0, v - k0 - kf}, {v - k0, kf}, {7, 5}, {15, 104}, kf, 1};
  }
  // the variable bound in round i of the sumcheck on a layer with 2^k nodes a slot; node j of slot e has index e << k | j
  int order(int k, int i) const {
    if (i < k) return k - 1 - i;
    i -= k;
    return k + (i < 9 ? 11 - i : i < lo + 4 ? lo + 6 - (i - 9) : lo + 6 - i);
  }
};
static inline int table_point(int t) { return t < NT - 2 ? 0 : t - (NT - 3); } // the last two tables have points of their own
static const TLayout LIST = {17, {{102, 8}, {9, 2}, {5, 2}}}, SMALL_LIST = {13, {{60, 20}, {14, 10}, {14, 10}}};
static Fm tables_format(const TLayout &l, int rank) {
  u32 fd[8], b[12] = {0x6569742f, 0x6261742f, 0x73656c};
  memcpy(b + 3, &l, sizeof l);
  b3(fd, 32, b, sizeof b);
  Fm f = {};
  memcpy(f.fd, fd, 32);
  f.rank = rank;
  return f;
}
// from proof-node's eight index groups, each with its top bit first and perhaps shorter than its width
template <class T> static std::vector<T> flat_point(const std::vector<T> *g) {
  static const int order[8] = {0, 1, 2, 5, 6, 7, 3, 4}, width[8] = {6, 6, 8, 6, 8, 2, 6, 9};
  std::vector<T> o;
  for (int k : order) o.insert(o.end(), g[k].rbegin(), g[k].rend()), o.resize(o.size() + width[k] - g[k].size());
  return o;
}
