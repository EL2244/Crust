// Shapes of Files, and where the words of a row lie in the tree. Nodes are numbered as a heap: node a of level l has the
// number 2^(m0 - 2 l) + a, so the children of n are 4 n + j. Word J = 8 n + k is the k-th 16-byte word of n's input.
#pragma once
struct EShape {
  const char *name;
  int lgR, lgm, hc, words; // rows; a row has 2^lgm nodes of level 2; level of the cap; 16-byte words in a row
  long least;              // below this many leaves, a shape with shorter rows holds the tree
  int c() const { return 4 + lgm; }          // lg of the leaves in a row
  int m0() const { return lgR + c(); }       // lg of the leaves
  int vars() const { return m0() + 4; }      // variables of the committed table
  int slices() const { return words / 32; }  // a link takes 32 words of every row
  int own() const { return (3 << c()) + 1; } // 32-byte words of the set in a row
  int sibs(int l) const { return l == 2 && lgm ? 2 : 3; }
  int at(int l) const { return own() + (l > 2 ? sibs(2) + 3 * (l - 3) : 0); } // first sibling of level l
  // sibling j of level l, for a row whose place among the four children is q (at level 2 with two nodes: q = 0 or 2)
  int child(int l, int q, int j) const { return j < q ? j : j + 4 - sibs(l); }
};
static const EShape ESHAPES[] = {{"test", 7, 0, 4, 128}, {"test2", 7, 1, 4, 224}, {"small", 11, 0, 5, 128}, {"three", 17, 0, 7, 128}, {"ten", 17, 1, 7, 224, 1 << 21}};
static const EShape &eshape(const char *n) {
  for (auto &s : ESHAPES)
    if (!strcmp(s.name, n)) return s;
  puts("no such shape"), exit(2);
}
static OpenShape eopen(const EShape &s) { return open_shape(s.vars(), s.vars() - (s.vars() > 17 ? 5 : 4), 1); }
enum { PREFIX_BITS = 10 }; // ground at the challenge for the prefixes
// the state that TurboSHAKE128 absorbs: key, four words, the number 4 * 2^48 (leaf) or 5 * 2^48, domain byte 0x2B
static void absorb(u64 *a, const void *key, const void *q, u64 p, u64 dom) {
  memcpy(a, key, 32), memcpy(a + 4, q, 128);
  a[20] = p | (dom ^ 128) << 56, a[21] = a[22] = a[23] = a[24] = 0;
}
static void padding_hash(u64 *o, const void *key, int leaf) { // of all ones at a leaf, of zeros above
  u64 a[25], q[16];
  memset(q, leaf ? 255 : 0, 128);
  absorb(a, key, q, (5ULL - leaf) << 48, 0x2B);
  kp(a, 12);
  memcpy(o, a, 32);
}
