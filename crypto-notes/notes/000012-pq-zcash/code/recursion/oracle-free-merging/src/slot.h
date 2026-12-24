// slot.h: what a slot of a merge proof, or the final proof, asks of the proofs that it checks (Parts 1, 2, 3, 8 and 9 of the instance page).
#pragma once
#include "base.h"

constexpr int ROW = 1621, LANES = 26;                 // entries of a row; lane 25 holds the round bits 0-3, the spare entries 4-19 and the selector 20
constexpr int GATES = 196;                            // 0: one; 1-72: Bk; 73-144: Fw; 145-190: products; 191-194: selector; 195: zero
enum { G_ONE = 0, G_BK = 1, G_FW = 73, G_PRODUCT = 145, G_SELECT = 191, G_ZERO = 195 };
constexpr int PHI_CALLS = 16, MAX_CALLS = 64 * 28;

// The variables of round 2. An equation at call 64 j + i weighs a[i] b[j] c[n]; a tie weighs row[w] lane[l] place[z]; any other has a variable other[n].
enum { C_ROUND = 0 /* E0, 4 */, C_JOIN = 4 /* E1, 39 */, C_CAPACITY = 43 /* E2, 4 */, C_PAD = 47 /* lane 16 of a block */, C_LINK = 48 /* 4 */,
       C_BLOCK = 52 /* 8 packs of a block's first 64 symbols */, C_OUT = 60 /* 4 packs of an output */, C_PHI = 64 /* 12 */, C_COUNT = 76, OTHERS = 256 };
struct Variables {
  K a[64], b[64], c[128], row[2], lane[LANES], place[64], other[OTHERS];
  K at(int call) const { return mul(a[call & 63], b[call >> 6]); }
  K tie(int w, int entry) const { return mul(mul(row[w], lane[entry >> 6]), place[entry & 63]); }
};

// The calls of a content, in the order of its Check. Call n lies in cell n. What follows is fixed by the types, except the links, which the records fix.
struct Layout {
  int calls = 0;
  std::vector<short> prev;         // the call whose output this one continues, or -1
  std::vector<u64> pad;            // lane 16 of the block, if fixed[n]
  std::vector<u8> fixed;
  int add(bool first, bool fix, u64 lane16) { prev.push_back(first ? -1 : calls - 1); fixed.push_back(fix); pad.push_back(lane16); return calls++; }
  // A string; returns its first call. chained: it goes on from the call before.
  int add(const StringShape& f, bool chained = false) {
    int n = f.calls(), c = calls;
    for (int k = 0; k < n; k++) add(!k && !chained, f.aligned || k == n - 1, k == n - 1 ? pad_lane(f.tag) : 0);
    return c;
  }
};
// The first 64 bytes of the output of call from are half (0 or 1) of the block of call to
struct Link { short from, to; u8 half; };
struct Placed { StringShape shape; int call; };      // a string and its first call

// Where a content writes the weights of its equations. A block is In plus the output before, on the rate.
struct Sink {
  const Variables* var; const Layout* layout;
  virtual void constant(K w) = 0;                                            // on the gate 1
  // Element e < n, of width symbols (1, 2, 4 or 8) from symbol first + e width of the string on, weighs w[e]: its symbol k weighs w[e] beta_(16k)
  virtual void elements(const Placed& s, int first, int width, int n, const K* w) = 0;
  virtual void block(int call, const KV* main, const K* extra) = 0;          // symbols 0-63 and 64-67 of a block; either may be null
  virtual void output(int call, const KV* main) = 0;                         // symbols 0-63 of an output
  virtual void select(int call, const K* w) = 0;                             // the four selector gates on row 0 of a call
  virtual void wide_gates(int w, const K* g) = 0;                            // GATES weights on wide row w
  // Symbols lo .. hi - 1 (below 64) of a block or output are the bytes given (null: zero); numbers C_BLOCK or C_OUT
  virtual void fix(int call, bool out, int lo, int hi, const u8* bytes) {
    KV x, y; kms(packs + out, var->at(call), &y); kmask(&y, (hi > 63 ? ~0ULL : (1ULL << hi) - 1) >> lo << lo, &x);
    if (out) output(call, &x); else block(call, &x, 0);
    if (!bytes) return;
    alignas(64) u8 s[128] = {}; memcpy(s + 2 * lo, bytes, 2 * (hi - lo)); KV z; k0(&y); kv8(&x, permb2(VL(s), ODD, VL(s + 64)), &y); muly<2>(&y, &z); kv8(&x, permb2(VL(s), EVEN, VL(s + 64)), &z); constant(hs(&z));
  }
  KV packs[2];                     // c[C_BLOCK + s / 8] beta_(16 (s mod 8)), and the same for C_OUT
  void bind(const Variables* v) { var = v; K g[64], b[64]; KV x, y; for (int s = 0; s < 64; s++) b[s] = beta(16 * (s & 7)); aos2kv(b, &y);
    for (int o = 0; o < 2; o++) { for (int s = 0; s < 64; s++) g[s] = v->c[(o ? C_OUT : C_BLOCK) + s / 8]; aos2kv(g, &x); km(&x, &y, packs + o); } }
  // The tail of a string is zero
  void tail(const Placed& s) { int w = s.shape.per_block(), n = s.shape.calls(), r = std::max(0, s.shape.bytes - w * (n - 1)); if (r < 128) fix(s.call + n - 1, false, r / 2, 64, 0);
    assert(s.shape.bytes >= w * (n - 1)); }
};

// Fixed weights U on the wide rows and on their bit rows. They depend on the type of the content and the variables only.
struct FixedWeights {
  int tied = 0;                                        // every entry of the wide rows below tied has a tie, with its weight on the row's own cell
  static void ties(const Variables& v, K scale, KV* o) { KV p, l, t; to_kv(v.place, 64, &p); to_kv(v.lane, LANES, &l); kms(&l, scale, &t); K s[64]; kv2aos(&t, s); for (int i = 0; i < LANES; i++) kms(&p, s[i], o + i); kmask(o + 25, (1ULL << 21) - 1, o + 25); }
  // Bit b of entry 64 lane + z of wide row w weighs coef[z] beta_b^(2^(z mod 16)): the term reads coef[z] Y^(2^(z mod 16)) for the entry Y
  struct Bits { int w, lane; KV coef; void weight(int b, KV* o) const { km(&coef, conjugates() + b, o); } };
  static const KV* conjugates() { static KV* c = [] { KV* t = alloc<KV>(128); for (int b = 0; b < 128; b++) { K y = beta(b); for (int j = 0; j < 16; j++, y = sq(y)) for (int z = j; z < 64; z += 16) kset(t + b, z, y); } return t; }(); return c; }
  // sum over i < 64 of la[i] conjugates[64 h + i], for h = 0, 1
  static void fold_conjugates(const K* la, KV* o) { SE e[64]; for (int i = 0; i < 64; i++) sex(la[i], e + i); for (int h = 0; h < 2; h++) dots(conjugates()[64 * h].p, 16, e, 1, 64, o[h].p); }
  std::vector<Bits*> bits; Bits store[4];
  Bits* on_bits(int w, int lane) { for (auto* x : bits) if (x->w == w && x->lane == lane) return x; assert(bits.size() < 4); auto* x = store + bits.size(); x->w = w; x->lane = lane; bits.push_back(x); return x; }
  void clear() { tied = 0; bits.clear(); }
};

struct Record; struct Body;
// A kind of content: one node, the three proofs of a payment, or nothing
struct Content {
  int type = 0;                   // the type byte
  int family = 0;                 // the family of fixed weights: 0 void, 1 payment, 2 six-round node with one vector or eight-round node, 3 two-slot node
  int wide_rows = 0;
  Layout layout;                  // without the calls of the predicate
  Placed port;                    // the string that holds the anchor, and the anchor's first symbol
  int port_symbol = -1;
  virtual ~Content() {}
  // Check. Returns 0 if the body passes, and writes the inputs of its calls
  virtual int check(const Record&, const Body&, State* in) const = 0;
  virtual void links(const Record&, std::vector<Link>&) const = 0;
  // The weights of all equations but E0 to E2, pads, links and the predicate on anchors
  virtual void weigh(const Record&, Sink&) const = 0;
  virtual void fixed(const Variables&, FixedWeights&) const = 0;
  virtual void wide(const Record&, const Body&, KV (*rows)[LANES]) const = 0;      // the honest wide rows
};
struct Record { const Content* kind; Head name; int height = 0, slots = 0 /* the sum of 1 + size over its slots */; virtual ~Record() {} };
struct Body { virtual ~Body() {} };
