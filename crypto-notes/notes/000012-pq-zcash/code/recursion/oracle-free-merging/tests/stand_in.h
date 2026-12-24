// stand_in.h: a leaf that only hashes a string, whose second half is its anchor
#pragma once
#include "../src/node.h"
struct Leaf : Content { struct Rec : Record { u8 d[64]; }; struct Bod : Body { u8 s[128]; };
  Leaf() { type = family = 1; port = {{128, T_LEAF_TOP, true}, 0}; layout.add(port.shape); port_symbol = 32; }
  int check(const Record& r, const Body& b, State* in) const override { u8 o[64]; hash(T_LEAF_TOP, ((Bod&)b).s, 128, o, in, true); return !!memcmp(o, ((Rec&)r).d, DIGEST); }
  void links(const Record&, std::vector<Link>&) const override {}
  void weigh(const Record& r, Sink& s) const override { s.fix(0, true, 0, 31, ((Rec&)r).d); }
  void fixed(const Variables&, FixedWeights&) const override {}
  void wide(const Record&, const Body&, KV (*)[LANES]) const override {} };
