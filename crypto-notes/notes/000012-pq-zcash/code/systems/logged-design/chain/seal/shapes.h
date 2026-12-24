// shapes.h: the 105 shapes of block proof (Ents.lean).
#pragma once
#include "field.h"
namespace seal {
struct Level {
  u32 w, nco, t, gq, gf, np, t3, lk, lm, H, gz, gg, A;   // A, the agreement, is for readers
  u32 N() const { return nco << lk; }
  u32 k() const { return H << lm; }
};
struct Shape {
  u32 number, J, P, g;
  std::vector<Level> levels;   // the inner levels, then the last
};
inline Shape shapeAt(u32 e) {
  const u32* x = SHAPE_WORDS[e]; Shape s{e, x[0], x[1], x[2], {}};
  for (u32 i = 0; i < x[3]; i++) { const u32* y = x + 4 + 16 * i; s.levels.push_back({y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[8], y[9], y[10], y[11], y[12], y[14]}); }
  return s;
}
/// The number of the first entry that holds the sites; 105 if none does.
inline u32 entryFor(u64 sites) { u32 e = 0; while (e < 105 && SHAPE_WORDS[e][0] < sites) e++; return e; }
}
