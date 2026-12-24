// The lane's section of a circuit file, which lies beside the slot program as <program>.lane: the matrix, and for each lane
// word the lanes of In and Out whose sum it is. Words 2 and 3 give the calls and hints of the slot's even half, if it has one.
#pragma once
#include "layout.h"
#include <string>
namespace sig {
struct LaneFile {
  Matrix A;
  Form form;
  std::vector<u32> s;
  u32 before, hints, calls;
  LaneFile(const char *program, const Prog &G, Form f) : form(f), s(LANES_AT / 4 + 2 * FILE_ROW * ROWS) {
    FILE *h = fopen((std::string(program) + ".lane").c_str(), "rb");
    if (!h || fread(&s[0], 4, s.size(), h) != s.size() || s[0] != LAYOUT || s[1] != ROWS) puts("lane file"), exit(6);
    fclose(h);
    A.read(&s[0]);
    before = s[2], hints = s[3], calls = G.ncall - before;
    if (!A.fits(f)) puts("the matrix does not fit the lane"), exit(6);
  }
  // the lane of In (0) or Out (1) in word i of the form
  u32 lane(int io, int i) const {
    int j = file_word(form, i);
    u32 l = j < 0 ? NOL : s[LANES_AT / 4 + io * FILE_ROW * ROWS + j];
    if (l == NOL || l < 50 * calls) return l == NOL ? l : l + 50 * before;
    u32 y = hints + (l / 50 - calls) * 12 + l % 50 / 4;
    return 50 * (calls + before + y / 12) + y % 12 * 4 + l % 50 % 4;
  }
};
} // namespace sig
