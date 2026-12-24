// gates.h: the gates of a merge proof as wires. On a row x of 1,640 wires they run two Keccak rounds forward and one backward, and give the
// 242 values that the merge proof's Check weighs by powers of t (sym in node/engine/gates.h). Each depth has three pivots for a row of five lanes.
#pragma once
#include "program.h"
namespace seal {
struct Gates {
  Program& P; const u32* x;                 // x[64 lane + z]; x[1600 ..]: four phases, hints, and two switches at 1620 and 1621
  std::vector<u32> value;                   // 144 symbols, then 98 gates
  using Row = std::vector<u32>;             // 1,600 wires
  static u32 at(u32 lane, u32 z) { return 64 * lane + (z & 63); }
  static u32 next(u32 i, u32 k) { return i / 320 * 320 + (i + 64 * k) % 320; }   // lane x + k of the same row

  Row addConstant(Row a, int e) {           // the round constant 3s + e, for the phase s
    for (u32 z = 0; z < 64; z++) {
      std::vector<u32> t{a[z]};
      for (int s = 0; s < 4; s++) if (RC[3 * s + e] >> z & 1) t.push_back(x[1600 + s]);
      if (t.size() > 1) a[z] = P.sum(0, t);
    }
    return a;
  }
  Row parities(const Row& a) { Row p(320); for (u32 i = 0; i < 320; i++) p[i] = P.sum(0, {a[i], a[i + 320], a[i + 640], a[i + 960], a[i + 1280]}); return p; }
  Row lin(const Row& a) {
    Row p = parities(a), b(1600);
    for (u32 j = 0; j < 25; j++) {
      u32 c = (j % 5 + 3 * (j / 5)) % 5, i = c + 5 * (j % 5);
      for (u32 z = 0; z < 64; z++) { u32 y = z + 64 - RO[i]; b[at(j, z)] = P.sum(0, {a[at(i, y)], p[at((c + 4) % 5, y)], p[at((c + 1) % 5, y + 63)]}); }
    }
    return b;
  }
  Row linInverse(const Row& b) {
    Row a(1600);
    for (u32 j = 0; j < 25; j++) { u32 i = (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5); for (u32 z = 0; z < 64; z++) a[at(i, z)] = b[at(j, z + RO[i])]; }
    Row p = parities(a), c(320), d(320);    // the inverse of theta on parities, as a product of seven short factors
    for (u32 i = 0; i < 320; i++) c[i] = P.sum(0, {p[i], p[next(i, 2)], p[next(i, 3)]});
    for (u32 k = 1; k < 64; k *= 2, c = d) for (u32 i = 0; i < 320; i++) d[i] = P.sum(0, {c[i], c[next(i, (80 - k) % 5)], c[at((i / 64 + k) % 5, i + 64 - k)]});
    for (u32 i = 0; i < 320; i++) c[i] = P.sum(0, {c[i], p[i]});
    for (u32 i = 0; i < 1600; i++) a[i] = P.sum(0, {a[i], c[i % 320]});
    return a;
  }
  u32 chiAt(const Row& b, u32 i) { return P.sum(0, {b[i], b[next(i, 2)]}, {}, {{b[next(i, 1)], b[next(i, 2)]}}); }
  void pivot(const Row& b, int lanes) { for (u32 i = 0; i < 1600; i++) if (lanes >> (i / 64 % 5) & 1) P.pivots.push_back(b[i]); }
  Row chi(const Row& b) { Row a(1600); for (u32 i = 0; i < 1600; i++) a[i] = chiAt(b, i); pivot(b, 0b10101); return a; }
  /// chi^-1. With c = chi(y) and n = y1 (y3 + 1), the products of depth 2 have y0, y2 or y4 as a factor, and those of depth 1 have y1, y3 or y4.
  Row chiInverse(const Row& y) {
    Row r(1600);
    for (u32 o = 0; o < 1600; o += 320) for (u32 i = o; i < o + 64; i++) {
      u32 c[4], v[5]; for (u32 k = 0; k < 5; k++) v[k] = y[i + 64 * k];
      for (u32 k = 0; k < 4; k++) c[k] = chiAt(y, i + 64 * k);
      u32 n = P.sum(0, {v[1]}, {}, {{v[1], v[3]}});
      r[i] = P.sum(0, {c[0], c[2], v[2]}, {}, {{v[4], n}});
      r[i + 64] = P.sum(0, {v[1], c[3]}, {}, {{v[2], c[3]}});
      r[i + 128] = P.sum(0, {c[2], n}, {}, {{v[0], n}});
      r[i + 192] = P.sum(0, {v[3], c[0]}, {}, {{v[4], c[0]}});
      r[i + 256] = P.sum(0, {v[4], c[1]}, {}, {{v[0], c[1]}});
    }
    pivot(y, 0b11010);   // the cover finds those of depth 2 by itself
    return r;
  }
  /// 64 symbols of lanes 0-15, four of lane 16, and the four words of lanes 17-24.
  void symbols(const Row& a) {
    auto pack = [&](u32 first, u32 n) { std::vector<std::pair<u32, F>> t; for (u32 j = 0; j < n; j++) t.push_back({a[first + j], ZE[j]}); value.push_back(P.sum(0, {}, t)); };
    for (u32 i = 0; i < 68; i++) pack(16 * i, 16);
    for (u32 k = 0; k < 4; k++) pack(64 * 17 + 128 * k, 128);
  }
  /// Four gates, one for each quarter of the 64 places: place 16k + i weighs ze_(8i), and plane u weighs ze_u. plane(u, z) lists wires.
  template <class Fn> void quarters(Fn plane, u32 factor = NOL) {
    for (u32 k = 0; k < 4; k++) {
      std::vector<std::pair<u32, F>> t;
      for (u32 i = 0; i < 16; i++) for (u32 u = 0; u < 8; u++) for (u32 w : plane(u, 16 * k + i)) t.push_back({w, ZE[8 * i] * ZE[u]});
      u32 g = P.sum(0, {}, t);
      value.push_back(factor == NOL ? g : P.product(factor, g));
    }
  }
  /// The planes lo .. hi - 1 of a; lane l is plane l mod 8.
  void lanes(const Row& a, u32 lo, u32 hi) { quarters([&](u32 u, u32 z) { u32 l = lo / 8 * 8 + u; return lo <= l && l < hi ? Row{a[at(l, z)]} : Row{}; }); }
  void state(const Row& a) { lanes(a, 0, 8); lanes(a, 8, 16); lanes(a, 16, 24); lanes(a, 24, 25); }

  Gates(Program& P, const u32* x) : P(P), x(x) {
    Row y(x, x + 1600);
    Row out = addConstant(chi(lin(addConstant(chi(lin(addConstant(y, 0))), 1))), 2), back = chiInverse(y), in = linInverse(back);
    symbols(out); symbols(in);
    state(lin(out));
    static const u32 cut[8] = {0, 2, 4, 8, 16, 17, 24, 25};
    for (int i = 0; i < 7; i++) lanes(out, cut[i], cut[i + 1]);
    state(back); state(in);
    quarters([&](u32 u, u32 z) { return Row{in[at(u, z)], in[at(8 + u, z)]}; }, x[1620]);
    quarters([&](u32 u, u32 z) { return Row{in[at(u, z)], in[at(4 + u, z)]}; }, x[1621]);
    // x_u x_(8+u): lanes 2 and 7 meet a pivot only at depth 2
    quarters([&](u32 u, u32 z) { return Row{P.sum(0, {}, {}, {{y[at(u, z)], y[at(8 + u, z)]}}, u % 5 == 2 ? 2 : 1)}; });
    value.push_back(P.sum(0, {}, {}, {{x[1620], x[1621]}}, 3)); value.push_back(P.sum(0, {}, {}, {{x[1622], x[1623]}}, 3));
    P.pivots.insert(P.pivots.end(), {x[1620], x[1621], x[1622]});
    // a^2 b + a and a b^2 + b on the bytes a, b of lanes 0-7 and 8-15; the square of a byte is linear in its bits
    Row byte(128), squared(128);
    for (u32 i = 0; i < 128; i++) {
      std::vector<std::pair<u32, F>> a, q;
      for (u32 u = 0; u < 8; u++) a.push_back({y[at(i / 64 * 8 + u, i)], ZE[u]}), q.push_back({y[at(i / 64 * 8 + u, i)], ZE[u] * ZE[u]});
      byte[i] = P.sum(0, {}, a); squared[i] = P.sum(0, {}, q); P.pivots.push_back(byte[i]);
    }
    for (u32 g = 0; g < 2; g++) quarters([&](u32 u, u32 z) {
      return u ? Row{} : Row{P.sum(0, {byte[64 * g + z]}, {}, {{squared[64 * g + z], byte[64 * (1 - g) + z]}})}; });
  }
};
}
