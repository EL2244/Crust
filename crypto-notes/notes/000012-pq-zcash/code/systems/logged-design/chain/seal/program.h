// program.h: an item type as data (File.lean, Row.lean), a builder for it, and its bytes (pfile in Load.lean).
#pragma once
#include <map>
#include "field.h"
namespace seal {
constexpr u32 NOL = ~0u;
/// Lane l of the input, and of the output, of call c.
inline u32 inLane(u32 c, u32 l) { return 50 * c + 2 * l; }
inline u32 outLane(u32 c, u32 l) { return 50 * c + 2 * l + 1; }
enum Kind : u32 { VIEW = 0, SUM = 1, WORD = 2, WORD4 = 4, LATE = 5 };   // LATE: a word that also reads the weights of step 1
struct Wire {
  u32 t = SUM, map = 0, k = 0, src = 0;
  u32 lanes[4] = {NOL, NOL, NOL, NOL};          // a view: two lanes summed for the low half, two for the high
  F kc;                                         // a sum: kc + sum xs + sum c w + sum u v
  std::vector<u32> xs; std::vector<std::pair<u32, F>> ls; std::vector<std::pair<u32, u32>> ps;
};
struct Fixed { u32 lanes[6]; F c; };            // low half: lanes 0, 1, 4; high half: 2, 3, 5
struct Program {
  u32 ncall = 0, npub = 0, recl = 0, emap = 0;
  std::vector<Wire> W; std::vector<u32> rows;
  std::vector<std::array<F, 128>> maps{1};      // map 0 is the identity, and its entry is not read
  std::vector<Fixed> fixed;
  u32 fw = NOL;                                 // wires from fw on have keys 2 and 3 mod 4 (not in the file: it is the length of the full program)
  std::vector<u32> pivots;                      // wires that the covers prefer as pivots (not in the file)
  std::vector<std::pair<u32, u32>> places;      // stacked, depth 1: pivots that are fixed in advance, with their places (not in the file)

  u32 add(Wire w) { W.push_back(std::move(w)); return W.size() - 1; }
  /// The number of the map with these images of x^0 .. x^127.
  u32 map(const F* images) {
    for (u32 m = 1; m < maps.size(); m++) if (!memcmp(maps[m].data(), images, 2048)) return m;
    maps.emplace_back(); memcpy((void*)maps.back().data(), images, 2048); return maps.size() - 1;
  }
  u32 view(u32 m, const std::vector<u32>& lo, const std::vector<u32>& hi) {
    Wire w; w.t = VIEW; w.map = m;
    for (size_t i = 0; i < 2; i++) { if (i < lo.size()) w.lanes[i] = lo[i]; if (i < hi.size()) w.lanes[2 + i] = hi[i]; }
    return add(w);
  }
  u32 word(Kind t, u32 k) { Wire w; w.t = t; w.k = k; return add(w); }
  u32 sum(F kc, std::vector<u32> xs, std::vector<std::pair<u32, F>> ls = {}, std::vector<std::pair<u32, u32>> ps = {}, u32 depth = 0) {
    Wire w; w.kc = kc; w.xs = std::move(xs); w.ls = std::move(ls); w.ps = std::move(ps); w.src = depth; return add(w);
  }
  u32 product(u32 a, u32 b) { return sum(0, {}, {}, {{a, b}}); }
  void row(u32 w) { rows.push_back(w); }
  /// The sum of up to three lanes is the constant c. Two such make one fixed row.
  void link(const std::vector<u32>& lanes, u64 c) {
    if (!half) fixed.push_back({{NOL, NOL, NOL, NOL, NOL, NOL}, F()});
    static const int at[2][3] = {{0, 1, 4}, {2, 3, 5}};
    for (size_t i = 0; i < lanes.size(); i++) fixed.back().lanes[at[half][i]] = lanes.at(i);
    fixed.back().c += half ? F(0ULL, c) : F(c, 0ULL); half ^= 1;
  }
  /// Row j weighs 1 if all its terms are products with a late word.
  bool one(size_t j) const {
    if (j >= rows.size()) return false;
    const Wire& q = W[rows[j]];
    if (q.t != SUM || !q.kc.zero() || !q.xs.empty() || !q.ls.empty() || q.ps.empty()) return false;
    for (auto u : q.ps) if (W[u.first].t != LATE && W[u.second].t != LATE) return false;
    return true;
  }
  size_t nr() const { return rows.size() + fixed.size(); }

  Bytes bytes() const {
    std::vector<u32> wires, xs, ls, ps; Vec consts; std::map<std::pair<u64, u64>, u32> seen;
    auto constant = [&](F c) { auto r = seen.emplace(std::make_pair(c.lo(), c.hi()), consts.size()); if (r.second) consts.push_back(c); return r.first->second; };
    for (auto& q : W) {
      wires.insert(wires.end(), {q.t, q.map, q.t == SUM ? constant(q.kc) : q.k, q.src, q.lanes[0], q.lanes[1], q.lanes[2], q.lanes[3], u32(xs.size()),
        u32(q.xs.size()), u32(ls.size() / 2), u32(q.ls.size()), u32(ps.size() / 2), u32(q.ps.size())});
      xs.insert(xs.end(), q.xs.begin(), q.xs.end());
      for (auto& u : q.ls) ls.insert(ls.end(), {u.first, constant(u.second)});
      for (auto& u : q.ps) ps.insert(ps.end(), {u.first, u.second});
    }
    Bytes b; auto put = [&](const void* p, size_t n) { b.insert(b.end(), (const u8*)p, (const u8*)p + n); };
    auto list = [&](u64 n, const void* p, size_t size) { put(&n, 8); put(p, n * size); };
    u32 head[6] = {ncall, 0, npub, recl, 0, emap}; put(head, 24);
    list(0, 0, 24); list(W.size(), wires.data(), 56); list(xs.size(), xs.data(), 4); list(rows.size(), rows.data(), 4); list(ls.size() / 2, ls.data(), 8);
    list(ps.size() / 2, ps.data(), 8); list(consts.size(), consts.data(), 16); list(128 * maps.size(), maps.data(), 16);
    u64 n = fixed.size(); put(&n, 8);
    for (auto& f : fixed) { u64 z = 0; put(f.lanes, 24); put(&z, 8); put(&f.c, 16); }
    return b;
  }
  /// The program in a file; false if its counts do not end where the file does, or the number of a constant, term or map points outside. Circuit tests those of wires and lanes.
  bool read(const Bytes& b) {
    static const size_t size[9] = {24, 56, 4, 4, 8, 8, 16, 16, 48};
    size_t at[9], n[9], o = 24;
    for (int i = 0; i < 9; i++) {
      if (o + 8 > b.size()) return false;
      memcpy(&n[i], &b[o], 8); at[i] = o + 8;
      if (n[i] > b.size() || (o += 8 + size[i] * n[i]) > b.size()) return false;
    }
    if (o != b.size() || n[7] % 128 || !n[7]) return false;
    auto u = [&](size_t p) { u32 x; memcpy(&x, &b[p], 4); return x; };
    bool ok = true;
    auto constant = [&](u32 i) { ok &= i < n[6]; return ok ? F::load(&b[at[6] + 16 * i]) : F(); };
    ncall = u(0); ok = ncall <= 1 << 21; npub = u(8); recl = u(12); emap = u(20); W.assign(n[1], Wire());
    for (size_t i = 0; i < n[1] && ok; i++) {
      u32 w[14]; memcpy(w, &b[at[1] + 56 * i], 56); Wire& q = W[i];
      q.t = w[0] % 256; q.map = w[1]; q.k = w[2]; q.src = w[3];
      if (q.t == VIEW) { memcpy(q.lanes, w + 4, 16); ok &= q.map < n[7] / 128; }
      if (q.t != SUM) continue;
      if (u64(w[8]) + w[9] > n[2] || u64(w[10]) + w[11] > n[4] || u64(w[12]) + w[13] > n[5]) return false;
      q.kc = constant(w[2]);
      for (u32 j = w[8]; j < w[8] + w[9]; j++) q.xs.push_back(u(at[2] + 4 * j));
      for (u32 j = w[10]; j < w[10] + w[11]; j++) q.ls.push_back({u(at[4] + 8 * j), constant(u(at[4] + 8 * j + 4))});
      for (u32 j = w[12]; j < w[12] + w[13]; j++) q.ps.push_back({u(at[5] + 8 * j), u(at[5] + 8 * j + 4)});
    }
    rows.resize(n[3]); if (n[3]) memcpy(rows.data(), &b[at[3]], 4 * n[3]);
    maps.resize(n[7] / 128); memcpy((void*)maps.data(), b.data() + at[7], 16 * n[7]);
    fixed.resize(n[8]);
    for (size_t j = 0; j < n[8]; j++) { memcpy(fixed[j].lanes, &b[at[8] + 48 * j], 24); fixed[j].c = F::load(&b[at[8] + 48 * j + 32]); }
    fw = W.size(); return ok;
  }
 private:
  int half = 0;
};
}
