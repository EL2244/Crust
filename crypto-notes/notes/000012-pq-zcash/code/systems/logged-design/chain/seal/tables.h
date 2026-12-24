// tables.h: the tables of a group proof's rows, read from the bytes that name its type (tables in Load.lean; Tab.lean, Lay.lean).
#pragma once
#include <map>
#include "oracle.h"
namespace seal {
/// A weight on bit b < 512 of a local equation is gz[(b / 16) mod 4] times bitBasis(b). So a form on such bits is kept as four constants.
inline F bitBasis(int b) { return ZE[8 * (b % 16) + b / 64]; }
struct Four { F c[4]; void add(int b) { c[b / 16 % 4] += bitBasis(b); } Four& operator+=(const Four& o) { for (int j = 0; j < 4; j++) c[j] += o.c[j]; return *this; } };
inline F at(const Four& f, const F* gz) { return dot(f.c, gz, 4); }
inline Four fourOf(const u8* s) { Four f; for (int b = 0; b < 512; b++) if (s[b / 8] >> b % 8 & 1) f.add(b); return f; }

struct Tables {
  u32 K, be, NB, TN, NPW, nO, ne;
  std::vector<u8> cl;                 // the class of strip a of block h, at 64 h + a
  std::vector<u32> g;                 // 32 (4h + s) + i for the group in slot 64 + k
  std::vector<std::vector<std::pair<u32, Four>>> local;   // what a local pattern adds to each entry
  std::vector<std::vector<std::pair<u32, F>>> cross;      // and a cross pattern
  struct Term { u32 q, i, s, y, sh; };     // q = 512 class + 16 place + plane
  struct Loc { u32 q, i, s, pat; };
  struct Run { u32 q, row; };              // reads of tops on one row, into one place
  struct Top { u32 run, a, f; };           // strip a reads file f
  struct End { u32 block, row, pat, profile; bool byp; };   // the ends of equations 64 block + e on strips a, for the pairs (e, a) of a profile
  struct Word { u32 e, row, q; };          // the word of a group goes to bits 16 q .. 16 q + 15 of equation e
  struct Side { u32 e, k; };
  std::vector<Term> T; std::vector<Loc> L; std::vector<std::pair<u32, Four>> C; std::vector<Run> runs; std::vector<Top> P; std::vector<End> E; std::vector<Word> O;
  std::vector<std::pair<u8, u8>> pairs; std::vector<u32> profiles{0};   // profile k is pairs[profiles[k] .. profiles[k + 1])
  std::vector<Side> pub, port; struct Constant { u32 e; F k; }; std::vector<Constant> konst;
  u8 e0[64], hm[144];                 // the top of the empty file, the matrix

  u32 m3() const { return 4 * be + 1; }
  u32 nv() const { return 480 + ne / 64 + 1; }
  u32 NP3() const { return 5 * m3() - 4; }
  u32 DL() const { return 93 + m3(); }
  u32 PW() const { return 2032 + NP3(); }
  u32 PAL() const { return PW() + 112; }
  u32 PRC() const { return PAL() + 1664; }
  u32 PT() const { return PRC() + 192; }
  u32 PS() const { return PT() + 1792; }
  u32 PU() const { return PS() + DL(); }
  u32 PC() const { return (PU() + DL() + 3) / 4 * 4; }
  u32 ns() const { return 56 + (g.size() + 3) / 4 * 4; }       // slots 8 .. 8 + ns - 1 are hashed
  u32 n6() const { return 30800 + 16 * nv() + 2 * nO; }
  u32 nco() const { return n6() + 160; }
  u32 ports() const { return NPW - 7; }                        // words of ports in the first digest; the last seven words are rk

  explicit Tables(const Bytes& b) {
    size_t n = b.size() / 8, p = 66;
    auto w = [&](size_t i) { u64 x; need(i < n); memcpy(&x, &b[8 * i], 8); return x; };
    auto next = [&] { return w(p++); };
    K = w(66); be = w(67); NB = w(68); TN = w(74) >> 20 & 511; ne = w(76);
    need(be && be <= 32 && NB <= 32 && ne < n);
    p = 84; for (u32 i = 0; i < 64 * be; i++) cl.push_back(next()), need(cl.back() < 8);
    struct Piece { u64 s, d, n, m; };
    std::vector<std::vector<Piece>> pats[2];
    for (auto& v : pats) { v.resize(std::min<u64>(next(), n)); for (auto& a : v) { a.resize(std::min<u64>(next(), n)); for (auto& z : a) { z = {w(p), w(p + 1), w(p + 2), w(p + 3)}; p += 4; need(z.n && z.n <= 512 && z.s <= 1664 - z.n && z.d <= 512 - z.n); } } }
    u64 cnt[6]; for (auto& c : cnt) c = next();
    std::vector<u8> used(128 * be); std::vector<u32> byClass[8];
    auto place = [&](u64 c, u64 to, u64 pl) { need(c < 8 && to < 32 && pl < 16); return u32(512 * c + 16 * to + pl); };
    auto row = [&](u64 h, u64 i, u64 s) { need(h < be && i < 32 && s < 4); return u32(128 * h + 32 * s + i); };
    for (u64 k = 0; k < cnt[0]; k++, p += 7) { T.push_back({place(w(p), w(p + 4), w(p + 5)), u32(w(p + 1)), u32(w(p + 2)), u32(w(p + 3)), u32(w(p + 6))}); byClass[w(p)].push_back(row(0, w(p + 1), w(p + 2))); need(w(p + 3) < 28 && w(p + 6) < 128); }
    for (u64 k = 0; k < cnt[1]; k++, p += 6) { L.push_back({place(w(p), w(p + 3), w(p + 4)), u32(w(p + 1)), u32(w(p + 2)), u32(w(p + 5))}); byClass[w(p)].push_back(row(0, w(p + 1), w(p + 2))); need(w(p + 5) < pats[0].size()); }
    for (u64 k = 0; k < cnt[2]; k++, p += 11) { w(p + 10); C.push_back({place(w(p), w(p + 1), w(p + 2)), fourOf(&b[8 * (p + 3)])}); }
    for (u32 h = 0; h < be; h++) for (int k = 0; k < 8; k++) if (memchr(&cl[64 * h], k, 64)) for (u32 x : byClass[k]) used[128 * h + x] = 1;
    for (u64 k = 0; k < cnt[3]; k++, p += 8) {
      u32 x = row(w(p), w(p + 2), w(p + 3)); used[x] = 1; need(w(p + 1) < 64 && w(p + 7) / 344 < K); u32 q = place(cl[64 * w(p) + w(p + 1)], w(p + 4), w(p + 5));
      if (runs.empty() || runs.back().q != q || runs.back().row != x) runs.push_back({q, x});
      P.push_back({u32(runs.size() - 1), u32(w(p + 1)), u32(w(p + 7) / 344)});
    }
    std::map<std::array<u32, 4>, std::vector<std::pair<u8, u8>>> ends; std::map<std::vector<std::pair<u8, u8>>, u32> seen;
    for (u64 k = 0; k < cnt[4]; k++, p += 7) {
      u32 x = row(w(p + 1), w(p + 3), w(p + 4)); used[x] = 1; need(w(p) < ne && w(p + 2) < 64 && w(p + 5) < pats[1].size());
      ends[{u32(w(p) / 64), x, u32(w(p + 5)), w(p + 6) != 0}].push_back({w(p) % 64, w(p + 2)});
    }
    for (auto& [k, v] : ends) { auto r = seen.emplace(v, seen.size()); if (r.second) pairs.insert(pairs.end(), v.begin(), v.end()), profiles.push_back(pairs.size()); E.push_back({k[0], k[1], k[2], r.first->second, k[3] != 0}); }
    for (u64 k = 0; k < cnt[5]; k++, p += 5) { need(w(p) < ne); if (w(p + 1) == 0) konst.push_back({u32(w(p)), phi(F(w(p + 3), w(p + 4)))}); else (w(p + 1) == 1 ? pub : port).push_back({u32(w(p)), u32(w(p + 2))}); }
    nO = next();
    for (u32 k = 0; k < nO; k++, p += 5) {
      need(w(p) < ne && w(p + 4) < 8);
      u32 x = row(w(p + 1), w(p + 2), w(p + 3)); g.push_back(x); used[x] = 0; O.push_back({u32(w(p)), x, u32(w(p + 4))});
    }
    for (u32 x = 0; x < 128 * be; x++) if (used[x]) g.push_back(x);
    w(p + 47); NPW = w(p + 25); memcpy(hm, &b[8 * p], 144); memcpy(e0, &b[8 * (p + 40)], 64);
    need(64 + g.size() <= 64 * NB && nv() <= 2044 && NPW >= 31 && NPW <= 113 && nO <= 160 && TN <= 1600 - 64);
    for (auto& s : pub) need(s.k < 33);
    for (auto& s : port) need(s.k < NPW);
    for (auto& a : pats[0]) {
      local.emplace_back();
      for (auto& z : a) {
        need(z.m < 3);
        Four f;
        if (z.m == 0) for (u32 j = 0; j < z.n; j++) { Four o; o.add(z.d + j); local.back().push_back({u32(z.s + j), o}); }
        if (z.m == 1) { for (u32 j = 0; j < z.n; j++) f.add(z.d + j); local.back().push_back({u32(z.s), f}); }
        if (z.m == 2) for (u32 i = z.n; i--;) { local.back().push_back({u32(z.s + i), f}); f.add(z.d + i); }
      }
    }
    for (auto& a : pats[1]) {
      cross.emplace_back();
      for (auto& z : a) {
        need(z.d + z.n <= 128 && z.m != 3 && z.m < 40);
        F f;
        if (z.m == 0) for (u32 j = 0; j < z.n; j++) cross.back().push_back({u32(z.s + j), ZE[z.d + j]});
        if (z.m == 1) { for (u32 j = 0; j < z.n; j++) f += ZE[z.d + j]; cross.back().push_back({u32(z.s), f}); }
        if (z.m == 2) for (u32 i = z.n; i--;) { cross.back().push_back({u32(z.s + i), f}); f += ZE[z.d + i]; }
        if (z.m >= 4) for (u32 j = 0, k = z.m - 4; j < z.n && j < 64; j++) {   // a quarter of the product by a word of the matrix
          F y = phiInv(phi(F::load(hm + 16 * (k / 4))) * ZE[j + 64 * (k % 2)]); u64 h = k / 2 % 2 ? y.hi() : y.lo();
          need(z.d % 64 == 0); cross.back().push_back({u32(z.s + j), phi(z.d ? F(0ULL, h) : F(h, 0ULL))});
        }
      }
    }
  }
};
/// Entry n of a row is word entryWord(n) of message 5; -1 if it is 0.
inline int entryWord(int n) { return n < 1560 ? n + 64 : n < 1600 ? n - 1539 : n <= 1620 || n >= 1661 ? n - 1600 : -1; }

/// The records of the closed epochs below e, as the validator keeps them.
struct Records {
  Bytes flat; std::vector<u32> start;   // record f has 136 bytes and then its tops
  u32 e() const { return start.size(); }
  u32 tops(u32 f) const { return flat[start[f] + 6] | flat[start[f] + 7] << 8; }
  const u8* top(u32 f, u32 i) const { return flat.data() + start[f] + 136 + 64 * i; }
  void add(const u8* head, const u8* tops_) { u32 n = head[6] | head[7] << 8; start.push_back(flat.size()); flat.insert(flat.end(), head, head + 136); flat.insert(flat.end(), tops_, tops_ + 64 * n); }
  /// From the rows that the group proof's library folds: 80 bytes, TN tops, then the record's first 136 bytes.
  static Records fromRows(const u8* rows, u32 e, u32 TN) { Records r; size_t len = 216 + 64 * TN; 
    for (u32 f = 0; f < e; f++) { const u8* head = rows + len * (f + 1) - 136; need(u32(head[6] | head[7] << 8) <= TN); r.add(head, rows + len * f + 80); }
    return r; }
};
}
