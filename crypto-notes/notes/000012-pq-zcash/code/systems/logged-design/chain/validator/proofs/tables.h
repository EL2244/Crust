// tables.h: the tables of a group proof type (Tab.lean, and tables in Load.lean), grouped for evaluation.
#pragma once
#include "program.h"
namespace pv {
typedef unsigned __int128 u128;
typedef vector<pair<u32, F>> Terms;
/// Mode 0: bit s + j to d + j; 1: bit s to d + j; 2: the sum of bits s .. s + j - 1 to d + j (j < n); else bit s to the set bits of d.
struct Piece {
  u32 s; u128 d; u32 n, m;
  /// What the piece adds to each source, if bit b weighs W_b.
  void terms(const V& W, Terms& o) const {
    auto w = [&](u128 i) { return i < W.size() ? W[i] : ZERO; }; F t;
    if (m == 0) for (u32 j = 0; j < n; j++) o.push_back({s + j, w(d + j)});
    else if (m == 1) { for (u32 j = 0; j < n; j++) t += w(d + j); o.push_back({s, t}); }
    else if (m == 2) for (u32 i = n; i--;) { o.push_back({s + i, t}); t += w(d + i); }
    else { for (int b = 0; b < 128; b++) if (d >> b & 1) t += w(b); o.push_back({s, t}); }
  }
};
/// Bit b of a 64-byte string weighs c_(b div 16 mod 4) ZE_(8 (b mod 16) + b div 64). This gives the factor of each c_r.
typedef array<F, 4> Quad;
inline Quad quad(const void* s) {
  u64 l[8]; memcpy(l, s, 64); Quad o;
  for (int r = 0; r < 4; r++) {
    u64 lo = 0, hi = 0;
    for (int i = 0; i < 8; i++) lo |= _pdep_u64(l[i] >> 16 * r, 0x0101010101010101ull << i), hi |= _pdep_u64(l[i] >> (16 * r + 8), 0x0101010101010101ull << i);
    o[r] = phi(F(lo, hi));
  }
  return o;
}
inline Quad operator+(Quad a, const Quad& b) { for (int r = 0; r < 4; r++) a[r] += b[r]; return a; }

struct Tables {
  u32 K, be, NB, TN, NPW, nO, ne; vector<u32> cl, g;
  vector<vector<Piece>> lp; vector<array<Terms, 4>> lt; vector<Terms> xt;   // local patterns, their terms by c_r, and the terms of cross patterns
  struct Local { u32 q, i, s, to, sh; };               // q = 512 class + 16 to + pl; the target is a symbol with a shift, or a pattern
  vector<Local> T, L; vector<pair<u32, Quad>> C;
  struct Read { u32 k, i, s, to, pl, f; }; vector<Read> P;
  struct Right { u32 e, kind, idx; F k; }; vector<Right> R;
  // Cross terms lam_e La_a Lb_i Lc_row on a pattern. With lam_e = c_(128 + e mod 64) c_(480 + e div 64), the products c_(128 + e mod 64) La_a
  // are listed once (pairs), their sums once (sets), and the sets are gathered by (row, i, pattern, byp).
  vector<Pair> pairs; vector<vector<u32>> sets;
  struct Cross { u32 row, i, pat; bool byp; vector<Pair> parts; /* (e div 64, set) */ }; vector<Cross> X;
  Quad empty, pad;                                     // the top of the empty file; that plus the root of pads
  Lagrange d0{64}, d1{32}, d2;

  u32 m3() const { return 4 * be + 1; }
  u32 nv() const { return 480 + ne / 64 + 1; }
  u32 n6() const { return 30800 + 16 * nv() + 2 * nO; }
  u32 NP3() const { return 5 * m3() - 4; }
  u32 DL() const { return 93 + m3(); }
  u32 PW() const { return 2032 + NP3(); }
  u32 PAL() const { return PW() + 112; }
  u32 PRC() const { return PAL() + 1664; }
  u32 PT() const { return PRC() + 192; }
  u32 PS() const { return PT() + 1792; }
  u32 PU() const { return PS() + DL(); }
  u32 PC() const { return (PU() + DL() + 3) / 4 * 4; }

  Tables(const B& b, const B& padRoot) : d2(4 * min<u64>(num(b, 8 * 67, 8), 64) + 1) {
    auto w = [&](size_t i) { return num(b, 8 * i, 8); };
    K = w(66); be = min<u64>(w(67), 64); NB = w(68); TN = w(74) >> 20 & 511; ne = w(76);
    for (u32 i = 0; i < 64 * be; i++) cl.push_back(w(84 + i));
    size_t p = 84 + 64 * be, n[6]; vector<vector<Piece>> pats[2];
    for (auto& a : pats) { a.resize(w(p++)); for (auto& x : a) { x.resize(w(p++)); for (auto& z : x) z = {u32(w(p)), w(p + 1), u32(w(p + 2)), u32(w(p + 3))}, p += 4; } }
    for (auto& x : n) x = w(p++);
    vector<bool> used(128 * be); set<u32> byClass[8]; map<array<u32, 5>, vector<Pair>> cross;   // (row, i, pat, byp, e div 64) -> (e mod 64, a)
    for (size_t j = 0; j < n[0]; j++, p += 7) { T.push_back({u32(512 * w(p) + 16 * w(p + 4) + w(p + 5)), u32(w(p + 1)), u32(w(p + 2)), u32(w(p + 3)), u32(w(p + 6))}); byClass[w(p) & 7].insert(32 * w(p + 2) + w(p + 1)); }
    for (size_t j = 0; j < n[1]; j++, p += 6) { L.push_back({u32(512 * w(p) + 16 * w(p + 3) + w(p + 4)), u32(w(p + 1)), u32(w(p + 2)), u32(w(p + 5)), 0}); byClass[w(p) & 7].insert(32 * w(p + 2) + w(p + 1)); }
    for (size_t j = 0; j < n[2]; j++, p += 11) C.push_back({u32(512 * w(p) + 16 * w(p + 1) + w(p + 2)), quad(&b[8 * (p + 3)])});
    for (u32 k = 0; k < 64 * be; k++) for (u32 x : byClass[cl[k] & 7]) used.at(128 * (k / 64) + x) = true;
    for (size_t j = 0; j < n[3]; j++, p += 8) {
      P.push_back({u32(64 * w(p) + w(p + 1)), u32(w(p + 2)), u32(w(p + 3)), u32(w(p + 4)), u32(w(p + 5)), u32(w(p + 7) / 344)});
      used.at(128 * w(p) + 32 * w(p + 3) + w(p + 2)) = true;
    }
    auto term = [&](u32 e, u32 h, u32 a, u32 i, u32 s, u32 pat, bool byp) { cross[{4 * h + s, i, pat, byp, e / 64}].push_back({e % 64, a}); };
    for (size_t j = 0; j < n[4]; j++, p += 7) { term(w(p), w(p + 1), w(p + 2), w(p + 3), w(p + 4), w(p + 5), w(p + 6)); used.at(128 * w(p + 1) + 32 * w(p + 4) + w(p + 3)) = true; }
    for (size_t j = 0; j < n[5]; j++, p += 5) R.push_back({u32(w(p)), u32(w(p + 1)), u32(w(p + 2)), w(p + 1) ? ZERO : phi(F(w(p + 3), w(p + 4)))});
    nO = w(p++); u32 nx = pats[1].size();
    for (u32 j = 0; j < nO; j++, p += 5) {
      for (u32 a = 0; a < 16; a++) term(w(p), w(p + 1), a, w(p + 2), w(p + 3), nx + 16 * w(p + 4) + a, false);
      u32 x = 128 * w(p + 1) + 32 * w(p + 3) + w(p + 2); g.push_back(x); used.at(x) = false;
    }
    for (u32 x = 0; x < 128 * be; x++) if (used[x]) g.push_back(x);
    lp = pats[0]; lt.resize(lp.size());
    for (int r = 0; r < 4; r++) {
      V g(512); for (int i = 0; i < 512; i++) if (i / 16 % 4 == r) g[i] = ZE[8 * (i % 16) + i / 64];
      for (size_t k = 0; k < lp.size(); k++) { Terms t; for (auto& z : lp[k]) z.terms(g, t); for (auto& z : t) if (!z.second.zero() && z.first < 1664) lt[k][r].push_back(z); }
    }
    for (auto& a : pats[1]) {   // modes from 4 on multiply by a word of the matrix
      xt.emplace_back();
      for (auto& z : a) if (z.m < 4) z.terms(ZE, xt.back()); else for (u32 j = 0, k = z.m - 4; j < min(z.n, 64u); j++) {
        F y = phiInv(phi(F(w(p + 2 * (k / 4)), w(p + 2 * (k / 4) + 1))) * ZE[j + 64 * (k % 2)]);
        Piece{z.s + j, z.d < 128 ? u128(k / 2 % 2 ? y.hi() : y.lo()) << int(z.d) : 0, 1, 3}.terms(ZE, xt.back());
      }
    }
    for (int i = 0; i < 128; i++) xt.push_back({{1620, ZE[i]}});
    NPW = w(p + 25); empty = quad(&b.at(8 * (p + 40))); pad = empty + quad(padRoot.data());
    map<Pair, u32> pairNo; map<vector<u32>, u32> setNo;
    for (auto& z : cross) {
      vector<u32> s; for (auto u : z.second) s.push_back(pairNo.emplace(u, pairNo.size()).first->second);
      sort(s.begin(), s.end()); u32 k = setNo.emplace(s, setNo.size()).first->second; auto& y = z.first;
      if (X.empty() || X.back().row != y[0] || X.back().i != y[1] || X.back().pat != y[2] || X.back().byp != y[3]) X.push_back({y[0], y[1], y[2], !!y[3], {}});
      X.back().parts.push_back({y[4], k});
    }
    pairs.resize(pairNo.size()); for (auto& z : pairNo) pairs[z.second] = z.first;
    sets.resize(setNo.size()); for (auto& z : setNo) sets[z.second] = z.first;
  }
};
}
