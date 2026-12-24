// machine.h: runs a program on a record, and says whether its constraints hold. A program has the format of
// shared/wallet-proof/program.h, which extends that of shared/flat-proof/program.h by a header word and a kind of hint.
#pragma once
#include "keccak.h"
#include "program.h"

namespace wrap {
struct Program : Prog {
  u32 symbol_map = 0;
  bool read(const vector<u8> &b) { // either format
    for (size_t head : {24, 20}) {
      size_t at = head;
      auto section = [&](auto &v) {
        u64 n = ~u64(0);
        if (at + 8 <= b.size()) memcpy(&n, &b[at], 8);
        if (n >> 28 || at + 8 + n * sizeof v[0] > b.size()) return false;
        v.resize(n), memcpy((void *)v.data(), &b[at + 8], n * sizeof v[0]), at += 8 + n * sizeof v[0];
        return true;
      };
      if (section(h) && section(w) && section(X) && section(az) && section(L) && section(P) && section(kc) && section(mp) &&
          section(fx) && at == b.size()) {
        memcpy(&ncall, &b[0], 20), memcpy(&symbol_map, &b[20], head - 20);
        return true;
      }
    }
    return false;
  }
  vector<u8> write() const {
    vector<u8> b((u8 *)&ncall, (u8 *)&ncall + 20);
    auto put = [&](const void *p, size_t n) { b.insert(b.end(), (u8 *)p, (u8 *)p + n); };
    auto section = [&](auto &v) {
      u64 n = v.size();
      put(&n, 8), put(v.data(), n * sizeof v[0]);
    };
    put(&symbol_map, 4);
    section(h), section(w), section(X), section(az), section(L), section(P), section(kc), section(mp), section(fx);
    return b;
  }
};
static inline K apply_map(const Prog &g, u32 map, K a) {
  return map ? pick(&g.mp[128 * map], u64(a)) ^ pick(&g.mp[128 * map + 64], u64(a >> 64)) : a;
}
static inline u32 lane_count(const Prog &g) { return 50 * (g.ncall + g.nhint / 12 + 1); }

struct Machine {
  const Program &g;
  vector<u64> lane;
  vector<K> wire;
  explicit Machine(const Program &g) : g(g), lane(lane_count(g)), wire(g.w.size()) {}
  K solver[128];
  u32 basis = NOL, wrong_hint = NOL; // the second for tests
  u64 at(u32 p) const { return p == NOL ? 0 : lane[p]; }
  void call(u32 slot) {
    u64 s[25];
    for (int l = 0; l < 25; l++) s[l] = lane[50 * slot + 2 * l];
    keccak(s);
    for (int l = 0; l < 25; l++) lane[50 * slot + 2 * l + 1] = s[l];
  }
  // public word k is x[k]
  void eval(u32 i, const u64 *x) {
    const Wire &w = g.w[i];
    K v = 0;
    if (w.t == 3) { // a hint: the source, its inverse, or its eight symbols over the wires from x0 on
      v = w.op == 1 ? inv(wire[w.src]) : wire[w.src];
      if (w.op == 2 && basis != w.x0) {
        K col[128];
        for (int j = 0; j < 128; j++) col[j] = mul(g.mp[128 * g.symbol_map + j % 16], wire[g.X[w.x0 + j / 16]]);
        if (!invert_map(col, solver)) memset(solver, 0, sizeof solver);
        basis = w.x0;
      }
      if (w.op == 2) v = pick(solver, u64(v)) ^ pick(solver + 64, u64(v >> 64));
      v = apply_map(g, w.k, v) ^ (i == wrong_hint), lane[w.ln[0]] = u64(v), lane[w.ln[2]] = u64(v >> 64);
    }
    if (w.t % 3 == 0) v = apply_map(g, w.map, K(at(w.ln[2]) ^ at(w.ln[3])) << 64 | (at(w.ln[0]) ^ at(w.ln[1])));
    if (w.t == 1) {
      v = g.kc[w.k];
      for (u32 j = 0; j < w.nx; j++) v ^= wire[g.X[w.x0 + j]];
      __m128i lo = {}, mid = {}, hi = {}; // reduced once
      auto add = [&](const K &a, const K &b) {
        __m128i s = toX(a), t = toX(b);
        lo ^= _mm_clmulepi64_si128(s, t, 0), hi ^= _mm_clmulepi64_si128(s, t, 17);
        mid ^= _mm_clmulepi64_si128(s, t, 1) ^ _mm_clmulepi64_si128(s, t, 16);
      };
      for (u32 j = 0; j < w.nl; j++) add(g.kc[g.L[w.l0 + j].c], wire[g.L[w.l0 + j].w]);
      for (u32 j = 0; j < w.np; j++) add(wire[g.P[w.p0 + j].u], wire[g.P[w.p0 + j].v]);
      v ^= fromX(reduce(lo, mid, hi));
    }
    if (w.t == 2) v = x[w.k];
    wire[i] = v;
  }
  K row(const Fx &f) const {
    return f.c ^ (at(f.ln[0]) ^ at(f.ln[1]) ^ at(f.ln[4])) ^ K(at(f.ln[2]) ^ at(f.ln[3]) ^ at(f.ln[5])) << 64;
  }
  // The record has g.rec bytes, of which the first 8 npub are the public words. Returns the number of false constraints.
  int run(const u8 *record) {
    vector<u8> rec(record, record + g.rec);
    rec.resize(g.rec + 64);
    int bad = 0;
    std::fill(lane.begin(), lane.end(), 0), basis = NOL;
    for (const HOp &o : g.h) {
      u64 x = 0;
      if (o.t == 0) memcpy(&x, &rec[o.a], o.c & 15), lane[o.d] = x ^ at(o.b);
      if (o.t == 1) lane[o.d] = o.c ^ at(o.a) ^ at(o.b);
      if (o.t == 2) call(o.d);
      if (o.t == 3 && at(o.a) >> o.c & 1)
        for (int i = 0; i < 8; i += 2) std::swap(lane[o.d + i], lane[o.b + i]);
      if (o.t == 4) bad += memcmp(&lane[o.a], &rec[o.b], 8) != 0;
      if (o.t == 5) lane[o.d] = o.c ^ (at(o.a) >> (o.b & 63) & ((u64(1) << (o.b >> 8)) - 1));
    }
    for (u32 i = 0; i < g.w.size(); i++) eval(i, (const u64 *)rec.data());
    for (u32 a : g.az) bad += wire[a] != 0;
    for (const Fx &f : g.fx) bad += row(f) != 0;
    return bad;
  }
};
} // namespace wrap
