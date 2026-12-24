// merge.h: the types that fill slots, their layouts and identifiers, and the record of a merge proof (S2 of the ledger's theorems).
#pragma once
#include "back.h"
#include "fold.h"
namespace pv {
inline F tower(u64 x) { return phi(F(x)); }
inline u64 framed(u64 tag, u64 w) { return w | tag << 51 | 0x9Full << 56; }
/// Lane 16 of a call whose mark is k >= 1
inline u64 marked(int k) { return k < 2 ? 0 : k < 6 ? u64(0x0f + k) | 0x80ull << 56 : k == 6 ? framed(28, 0) : k < 17 ? framed(29, k - 6) : 0; }
inline B nodeId(const B& s) { char r[] = "node id ?"; r[8] = s[32]; return G(r, s); }
/// n bytes of a round's vectors, from kilobyte k on
inline B kilobytes(const GB& c, int k, size_t n) { B s(n, 0); answer(c, 16 + 16 * k, n, (u8*)&s[0]); return s; }
/// 64 elements stored as 16 planes of bytes
inline void planes(const char* p, F* o) { for (int z = 0; z < 64; z++) { u8 b[16]; for (int i = 0; i < 16; i++) b[i] = p[64 * i + z]; o[z] = phi(F::at(b)); } }
enum { GATES = 244, EXTRA = 144, ONE_GATE = 242, WIDE = 1640, NZ = 1768 };

/// Gates 0 .. 241 on a row of 1,664 entries.
inline V gates(const F* v) {
  auto chi = [](const V& x) { V o(1600); for (int i = 0; i < 1600; i++) o[i] = x[i] + (x[i / 320 * 320 + (i + 64) % 320] + ONE) * x[i / 320 * 320 + (i + 128) % 320]; return o; };
  auto lin = [](const V& x) { V b = addParities(x, {{4, 0}, {1, 63}}), o(1600); for (int i = 0; i < 1600; i++) o[i] = b[cameFrom(i)]; return o; };
  auto constant = [&](V x, int n) { for (int i = 0; i < 4; i++) for (int z = 0; z < 64; z++) if (RC[12 + 3 * i + n] >> z & 1) x[z] += v[1600 + i]; return x; };
  V x(v, v + 1600), Fw = constant(chi(lin(constant(chi(lin(constant(x, 0))), 1))), 2), c = chi(x), Iv(1600), b(1600), g;
  for (int i = 0; i < 1600; i++) Iv[i] = x[i] + (x[i / 320 * 320 + (i + 64) % 320] + ONE) * c[i / 320 * 320 + (i + 128) % 320];
  vector<pair<int, int>> taps; for (int t : TI_) taps.push_back({(5 - t / 64) % 5, (64 - t % 64) % 64});
  for (int i = 0; i < 1600; i++) b[i] = Iv[goesTo(i)];
  V Bk = addParities(b, taps), LFw = lin(Fw);
  for (const V* y : {&Fw, &Bk}) { for (int s = 0; s < 68; s++) g.push_back(dot(ZE.data(), &(*y)[16 * s], 16)); for (int k = 0; k < 4; k++) g.push_back(dot(ZE.data(), &(*y)[1088 + 128 * k], 128)); }
  auto quarters = [&](auto entry) { for (int e = 0; e < 4; e++) { F s; for (int i = 0; i < 16; i++) s += ZE[8 * i] * entry(16 * e + i); g.push_back(s); } };
  auto lanes = [&](const V& y, int a, int e, int z, bool squared = false) { F s; for (int n = a; n <= e; n++) s += (squared ? sq(ZE[n % 8]) : ZE[n % 8]) * y[64 * n + z]; return s; };
  auto state = [&](const V& y, vector<int> cuts) { for (size_t i = 0; i + 1 < cuts.size(); i++) quarters([&](int z) { return lanes(y, cuts[i], cuts[i + 1] - 1, z); }); };
  state(LFw, {0, 8, 16, 24, 25}); state(Fw, {0, 2, 4, 8, 16, 17, 24, 25}); state(Iv, {0, 8, 16, 24, 25}); state(Bk, {0, 8, 16, 24, 25});
  for (int h = 0; h < 2; h++) quarters([&](int z) { F s; for (int u = 0; u < 8; u++) s += ZE[u] * (Bk[64 * u + z] + Bk[64 * (u + 8 - 4 * h) + z]); return s * v[1620 + h]; });
  quarters([&](int z) { F s; for (int u = 0; u < 8; u++) s += ZE[u] * x[64 * u + z] * x[64 * (8 + u) + z]; return s; });
  g.push_back(v[1620] * v[1621]); g.push_back(v[1622] * v[1623]);
  for (int h = 0; h < 2; h++) quarters([&](int z) { int a = 8 * h, o = 8 - a; return lanes(x, a, a + 7, z, true) * lanes(x, o, o + 7, z) + lanes(x, a, a + 7, z); });
  return g;
}

/// Where a type's calls lie in a slot of G groups: call i is in cell m[i] = 64 group + place. prev chains a sponge, dst takes the output as a half.
struct Layout {
  vector<int> m, prev, dst; vector<u8> half, mark;
  Layout(int nc, int G) : m(nc), prev(64 * G, -1), dst(64 * G, -1), half(64 * G), mark(64 * G) {}
  void link(int from, int to, int h) { dst[m[from]] = m[to]; half[m[from]] = h; }
  void fill(vector<bool>& used, int a, int e) { for (int x = 0; a < e; a++) { while (used.at(x)) x++; m[a] = x++; } }
};
struct SlotType { int id = 0, cls = 0, nc = 0, step = 0; B pid = B(32, 0); virtual Layout layout(int G) const { return Layout(0, G); } virtual bool fits(int G) const { return nc <= 64 * G; } virtual ~SlotType() {} };

/// A group, with its approval proof if pair. Calls: columns, paths, strings 0 .. 7, hints, climbs; then the approval's columns, paths and strings.
struct GroupType : SlotType {
  const Tables& T; bool pair; int cb, cp, cc, np, c0[9], nl[8], n0, ap, a0[5]; enum { t = 40, LV = 10, ab = 3, al = 37, oq = 1816 };
  static constexpr int alen[4] = {128, 6048, 1648, 4208};
  GroupType(int id_, const Tables& T, bool pair) : T(T), pair(pair) {
    id = id_; cls = 2; cb = (18 + (T.g.size() + 3) / 4) / 17 + 1; cp = t * cb; np = T.NPW - 7;
    int n[8] = {16 + 2 * np, 1284, 636, 316, int(4 + 2 * T.NP3()), int(4 + 2 * (1624 + T.DL())), 1756, 526}, c = cp + t * LV;
    for (int k = 0; k < 8; k++) nl[k] = n[k], c0[k] = c, c += n[k] / 17 + 1;
    c0[8] = c; cc = c + 5; n0 = nc = cc + 27; ap = n0 + al * ab; c = ap + 4 * al;
    for (int k = 0; k < 4; k++) a0[k] = c, c += alen[k] / 136 + 1;
    a0[4] = c; if (pair) nc = c + 2;
  }
  /// The call at height h of round i: -1 ends the message, 0 is the chain, 1 to 3 climb.
  int lowest(int i) const { return i % 7 ? -1 : 0; }
  int up(int i, int h) const { return h > 0 ? cc + 3 * i + h - 1 : h > lowest(i) ? cc + 20 + i : c0[i + 1] - 1; }
  static u64 pad(u64 i, int h) { return i > 6 ? framed(31, 5ull << 40) : h < 0 ? framed(31, 6ull << 40 | (i + 1)) : h ? framed(31, 7ull << 40 | (i + 1) << 34 | u64(h) << 32) : framed(30, (i + 1) << 32); }
  int chain(int i) const { return i ? a0[4] + i - 1 : a0[0]; }
  bool fits(int G) const override { return nc <= 64 * G && cb + ab <= G && nc + !pair * ab * al <= 64 * G; }
  Layout layout(int G) const override {
    Layout L(nc, G); vector<bool> u(64 * G + 1);
    for (int j = 0; j < ab; j++) for (int q = 0; q < al; q++) u[64 * (cb + j) + q] = true;
    for (int i = 0; i < cp; i++) u[L.m[i] = 64 * (i % cb) + i / cb] = true;
    L.fill(u, cp, n0);
    for (int i = 0; i < cp; i++) { if (i % cb) L.prev[L.m[i]] = L.m[i - 1]; L.mark[L.m[i]] = i % cb == cb - 1 ? 6 : 0; }
    for (int q = 0; q < t; q++) for (int d = 0; d < LV; d++) L.mark[L.m[cp + q * LV + d]] = 7 + d;
    for (int k = 0; k < 8; k++) for (int i = c0[k] + 1; i < c0[k + 1]; i++) L.prev[L.m[i]] = L.m[i - 1];
    for (int i = 1; i < 7; i++) L.link(up(i, -1), up(i, 0), 1);
    if (!pair) return L;
    u.assign(u.size(), false);
    for (int i = n0; i < ap; i++) L.m[i] = 64 * (cb + (i - n0) % ab) + (i - n0) / ab;
    for (int i = 0; i < ap; i++) u[L.m[i]] = true;
    L.fill(u, ap, nc);
    for (int i = n0; i < ap; i++) { if ((i - n0) % ab) L.prev[L.m[i]] = L.m[i - 1]; if ((i - n0) % ab == ab - 1) L.mark[L.m[i]] = 6; }
    for (int i = ap; i < a0[0]; i++) L.mark[L.m[i]] = 7 + (i - ap) % 4;
    for (int k = 0; k < 4; k++) for (int i = a0[k] + 1; i < a0[k + 1]; i++) L.prev[L.m[i]] = L.m[i - 1];
    for (int i = 0; i < 3; i++) { L.link(a0[i ? i + 1 : 4] - 1, chain(i), 1); if (i) L.link(chain(i - 1), chain(i), 0); }
    return L;
  }
};

/// A merge proof with four slots or one. Calls: columns, paths, the eight messages in one chain, and eight steps of climbing a round.
struct MergeType : SlotType {
  bool one; int f, G, t, rho, lm, mu, ps, m2, gps, NG, NL, cb, ng, za, N2, NQ, ms, jc, cp, cw, nc0, nr = 0, ri[8], gb[8]; enum { dep = 10, dp = 8 };
  /// Block k of a message is its bytes from 128 k on, with lane 16 taken from the end.
  struct Message { int L, B, c0; int extras() const { return L > 128 * B ? (L - 128 * B) / 8 : 0; } } w[8], col;
  Lagrange rows, groups; V sumRows, sumGroups, sumSlots; u32 admits = 0;
  static Lagrange everyFourth(int G) { Lagrange l(0); for (int j = 0; j < G; j++) { F d = ONE; for (int i = 0; i < G; i++) if (i != j) d *= WT[4 * i ^ 4 * j]; l.den.push_back(inv(d)); } return l; }
  static V sumOver(int m, int step, int n) { V s(n); for (int j = 0; j < m; j++) { V X = Xt(WT[step * j], ONE, n); for (int i = 0; i < n; i++) s[i] += X[i]; } return s; }
  MergeType(int id_, bool one, int G) : one(one), G(G), rows(4 * G + 3), groups(everyFourth(G)) {
    id = id_; cls = 1; f = one ? 1 : 4; t = one ? 23 : 32; rho = one ? 195 : 697; lm = !one; mu = 1 << lm; ps = one ? 4 : 2; ms = one ? 243 : 244;
    m2 = 4 * G + 3; gps = m2 - 1; NG = f * gps; NL = (NG + mu - 1) / mu; cb = (8 * NL + 143) / 136; col = {8 * NL, cb, 0}; ng = mu * WIDE + rho - 1;
    za = lm ? (2 * NZ * (mu - 1) - 81) / 136 : 0; N2 = 5 * m2 - 4; NQ = one ? 0 : m2 + G - 1; jc = (rho + 63) / 64; cp = t * cb; cw = cp + t * dep;
    int L[8] = {4096, 2 * ps * ng, 16 * (316 * f + 64), 16 * (N2 * f + NQ), 16 * (2 * ms - 1 + one * WIDE) * f, one ? 0 : 16 * (6 * f - 4), one ? 0 : 16 * WIDE,
      lm ? 2 * NZ * (mu - 1) + 3584 : 2 * NZ}, c = cw;
    static const int g4[8] = {10, 20, 14, 14, 14, 9, 18, 17}, g1[8] = {10, 19, 14, 14, 17, 0, 0, 20};
    for (int i = 0; i < 8; i++) { w[i] = {L[i], i == 7 ? za + 28 : i && L[i] ? (L[i] + 143) / 136 : L[i] / 128, c}; c += w[i].B; ri[i] = nr; nr += !!w[i].B; gb[i] = (one ? g1 : g4)[i]; }
    nc0 = c; nc = c + nr * dp;
    int p[24] = {'S' + 256 * one + 65536 * (lm + 4 * ps), 12, id, 1, f, G, 1, 64, dep, t, rho, 64, 98 + 256 * dp, 1, 1, WIDE}; memcpy(p + 16, gb, 32);
    pid = nodeId(B(32, 0) + 't' + B((char*)p, 96));
    sumRows = sumOver(m2, 1, 256); sumGroups = sumOver(G, 4, 192); sumSlots = sumOver(f, 1, 8);
  }
  /// The call whose output is level e of round i; the place of coefficient C of the last message among its symbols.
  int level(int i, int e) const { return e ? nc0 + dp * ri[i] + e - 1 : w[i].c0 + w[i].B - 1; }
  int zPlace(int C) const { int p = C & (mu - 1), I = C >> lm, q = p * NZ + I; return p == mu - 1 ? 64 * za + I : q < 64 * za ? q : q + 1792; }
  bool fits(int g) const override { return nc <= 64 * g && cb <= g; }
  Layout layout(int g) const override {
    Layout L(nc, g); vector<bool> u(64 * g + 1);
    for (int i = 0; i < cp; i++) u[L.m[i] = 64 * (i % cb) + i / cb] = true;
    L.fill(u, cp, nc);
    for (int i = 0; i < cp; i++) { int k = i % cb; if (k) L.prev[L.m[i]] = L.m[i - 1]; L.mark[L.m[i]] = k == cb - 1 ? 2 : k >= col.extras(); }
    for (int i = cp; i < cw; i++) L.mark[L.m[i]] = 3;
    for (int i = nc0; i < nc; i++) L.mark[L.m[i]] = 5;
    for (auto& x : w) for (int b = 0; b < x.B; b++) { int i = x.c0 + b; if (i > cw) L.prev[L.m[i]] = L.m[i - 1]; L.mark[L.m[i]] = b == x.B - 1 ? 4 : b >= x.extras(); }
    return L;
  }
};

/// The slot types of a branch: 0 is void, and step s has 4s + 1 (group), 4s + 2 (four slots), 4s + 3 (one slot), 4s + 4 (group and approval).
struct SlotTypes {
  vector<unique_ptr<SlotType>> ty; map<pair<int, int>, Layout> laid; B free;   // free: the digest of the ids with the wallet types read as 0
  const Layout& layout(int id, int G) { auto i = laid.find({id, G}); return (i != laid.end() ? i : laid.emplace(make_pair(id, G), ty[id]->layout(G)).first)->second; }
  MergeType& merge(int id) { return (MergeType&)*ty.at(id); }
  SlotTypes(const vector<const Tables*>& T, const vector<B>& groupIds, const B& aty) {
    ty.emplace_back(new SlotType);
    for (size_t s = 0; s < T.size(); s++) {
      int G = T[s]->K > 256 ? 35 : 31;
      ty.emplace_back(new GroupType(4 * s + 1, *T[s], false)); ty.emplace_back(new MergeType(4 * s + 2, false, G));
      ty.emplace_back(new MergeType(4 * s + 3, true, G)); ty.emplace_back(new GroupType(4 * s + 4, *T[s], true));
      for (int i = 1; i < 5; i++) ty[4 * s + i]->step = s;
    }
    vector<B> own; for (auto& y : ty) own.push_back(y->pid);
    B base = gatesDigest(), ids; bind(base, B(32, 0));
    for (auto& y : ty) { if (y->cls == 1) ids += y->pid; y->pid = y->cls == 2 ? groupIds[y->step] : own[y->id]; }
    free = G("n0", ids); bind(base, aty);
  }
 private:
  /// The rules, the pads, and all gates at a point drawn from them.
  static B gatesDigest() {
    B g = B(32, 0) + 'g'; for (u32 c : {8, 32, 9, 1 << 14, 16, 8, 6, int(GATES), int(NZ)}) g += le(c, 4);
    for (int k = 0; k < 20; k++) g += le(marked(k), 8);
    B s = kilobytes(GB(1, "node id g", g), 0, 26624); V v(1664); for (int e = 0; e < 26; e++) planes(&s[1024 * e], &v[64 * e]);
    V y = gates(v.data()); B p(4096, 0);
    for (int i = 0; i < 144; i++) { F a = phiInv(y[i]); int k = i % 72; for (int b = 0; b < 16; b++) p[1024 * (2 * (i / 72) + k / 64) + 64 * b + k % 64] = ((char*)&a)[b]; }
    for (int i = 144; i < 242; i++) { F a = phiInv(y[i]); p.append((char*)&a, 16); }
    return nodeId(g + p);
  }
  void bind(B b, const B& aty) {
    for (int s = 0; s < 8; s++) {
      for (auto& y : ty) if (y->step == s) {
        B head = B(1, 'b') + char(y->id) + char(y->cls) + le(y->nc, 4); b = nodeId(b + head + y->pid);
        if (y->cls == 2 && ((GroupType&)*y).pair) b = nodeId(b + head + aty);
      }
      for (auto& y : ty) if (y->cls == 1 && y->step == s) {
        auto& M = (MergeType&)*y;
        for (auto& x : ty) if (x->step <= s && (x->cls < 2 || x->step + 1 >= s) && x->fits(M.G)) {
          M.admits |= 1u << x->id; auto& L = layout(x->id, M.G); B g = M.pid + 'l';
          for (int q : L.m) g += le(q, 2) + le(L.prev[q], 2) + le(L.dst[q], 2) + char(L.half[q]) + char(L.mark[q]);
          M.pid = nodeId(g);
        }
        M.pid = nodeId(b + 'i' + M.pid + le(M.admits, 4));
      }
    }
  }
};
}
