// merge_slot.h: a merge proof in a slot, Derive for merge proofs, and the weights of a merge proof's columns.
#pragma once
#include "slots.h"
namespace pv {
/// o_j = the sum of a_q X_j(WT[pos_q]) over q < t, for j < n <= 1024
inline V sumAt(const u32* pos, const F* a, int t, int n) {
  static const Small small; V o(n); u16 X[1024]; F lo[256], hi[256];
  for (int q = 0; q < t; q++) {
    small.X(pos[q], n, X);
    for (int b = 0; b < 8; b++) { F x = a[q] * WC[b], y = a[q] * WC[8 + b]; for (int i = 0; i < 1 << b; i++) lo[(1 << b) + i] = lo[i] + x, hi[(1 << b) + i] = hi[i] + y; }
    for (int j = 0; j < n; j++) o[j] += lo[X[j] & 255] + hi[X[j] >> 8];
  }
  return o;
}
/// Bit j of the coordinates of row p of a polynomial meets coefficient mu j + e, for each e with no bit in common with p.
inline void phase(const V& C, int mu, int p, F* o) { for (int j = 0; j < 128; j++) { o[j] = ZERO; for (int e = 0; e < mu; e++) if (!(e & p)) o[j] += C[mu * j + e]; } }
/// Refuses a point in GF(2^64). Every merge record comes here, in its slot or as a top.
inline void basisAt(F th, F* I) { if (!coordinates(Xt(th, ONE, 128).data(), I)) NO("vnode"); }

struct MergeSlot : Slot {
  Frame f; const MergeType& y; V pathLinks, climbLinks, last, m2, m3, m4[4], m5, wide, packs, lanes, z, mb, q3; F onRoot, c4[4]; Spread codes; Lin hint;
  F LAc(int s, int k) const { return f.c(f.c.LA + 5 * s + k); }
  /// The weights of the 16-byte elements of a message
  V elements(int i) const {
    auto& w = y.w[i]; V o(w.L / 16);
    for (int k = 0; k < w.L / 16; k++) { int j = k - 8 * w.B; o[k] = j < 0 ? f.in(w.c0 + k / 8) * f.p8[k % 8] : (f.in(w.c0 + 2 * j) + ZE[64] * f.in(w.c0 + 2 * j + 1)) * f.thm; }
    return o;
  }
  F symbol(int i, int n) const { auto& w = y.w[i]; int j = n - 64 * w.B; return j < 0 ? f.in(w.c0 + n / 64) * f.TB[n % 64] : f.in(w.c0 + j / 4) * f.TB[64 + j % 4]; }
  MergeSlot(const MergeRecord& parent, const Weights& w, const Layout& L, const MergeType& y) : f(parent, w, L), y(y) {
    auto& c = f.c; int n = y.f, cb = y.cb, ms = y.ms, N2 = y.N2; F t72 = pow(f.r.t, 72);
    for (int q = 0; q < y.t; q++) {
      for (int d = 0; d < y.dep; d++) pathLinks.push_back(f.link(d ? y.cp + q * y.dep + d - 1 : q * cb + cb - 1, y.cp + q * y.dep + d));
      int e = y.cp + q * y.dep + y.dep - 1; last.push_back(f.rh(e)); f.A += last[q] * f.out(e) * f.t0;
      if (y.col.L < 128 * cb) f.fix(q * cb + cb - 1, 0, (y.col.L & 127) / 2, 64);
    }
    for (int i = 0; i < 8; i++) if (y.w[i].B) {
      for (int e = 0; e < y.dp; e++) climbLinks.push_back(f.link(y.level(i, e), y.level(i, e + 1)));
      if (y.w[i].L < 128 * y.w[i].B) f.fix(y.w[i].c0 + y.w[i].B - 1, 0, (y.w[i].L & 127) / 2, 64);
    }
    if (y.lm) f.fix(y.nc0 - 1, 0, NZ & 63, 64);
    onRoot = dot(c.UF[1], f.TB, 32);
    // Messages 2 and 8 are read at the points of the columns.
    V code(y.ng);
    for (int k = 0; k < y.ng; k++) for (int i = 0; i < y.ps; i++) code[k] += KA(i) * symbol(1, y.ps * k + i);
    for (int k = 0; k < 1792; k++) z.push_back(symbol(7, 64 * y.za + k));
    if (y.one) for (int k = 0; k < 1792; k++) code[k] += ZE[64] * z[k];
    else {
      for (int k = 0; k < 2 * NZ; k++) code[k] += ZE[64] * (k & 1 ? z[k / 2] : symbol(7, y.zPlace(k)));
      for (int k = NZ; k < 1792; k++) code[(64 * y.za + k) / 2] += KA(k & 1) * z[k];   // the zero fill keeps the weights of message 2
    }
    codes = Spread(code, 11 + y.lm, 32 >> y.lm, 8); f.hints(ONE, hint);
    V e2 = elements(2), e3 = elements(3), e4 = elements(4); m2.resize(316); m3.resize(N2);
    for (int s = 0; s < n; s++) {
      for (int i = 0; i < 316; i++) m2[i] += LAc(s, 2) * e2[316 * s + i];
      for (int i = 0; i < N2; i++) m3[i] += LAc(s, 3) * e3[N2 * s + i];
      f.A += LAc(s, 0) * e2[316 * s + 63] + LAc(s, 2) * dot(y.sumRows.data(), &e3[N2 * s], 256) + LAc(s, 3) * e4[(2 * ms - 1) * s + ms - 1];
    }
    m4[0].resize(2 * ms - 1); for (int s = 0; s < n; s++) for (int i = 0; i < 2 * ms - 1; i++) m4[0][i] += LAc(s, 4) * e4[(2 * ms - 1) * s + i];
    m4[1].assign(&e2[316 * n], &e2[316 * n] + 64);
    if (y.one) wide.assign(e4.begin() + 2 * ms - 1, e4.end());
    else {
      for (int i = 0; i < y.NQ; i++) m3[i] += c(c.LA + 42) * e3[N2 * n + i];
      f.A += c(c.LA + 41) * dot(y.sumGroups.data(), &e3[N2 * n], y.NQ);
      V e5 = elements(5); wide = elements(6); m5.resize(13);
      for (int i = 0; i < 13; i++) m5[i] = c(c.LW) * e5[i] + (i < 7 ? c(c.LA + 43) * e5[13 + i] : ZERO);
      f.A += c(c.LA + 42) * dot(y.sumSlots.data(), &e5[13], 7);
      for (int s = 0; s < 4; s++) q3.push_back(LAc(s, 4) * dot(Xt(WT[s], ONE, 13).data(), e5.data(), 13));
    }
    packs.resize(13);
    for (int e = 0; e < 25; e++) { packs[e / 2] += dot(&ZE[64 * (e & 1)], &wide[64 * e], 64); f.A += c(c.LT) * c.wb[32 + e] * dot(c.uz, &wide[64 * e], 64); }
    packs[12] += ZE[64] * wide[1620]; f.A += dot(f.hw, &wide[1600], 4) + dot(f.hw + 20, &wide[1620], 4);
    for (int b = 0; b < cb; b++) mb.push_back(f.r.LB[4 * b] + (b ? f.r.LB[4 * b - 1] * t72 : ZERO));
    for (int L = 0; L < y.NL; L++) lanes.push_back(L < 16 * cb ? mb[L / 16] * f.TB[4 * (L % 16) + 3] : mb[L - 16 * cb] * f.TB[67]);
    for (int i = 0; i < 4; i++) c4[i] = pow(f.r.t, 3 - i);
  }
  F columns(const MergeRecord& r) const {
    F la[32], I[128], om[64], Om[128], C[128], l[128], o[128], D[128]; int rho = y.rho, cb = y.cb;
    for (int q = 0; q < y.t; q++) la[q] = f.c.lq[q] * f.r.LA[q];
    V Cq = sumAt(r.pos, la, y.t, max(rho, 128 * y.mu)), slot = r.slotWeights(); B S = r.seedBytes(); Acc s;
    for (int k = 0; k < y.jc; k++) {   // sums over all blocks but the last, the last block, the 64 symbols, and the 4 of lane 16
      Acc a[4][64]; F x[64];
      for (int b = 0; b < cb + 68; b++) { r.seedChunk(S, b, k, x); F w = b < cb ? mb[b] : f.TB[b - cb]; Acc* o = a[b + 1 < cb ? 0 : b < cb ? 1 : b < cb + 64 ? 2 : 3]; for (int z = 0; z < 64; z++) o[z].add(w, x[z]); }
      for (int z = 0; z < 64 && 64 * k + z < rho; z++) { F u = a[0][z].get(); s.add(Cq[64 * k + z], u * a[3][z].get() + (u + a[1][z].get()) * a[2][z].get()); }
    }
    basisAt(r.th, I); for (int a = 0; a < 64; a++) om[a] = c4[a / 16] * DUt[a % 16];
    byBits(r.LA.data(), om, 64, Om); F t;
    for (int p = 0; p < y.mu; p++) {
      phase(Cq, y.mu, p, C); Lin4 onBits(C); for (int b = 0; b < 128; b++) l[b] = onBits(I[b]);
      shifted(Om, l, o); Lin4 map(l); V b0(y.NL);
      for (int L = 0; L < y.NL && L * y.mu + p < y.NG; L++) {
        F b1; int h; r.row(L * y.mu + p, slot, b0[L], b1, h);
        if (!b1.zero()) { Acc w; for (int a = 0; a < 64; a++) w.add(om[a], map(ZE[64 * h + a] * b1)); t += lanes[L] * w.get(); }
      }
      byBits(b0.data(), lanes.data(), y.NL, D); t += dot(D, o, 128);
    }
    return s.get() + ZE[64] * t;
  }
  F value(const Record& r_) override {
    auto& r = (const MergeRecord&)r_; auto& c = f.c; F side[2], Y, A = columns(r); Acc s;
    for (int q = 0; q < y.t; q++) {
      for (int d = 0; d < y.dep; d++) side[r.pos[q] >> d & 1] += pathLinks[q * y.dep + d];
      int x = r.pos[q] >> y.dep; side[x & 1] += last[q] * f.in(y.cw + x / 2); s.add(c.lq[q], codes(r.pos[q]));
    }
    V w(c.UF[1], c.UF[1] + 32);
    for (int i = 0; i < 8; i++) if (y.w[i].B) {
      for (int e = 0; e < y.dp; e++) side[r.place[i] >> e & 1] += climbLinks[y.ri[i] * y.dp + e];
      int k = y.level(i, r.depth); F h = f.rh(k); s.add(h * f.out(k), onRoot); Y += h * f.symbols(w, r.root[i].data());
    }
    s.add(side[0], f.t0); s.add(side[1], f.t1);
    V X = Xt(r.th, ONE, 1792); for (int i = 0; i < 1792; i++) s.add(z[i], hint(X[i]));
    s.add(c(c.L4), dot(X.data(), wide.data(), WIDE));
    F q0 = c(c.LA + 40), q1 = y.one ? r.nv * c(c.LA + 2) : c(c.LA + 41), onU = y.one ? LAc(0, 3) : c(c.LW), onGates = y.one ? LAc(0, 4) * r.a[0] : c(c.LW), h, u, g;
    A += atX(m2, r.r1) + atX(m3, r.r2); s.add(q1, dot(r.LA.data(), m4[1].data(), 64)); s.add(q0, dot(r.a1.data(), m4[1].data(), 64)); Y += q0 * r.y;
    F sq_[9] = {r.t}; for (int i = 1; i < 9; i++) sq_[i] = sq(sq_[i - 1]);
    V pw = pwt(sq_, ONE, 9); A += dot(pw.data(), m4[0].data(), m4[0].size());
    s.add(onGates * f.kW, dot(pw.data(), f.TP.data(), ONE_GATE)); Y += onGates * pw[ONE_GATE];
    if (!y.one) A += atX(m5, r.r3) + dot(q3.data(), r.a, 4);
    for (int e = 0; e < 25; e++) u += r.uh[e] * dot(r.uu.data(), &wide[64 * e], 64);
    s.add(onU, u + dot(r.ud.data(), &wide[1600], 40)); s.add(y.one ? c(c.LA + 3) : c(c.LA + 43), dot(r.u13.data(), packs.data(), 13));
    return f.value(A + s.get(), Y);
  }
};

/// What a log says of a slot: a live record, or else the type, weight, name and value of a cut one.
struct Child { const Record* live; int ty; u32 weight; B name, value; };
/// Derive for a merge proof: r holds the roots, places, depth and omega; nonce has the sent part of each round's nonce, below 2^(b + 2) by the format of the log.
inline void deriveMerge(SlotTypes& S, const ApprovalTable& table, MergeRecord& r, const Child* ch, const u64* nonce) {
  const MergeType& T = r.T; B link = T.pid; F th15;
  for (int c = 0; c < T.f; c++) if (!(T.admits >> ch[c].ty & 1)) NO("vnode.list");
  for (int i = 0; i < 8; i++) if (T.w[i].B) {
    B d = link + char(i) + char(T.id);
    if (!i) { d += '\0'; for (int c = 0; c < T.f; c++) d += le(ch[c].weight | ch[c].ty << 15, 3) + ch[c].name; }
    if (i == 2) d += r.om;
    GB q(4, "node round", d + r.root[i] + le(r.place[i], 2) + char(r.depth) + B(4, 0)); u64 w[16]; memcpy(w, q.b, 128); w[0] &= 0xffffffff; U4 m[16], o[8]; u64 n = 64 * nonce[T.ri[i]]; int hit = -1;
    for (int k = 0; k < 16; k++) m[k] = U4{} + w[k];
    for (int k = 0; k < 64 && hit < 0; k += 4) { m[15] = w[15] | (U4{0, 1, 2, 3} + (n + k)) << 32; blake4(m, o); for (int u = 4; u--;) if (ADMITS(!(o[0][u] & ((1u << T.gb[i]) - 1)))) hit = k + u; }
    if (hit < 0) NO("vnode");
    n += hit; memcpy(q.b + 124, &n, 4); for (int k = 0; k < 4; k++) memcpy(&link[8 * k], &o[4 + k][hit % 4], 8);
    B a = q.out(256, 1); auto coin = [&](int k, int slot) { r.raw[slot] = a.substr(16 * k, 16); return phi(F::at(&a[16 * k])); };
    if (i == 0) r.first = q;
    if (i == 1) r.second = q;
    if (i == 2) r.r1 = coin(0, 0), r.nv = coin(1, 1);
    if (i == 3) r.r2 = coin(0, 2);
    if (i == 4) r.t = coin(0, 3);
    if (i == 5 - T.one) r.r3 = coin(1, 4);
    if (i == 6 - 2 * T.one) th15 = coin(2, 5);
    if (i == 7) { u32 p[64]; for (int k = 0; k < 64; k++) p[k] = k;
      for (int k = 0; k < T.t; k++) { u32 x = num(a, 4 * k, 4); swap(p[k], p[k + (u64(x >> 10) * (64 - k) >> 22)]); r.pos[k] = p[k] << 10 | (x & 1023); } }
  }
  static const Lagrange places(64); r.th = frob(th15, 15); r.y = phi(F::at(r.om.data())); r.LA = places.at(r.r1); r.LB = T.rows.at(r.r2);
  Weights c(r.second); int G = T.G; r.a1.assign(c.a1, c.a1 + 64);
  // The curve U' at the last point
  V l(G), slot = r.slotWeights(); r.u13.resize(16);
  if (T.one) for (int j = 0; j < G; j++) l[j] = r.nv * r.LB[4 * j];
  else { F p = ONE; for (int j = 0; j < G; j++) l[j] = p * T.groups.den[j], p *= r.r2 + WT[4 * j]; p = ONE; for (int j = G; j--;) l[j] *= p, p *= r.r2 + WT[4 * j]; }
  for (int s = 0; s < T.f; s++) {
    B b = kilobytes(r.second, 32 + 10 * s, (G + 3) / 4 * 1024); F x[64];
    for (int j = 0; j < G; j++) { if (j % 4 == 0) planes(&b[256 * j], x); F k = l[j] * slot[s]; for (int i = 0; i < 16; i++) r.u13[i] += k * x[16 * (j % 4) + i]; }
  }
  // The weights U, folded at (r1, r2)
  static const vector<V> powers = [] { vector<V> p(32); for (int j = 0; j < 32; j++) for (int a = 0; a < 64; a++) p[j].push_back(frob(ZE[64 * (j / 16) + a], j % 16)); return p; }();
  F cs, k = c(c.LT) * r.LB[T.gps] * r.LA[0], s = T.one ? ONE : pow(r.t, GATES - 1);
  for (int b = 0; b < 4 * G; b++) cs += c.wg[b / 4] * r.LB[b] * c(c.US + b % 4);
  cs *= dot(c.wa, r.LA.data(), 64); r.uu.resize(64); r.uh.resize(64); r.ud.resize(64);
  for (int z = 0; z < 64; z++) { r.uu[z] = c.uz[z] * k; if (z < 25) r.uh[z] = c.wb[32 + z] * s; if (z < 40) r.ud[z] = r.uu[z] * c.wb[57] + (z < 4 ? cs * ZE[z] : ZERO); }
  for (int j = 0; j < 16; j++) {
    F x = dot(r.LA.data(), powers[j].data(), 64) * r.LB[4 * G] + dot(r.LA.data(), powers[16 + j].data(), 64) * r.LB[4 * G + 1];
    r.ud[4 + (j + 12) % 16] += c(c.L4) * x; r.ud[24 + (j + 8) % 16] += c(c.LP) * x;
  }
  for (F& x : r.ud) x *= s;
  map<int, unique_ptr<Slot>> slots; B values;
  for (int i = 0; i < T.f; i++) {
    if (ch[i].live || !ch[i].ty) {
      auto& sl = slots[ch[i].ty]; const SlotType& y = *S.ty[ch[i].ty];
      auto& L = S.layout(y.id, G);
      if (!sl) sl.reset(y.cls == 2 ? new GroupSlot(r, c, L, (const GroupType&)y, &table) : y.cls ? new MergeSlot(r, c, L, (const MergeType&)y) : (Slot*)new VoidSlot(r, c, L));
      r.a[i] = sl->value(ch[i].live ? *ch[i].live : r); F x = phiInv(r.a[i]); r.rawA[i].assign((char*)&x, 16);
    } else r.rawA[i] = ch[i].value, r.a[i] = phi(F::at(ch[i].value.data()));
    values += r.rawA[i];
  }
  r.name = nodeId(link + 'n' + char(T.id) + values);
}
}
