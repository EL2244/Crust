// group.h: the record of a group proof, and its public words (Stmt, RoundPoints, Coin, Pubs and Words.lean).
#pragma once
#include "oracle.h"
#include "tables.h"
namespace pv {
/// The records of the closed epochs below an anchor, with what the words read of their subroots.
struct History {
  vector<B> recs; vector<vector<Quad>> tops;
  void add(const B& r) { recs.push_back(r); tops.emplace_back(); for (size_t o = 136; o + 64 <= r.size(); o += 64) tops.back().push_back(quad(&r[o])); }
};
/// The statement of a group: 784 bytes as V derives them, its history and the stubs.
struct Stmt {
  B head, stub, approval; const History* hist; u32 step;
  u32 K() const { return num(head, 4, 4); }
  u32 e() const { return num(head, 8, 4); }
  u32 p() const { return num(head, 12, 4); }
  u32 n() const { return num(head, 20, 4) & 4095; }
  u32 g() const { return num(head, 20, 4) >> 12; }
  u32 R() const { return num(head, 720, 4); }
  bool pair() const { return g() < R(); }
  enum { PID = 48, TXID = 80, A = 112, ID = 144, AL = 208, AP = 240, TY = 272, NX = 304, NR = 336, NF = 368, CM = 496, RT = 624, ZID = 688 };
  const char* at(int o) const { return &head[o]; }
  /// 33 words
  V pubs() const {
    V w(33); char* o = (char*)w.data(); u64 N = n(), G = g();
    memcpy(o, at(PID), 32); memcpy(o + 33, at(PID), 31); memcpy(o + 64, at(AL), 32); memcpy(o + 96, at(ID), 64); memcpy(o + 160, at(CM), 192);
    w[22] = F(e()); w[23] = F(e() + 1); w[24] = F(num(head, 24, 8)); w[25] = F(num(head, 16, 4)); w[26] = F(num(head, 32, 8)); w[27] = F(num(head, 40, 8));
    w[28] = F(N + 4096 * G); w[29] = F(N + 4096 * (G ? G - 1 : (N + 1) / 2 - 1));
    w[30] = G ? ZERO : F(~0ull, ~0ull); w[31] = F((G ? 0 : 65535) + (R() <= G ? 65536 : 0)); w[32] = F(G ? 0 : 0xffffffff);
    for (F& x : w) x = phi(x);
    return w;
  }
};
/// The first of four words that ok admits
template <class Fn> const u8* firstOfFour(const u8* y, Fn ok) { int k = 0; while (k < 4 && !ok(F::at(y + 16 * k))) k++; if (k == 4) NO("vderive"); return y + 16 * k; }
inline bool offAxis(F c, u32 n) { c = phi(c); for (u32 j = 0; j < n; j++) if (!ADMITS(WT[j] != c)) return false; return true; }
inline bool highHalf(F c) { return ADMITS(c.hi() != 0); }
/// Derive for the groups that share a stub: the seven rounds and the coins as bytes; last gets the last link.
inline B groupCoins(const Tables& T, const Stmt& x, B* last = 0) {
  B link(32, 0), digests, co(T.n6() + 160, 0); size_t at = 0;
  for (int i = 0; i < 7; i++) {
    digests += x.stub.substr(60 * i, 60) + le(x.g() / 8, 3) + char(i + 1);
    GB q(4, "q", x.head.substr(Stmt::TY, 96) + link + digests); u8 a[64]; q.blk(0, a);
    if (a[0] || a[1] || a[2] & (i == 6 ? 15 : 3)) NO("vderive");
    link.assign((char*)a + 32, 32);
    auto first = [&](const u8* y, auto ok) { memcpy(&co[at], firstOfFour(y, ok), 16); at += 16; };
    if (i < 2) { size_t n = i ? 16 * T.nv() : 20480; answer(q, 1, n, (u8*)&co[at]); at += n; }
    else if (i < 5) { u32 n = i == 2 ? 64 : i == 3 ? 32 : T.m3(); q.blk(1, a); first(a, [&](F c) { return offAxis(c, n); }); }
    else if (i == 5) {
      vector<u8> y(128 + 2 * T.nO); answer(q, 1, y.size(), y.data()); memcpy(&co[at], y.data(), 16); at += 16;
      first(&y[16], highHalf);
      memcpy(&co[at], y.data() + 128, 2 * T.nO); at += 2 * T.nO; answer(q, 8, 10240, (u8*)&co[at]); at += 10240;
    } else {   // 24 of the 64 strata stay shut, and one place is opened in each of the others
      u32 w[64], arr[64]; bool shut[64] = {}; answer(q, 1, 256, (u8*)w);
      for (u32 k = 0; k < 64; k++) arr[k] = k;
      for (u32 k = 0; k < 24; k++) { swap(arr[k], arr[k + (u64(w[40 + k]) * (64 - k) >> 32)]); shut[arr[k]] = true; }
      for (u32 s = 0, k = 0; s < 64; s++) if (!shut[s]) { u32 p = 1024 * s + (w[k++] >> 22); memcpy(&co[at], &p, 4); at += 4; }
    }
  }
  if (last) *last = link;
  return co;
}
/// Where the 128-bit rows are packed: bit c of slot j holds bit b of row u, for the value 128 u + b; -1 if none.
inline int wideIndex(int j, int c) { int i = 48 * (j - 16) + c - 16; return j == 62 ? (c == 48 ? 0 : -1) : j >= 16 && j < 62 && c >= 16 && i > 0 && i < 2176 ? i : -1; }
/// o_i = the sum of a_t b_(i + t) over t < n, for i < n = 2^k; b has 2n - 1 entries, and t room for 6n.
inline void middle(const F* a, const F* b, size_t n, F* o, F* t) {
  if (n <= 4) { for (size_t i = 0; i < n; i++) o[i] = dot(a, b + i, n); return; }
  size_t h = n / 2; F *x = t, *y = t + n, *m = y + h;
  for (size_t i = 0; i < h; i++) y[i] = a[i] + a[h + i];
  middle(y, b + h, h, m, t + 2 * n);
  for (size_t i = 0; i + 1 < n; i++) x[i] = b[i] + b[h + i];
  middle(a, x, h, o, t + 2 * n);
  for (size_t i = 0; i + 1 < n; i++) x[i] = b[h + i] + b[n + i];
  middle(a + h, x, h, o + h, t + 2 * n);
  for (size_t i = 0; i < h; i++) o[i] += m[i], o[h + i] += m[i];
}
/// From the values l_0 .. l_127 of an F2-linear map on powers of x, and m: o_b = sum_t m_t l(x^(b + t)).
inline void shifted(const F* m, const F* l, F* o) {
  F e[256], t[768]; copy(l, l + 128, e);
  for (int n = 128; n < 255; n++) e[n] = e[n - 128] + e[n - 127] + e[n - 126] + e[n - 121];
  middle(m, e, 128, o, t);
}
static const int BT[4] = {15, 5, 3, 1};

/// A group's statement with its coins, and all that the words take from them.
struct Group {
  const Tables& T; const Stmt& x; const B& co;
  V M, a, c, S, aa, La, Lb, Lc, WE, wl, wx, uf, cs, wd; F r0, r1, r2, xi, th, rw[4], IT[128], top; u32 place[40];
  Terms right;   // lam_e for each entry of T.R
  F local;       // the local constants
  V Mu[4];       // sum_a du_a (x) La_(16 u + a), by the bits of the second factor

  Group(const Tables& T, const Stmt& x, const B& co) : T(T), x(x), co(co) {
    auto read = [&](size_t o, size_t n) { V w = pv::words(&co[o], n); for (F& y : w) y = phi(y); return w; };
    size_t o = 20480 + 16 * T.nv(); M = read(0, 640); M.push_back(ONE); a = read(10240, 640); c = read(20480, T.nv()); S = read(o + 80 + 2 * T.nO, 640);
    V r = read(o, 5); r0 = r[0], r1 = r[1], r2 = r[2], xi = r[3], th = r[4];
    for (u32 k = 0; k < T.nO; k++) aa.push_back(sy(num(co, o + 80 + 2 * k, 2)));
    memcpy(place, &co[T.n6()], 160);
    for (u32 q = 0; q < 40; q++) if (place[q] / 1024 < q || place[q] / 1024 > q + 24) NO("vderive");
    if (!coordinates(Xt(th, ONE, 128).data(), IT)) NO("vderive");
    top = Lin4(IT)(sb(th, 7));
    La = T.d0.at(r0); Lb = T.d1.at(r1); Lc = T.d2.at(r2);
    F A0[8], A1[32];
    for (u32 h = 0; h < T.be; h++) {
      F s0[8], s1[8];
      for (u32 i = 0; i < 64; i++) { u32 k = T.cl[64 * h + i] & 7; s0[k] += c[i]; s1[k] += c[i] * La[i]; }
      for (u32 k = 0; k < 8; k++) if (!s0[k].zero() || !s1[k].zero()) { A0[k] += c[192 + h] * s0[k]; F y = c[192 + h] * s1[k]; for (int s = 0; s < 4; s++) A1[4 * k + s] += y * Lc[4 * h + s]; }
      for (int s = 0; s < 4; s++) rw[s] += Lc[4 * h + s];
    }
    auto dk = [&](u32 q) { return c[224 + q / 16] * c[68 + q % 16]; };
    auto lw = [&](const Tables::Local& z) { return A1[4 * (z.q / 512) + z.s] * Lb[z.i] * dk(z.q); };
    for (auto& z : T.C) local += A0[z.first / 512] * dk(z.first) * dot(&c[64], z.second.data(), 4);
    WE.resize(28); wl.resize(T.lp.size()); wx.resize(T.xt.size()); uf.resize(T.K);
    for (auto& z : T.T) WE[z.to] += lw(z) * ZE[z.sh];
    for (auto& z : T.L) wl[z.to] += lw(z);
    V pr(T.pairs.size()), st(T.sets.size());
    for (size_t i = 0; i < pr.size(); i++) pr[i] = c[128 + T.pairs[i].first] * La[T.pairs[i].second];
    for (size_t i = 0; i < st.size(); i++) for (u32 k : T.sets[i]) st[i] += pr[k];
    for (auto& z : T.X) if (!z.byp || x.p() == 1) { Acc s; for (auto u : z.parts) s.add(c[480 + u.first], st[u.second]); wx[z.pat] += s.get() * (Lb[z.i] * Lc[z.row]); }
    F cl[64], y; for (int i = 0; i < 64; i++) cl[i] = c[i] * La[i];
    const Tables::Read* u = 0;   // entries in a run differ in their place a only
    for (auto& z : T.P) {
      if (!u || u->k / 64 != z.k / 64 || T.cl[u->k] != T.cl[z.k] || u->i != z.i || u->s != z.s || u->to != z.to || u->pl != z.pl)
        u = &z, y = c[192 + z.k / 64] * dk(512 * T.cl[z.k] + 16 * z.to + z.pl) * Lb[z.i] * Lc[4 * (z.k / 64) + z.s];
      uf[z.f] += y * cl[z.k % 64];
    }
    for (auto& z : T.R) right.push_back({z.e, c[128 + z.e % 64] * c[480 + z.e / 64]});
    for (u32 g : T.g) cs.push_back(Lb[g % 32] * Lc[g / 32]);
    F rs[3] = {r0, r1, r2}, sw[17] = {Lc[4 * T.be], xi};
    for (int k = 2; k < 17; k++) sw[k] = ((k - 2) % 5 ? sw[k - 1] : xi) * rs[(k - 2) / 5];
    wd.resize(2176); for (int i = 0; i < 2176; i++) wd[i] = sw[i / 128] * ZE[i % 128];
    for (int k = 0; k < 4; k++) { Mu[k].resize(128); byBits(&La[16 * k], DUa.data(), 16, Mu[k].data()); }
  }
  F y0() const { V pu = x.pubs(); Acc s; for (size_t i = 0; i < T.R.size(); i++) if (T.R[i].kind < 2) s.add(right[i].second, T.R[i].kind ? pu[T.R[i].idx] : T.R[i].k); return local + s.get(); }
  /// Psi is three geometric series: (first term, ratio, length).
  struct Series { F z, r; u32 n; };
  array<Series, 3> psi() const { return {{{Lb[0] * Lc[0], pow(r0, 5), 63}, {Lc[0] * La[0], pow(r1, 5), 31}, {La[0] * Lb[0], pow(r2, 5), T.m3() + 1}}}; }
  /// Words 0 .. 46, but for 33
  F raw(int k) const {
    if (k < 28) { char b[16] = {}; memcpy(b, &x.stub[60 * (k / 4) + 16 * (k % 4)], k % 4 == 3 ? 12 : 16); return F::at(b); }
    return k < 30 ? F::at(x.at(Stmt::A + 16 * (k - 28))) : k < 32 ? F::at(x.at(Stmt::NX + 16 * (k - 30))) : k < 34 ? F(x.p()) :
      k < 42 ? F::at(x.at(Stmt::NF + 16 * (k - 34))) : k < 44 ? F::at(x.at(Stmt::AP + 16 * (k - 42))) : F(x.g() >> (k - 44) & 1);
  }
  void words(const V& nu, V& w, V& w5) const;
};
/// G8_b for the coins c_64 .. c_67
inline V bitWeights(const F* c) { V g(512); for (int b = 0; b < 512; b++) g[b] = c[b / 16 % 4] * ZE[8 * (b % 16) + b / 64]; return g; }
/// The exponents of s^m
inline vector<u32> exponents(int m) { vector<u32> e; for (int i = 0; i <= m; i++) if ((i & m) == i) e.push_back(1 << i); return e; }

/// All words, one by one: w holds the kinds 2 and 4, w5 the kind 5.
inline void Group::words(const V& nu, V& w, V& w5) const {
  u32 N = 64 * T.NB; w.assign(T.PC() + 40 * N, ZERO); w5.assign(7648, ZERO);
  for (int k = 0; k < 47; k++) w[k] = raw(k);
  for (int q = 0; q < 40; q++) { for (int b = 0; b < 10; b++) w[47 + 10 * q + b] = F(place[q] >> b & 1); w[447 + 25 * q + place[q] / 1024 - q] = ONE; }
  w[33] = y0();
  for (size_t i = 0; i < T.R.size(); i++) if (T.R[i].kind > 1 && T.R[i].idx < 113) w[1447 + T.R[i].idx] += right[i].second;
  Xfill(r0, ONE, 316, &w[1560]); Xfill(r1, ONE, 156, &w[1876]); Xfill(r2, ONE, T.NP3(), &w[2032]);
  for (int i = 0; i < 112; i++) w[T.PW() + i] = WE[i / 4] * c[64 + i % 4];
  V AL(1664), G8 = bitWeights(&c[64]);
  for (size_t k = 0; k < T.lp.size(); k++) { Terms t; for (auto& z : T.lp[k]) z.terms(G8, t); for (auto& z : t) AL.at(z.first) += wl[k] * z.second; }
  for (size_t k = 0; k < T.xt.size(); k++) for (auto& z : T.xt[k]) AL.at(z.first) += wx[k] * z.second;
  F gp = dot(&c[64], T.pad.data(), 4), below = total(uf.data(), x.e()) * gp, all = total(uf.data(), T.K) * gp; Quad padOnly = T.pad + T.empty;
  for (u32 i = 0; i < T.TN; i++) {
    Acc s[4]; F v;
    for (u32 f = 0; f < x.e(); f++) if (i < x.hist->tops[f].size()) { v += uf[f]; for (int r = 0; r < 4; r++) s[r].add(uf[f], x.hist->tops[f][i][r]); }
    AL[64 + i] += i ? all : below;
    for (int r = 0; r < 4; r++) AL[64 + i] += c[64 + r] * (s[r].get() + v * padOnly[r]);
  }
  for (u32 i = 0; i < 1664; i++) w[T.PAL() + i] = AL[(i + 1600) % 1664];
  for (int i = 0; i < 192; i++) for (int s = 0; s < 4; s++) if (RC[12 + 3 * s + i / 64] >> i % 64 & 1) w[T.PRC() + i] += rw[s];
  Xfill(th, ONE, 1792, &w[T.PT()]); Xfill(th, xi, T.DL(), &w[T.PU()]);
  u32 k = 0; for (auto s : psi()) for (u32 i = 0; i < s.n && k < T.DL(); i++, s.z *= s.r) w[T.PS() + k++] = s.z;
  // The columns. sh holds the coefficients, on powers, of the polynomial with S on X_384 .. X_1023.
  V sh(1025), t(1025), X(7008), q(2048), vv(640), We(8 * T.NB); copy(S.begin(), S.end(), &sh[384]);
  for (int m = 0; m < 10; m++) { size_t h = 1 << m; auto e = exponents(m);
    for (size_t o = 0; o < 1024; o += 2 * h) { fill(t.begin(), t.begin() + 2 * h, ZERO); for (u32 i : e) for (size_t j = 0; j < h; j++) t[i + j] += sh[o + h + j];
      for (size_t j = 0; j < 2 * h; j++) sh[o + j] = t[j] + (j < h ? sh[o + j] : ZERO); } }
  vector<V> pw(8 * T.NB, a); for (size_t e = 1; e < pw.size(); e++) for (int j = 0; j < 640; j++) pw[e][j] = pw[e - 1][j] * a[j];
  for (int u = 0; u < 40; u++) {
    F y = WT[place[u]], im[128], ga[4], be[64], mq[128], Z[128], m; Xfill(y, ONE, 641, X.data());
    for (int i = 0; i < 128; i++) { im[i] = X[4 * i]; if (top.bit(i)) m += im[i]; }
    m += X[512]; Lin4 s(im); for (int b = 0; b < 128; b++) im[b] = s(IT[b]);
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (BT[i] >> j & 1) ga[i] += X[j];
    for (int i = 0; i < 64; i++) be[i] = DUa[i % 16] * ga[i / 16];
    for (int b = 0; b < 128; b++) { Acc z; for (int i = 0; i < 4; i++) z.add(ga[i], Mu[i][b]); mq[b] = z.get(); }
    shifted(mq, im, Z);
    q[0] = ZERO; for (int i = 0; i < 1023; i++) q[i + 1] = y * q[i] + sh[1023 - i];   // the form on powers; then on X_j
    for (int l = 9; l >= 0; l--) { size_t h = 1 << l; auto e = exponents(l);
      for (size_t o = 0; o < 641; o += 2 * h) { for (size_t j = 0; j < h; j++) { F z; for (u32 i : e) z += q[o + j + i]; t[j] = z; } copy(t.begin(), t.begin() + h, &q[o + h]); } }
    F den = dot(M.data(), X.data(), 641); if (den.zero()) NO("vderive");
    F mb = m * dot(M.data(), q.data(), 641) * inv(den);
    for (int j = 0; j < 640; j++) { Acc z; z.add(mb, X[j]); z.add(m, q[j]); vv[j] = z.get(); w5[7008 + j] += nu[u] * mb * X[j]; }
    We[1] = mb; for (size_t e = 2; e < We.size(); e++) We[e] = dot(pw[e].data(), vv.data(), 640);
    static Lin L, Zm; L.set(im); Zm.set(Z); F* W = &w[T.PC() + N * u];
    for (u32 j = 0; j < N; j++) {
      Acc z; z.add(We[j / 8], KA(j % 8));
      if (j < 64) for (int i = 16, v; i < 64; i++) if ((v = wideIndex(j, i)) >= 0) z.add(be[i], L(wd[v]));
      if (j >= 64 && j - 64 < T.nO) z.add(aa[j - 64], m);
      W[j] = z.get(); if (j == 8) W[j] += m;
      if (j >= 64 && j - 64 < cs.size()) W[j] += Zm(cs[j - 64]);
    }
    Xfill(y, nu[u], 7008, X.data()); for (int j = 0; j < 7008; j++) w5[j] += X[j];
  }
}
}
