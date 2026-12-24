// approval.h: the record of an approval proof and its public words (Appr.lean, acOf in Coin.lean).
#pragma once
#include "group.h"
namespace pv {
struct ApprovalTable {
  u32 n, nw; vector<vector<Pair>> forms; vector<u32> cl, mu; V hm;   // a form lists (variable, coefficient)
  vector<Lin> fi; F CC, Y1, Y41, AL[16], GA[16], IF[16][128]; Lagrange d67{67};
  ApprovalTable(const B& b, const B& matrix) : fi(16) {
    auto w = [&](size_t i) { return u32(num(b, 4 * i, 4)); };
    n = min(w(7), 4096u); nw = min(w(8), 4096u); size_t p = 10; forms.resize(n + 448);
    for (auto& f : forms) for (u32 m = w(p++); m--; p++) f.push_back({w(p) / 256, w(p) % 256});
    for (int i = 0; i < 28; i++) cl.push_back(w(p + i)), mu.push_back(w(p + 28 + i));
    hm = words(matrix.data(), 9); for (F& x : hm) x = phi(x);
    for (int j = 0; j < 16; j++) { fi[j] = frobMap(128 - j); for (int i = 0; i < 128; i++) IF[j][i] = fi[j](monomial(i)); }
    CC = inv(sy(0x21)); Y1 = ZE[8]; Y41 = ZE[64] * inv(Y1);
    F la[8]; auto r = [](int v, int k) { return (v << k | v >> (8 - k)) & 255; };
    for (int j = 0; j < 8; j++) for (int v = 0; v < 256; v++) la[j] += sy(r(v, 1) ^ r(v, 3) ^ r(v, 6)) * frob(inv(sy(v)), j);
    for (int j = 0; j < 16; j++) {
      F c = frob(CC, j % 8); AL[j] = fi[j](c * (frob(la[(j + 1) % 8], 7) + Y1 * sq(la[(j + 7) % 8]))); GA[j] = fi[j](c * Y1 * la[j % 8]);
    }
  }
};
/// Derive for an approval proof: 1,454 bytes of coins; last gets the last link.
inline B approvalCoins(const B& aty, const Stmt& x, B* last = 0) {
  B link(32, 0), d, ac(1454, 0); size_t at = 0; static const int len[3] = {416, 816, 222};
  for (int i = 0; i < 3; i++) {
    d += x.approval.substr(60 * i, 60);
    GB q(4, "q a", aty + x.head.substr(Stmt::TXID, 32) + link + le(i + 1, 4) + le(x.g(), 28) + d); u8 a[64]; q.blk(0, a);
    link.assign((char*)a + 32, 32); answer(q, 1, len[i], (u8*)&ac[at]); at += len[i]; d += B(4, 0);
  }
  if (last) *last = link;
  return ac;
}
inline int conjugateOf(int q) { return q < 2 ? 8 * q : (q - 2) % 16; }
/// Refines Lagrange weights on every 32nd point to weights on all points, at x.
inline V refine(F x, V v) {
  for (int k = 4; k >= 0; k--) {
    F s = sb(x, k); V o(2 * v.size());
    for (size_t j = 0; j < v.size(); j++) { o[2 * j + 1] = v[j] * (s + WT[2 * j]); o[2 * j] = v[j] + o[2 * j + 1]; }
    v.swap(o);
  }
  return v;
}
struct Approval {
  const ApprovalTable& T; V th, La, gv, qw, qn, gw, Zg[37], head, rho, de; u32 J[37];
  F ep(int q) const { return th[4 + q]; }
  Approval(const ApprovalTable& T, const Stmt& x, const B& ac) : T(T), La(2144), gv(T.nw + 1), qw(268), qn(148), gw(604), head(16), rho(28), de(136) {
    th = words(&ac[416], 51); for (F& y : th) y = phi(y);
    u32 arr[64]; for (u32 i = 0; i < 64; i++) arr[i] = i;
    for (u32 i = 0; i < 37; i++) { swap(arr[i], arr[i + (num(ac, 1232 + 6 * i, 4) * (64 - i) >> 32)]); J[i] = 16 * arr[i] + (ac[1236 + 6 * i] & 15); }
    sort(J, J + 37);
    F r[4], Z[4]; V Nr[4];
    for (int s = 0; s < 4; s++) {
      F u = phi(F::at(&ac[352 + 16 * s])), t = trB(u); r[s] = u + sy((phiInv(t + frob(t, 16)).lo() ^ (s + 1)) % 8) * T.Y41;
      F y = sb(r[s], 5); Z[s] = ONE; for (int b = 0; b < 67; b++) Z[s] *= y + WT[b];
      V l = T.d67.at(y); for (F& z : l) z *= th[s];
      l = refine(r[s], l); for (int i = 0; i < 2144; i++) La[i] += l[i];
      F p = sq(Z[s]); for (int i = 0; i < 7; i++, p *= r[s]) rho[7 * s + i] = p;
      for (int i = 0; i < 34; i++) de[34 * s + i] = ep(i) * T.fi[conjugateOf(i)](th[s]);
      V us = T.d67.at(y + WT[128]); F k = Z[s] * de[34 * s + 18]; for (int i = 0; i < 67; i++) qw[4 * i + s] = us[i] * k;
      Nr[s] = Xt(r[s], ONE, 32);
    }
    F k[16], i1[128], i2[128];
    for (int j = 0; j < 16; j++) k[j] = ep(2 + j) * T.AL[j] + ep(18 + j) * T.GA[j];
    F c[4] = {T.CC * ep(0), T.CC * ep(1), T.CC * ep(25), T.CC * ep(33)}; static const int at[4] = {0, 8, 7, 15};
    for (int i = 0; i < 128; i++) { Acc a, b; for (int j = 0; j < 16; j++) a.add(k[j], T.IF[j][i]); for (int j = 0; j < 4; j++) b.add(c[j], T.IF[at[j]][i]); i1[i] = a.get(); i2[i] = b.get(); }
    static Lin m1, m2; m1.set(i1); m2.set(i2);
    // Terms are gathered by coefficient: 1, 2, 3 go to tables that are scaled once, and others are multiplied as they come.
    V g2(gv.size()), g3(gv.size());
    auto addForm = [&](const vector<Pair>& f, F y) { for (auto t : f) if (t.second == 1) gv[t.first] += y; else if (t.second == 2) g2[t.first] += y; else if (t.second == 3) g3[t.first] += y; else gv[t.first] += y * sy(t.second); };
    for (u32 u = 0; u < T.n; u++) { gv[u] += m1(La[u]); addForm(T.forms[u], m2(La[u])); }
    for (u32 i = 0; i < 28; i++) {
      F y; for (int s = 0; s < 4; s++) y += th[s] * rho[7 * s + T.cl[i]];
      y *= T.CC; if (T.mu[i] != NOL) y *= T.hm.at(T.mu[i]);
      for (int p = 0; p < 16; p++) { F v = y * ZE[8 * p]; addForm(T.forms[T.n + 16 * i + p], ep(18) * v + ep(26) * T.fi[8](v)); }
    }
    F two = sy(2), three = sy(3);
    for (size_t i = 0; i < gv.size(); i++) { Acc a; a.add(g2[i], two); a.add(g3[i], three); gv[i] += a.get(); }
    for (int q = 0; q < 37; q++) { Zg[q] = refine(WT[J[q] + 32], {ONE}); for (int s = 0; s < 4; s++) qn[4 * q + s] = dot(Zg[q].data(), Nr[s].data(), 32); }
    F Ga[184], ka[8], s8[176];
    for (int i = 0; i < 176; i++) Ga[i] = sy(num(ac, 2 * i, 2));
    for (int i = 0; i < 8; i++) ka[i] = KA(i);
    for (int i = 0; i < 176; i++) s8[i] = dot(Ga + i, ka, 8);
    for (int i = 0; i < 604; i++) gw[i] = i % 4 < 3 ? s8[8 * (i % 4) + i / 4] : dot(Ga + 24 + i / 4, ka, 2);
    for (int i = 0; i < 3; i++) memcpy((void*)&head[4 * i], &x.approval[60 * i], 60);
    memcpy((void*)&head[12], x.at(Stmt::TXID), 32); head[14] = F(u64(x.g()) << 36); head[15] = T.Y1 * gv[T.nw];
  }
  /// Entry 32 r + i of the weights on the first 68 rows
  F w(int i) const { return i < 1088 ? (T.Y1 + sy(0x21)) * gv[2 * i] + gv[2 * i + 1] : ep((i - 1088) / 32) * T.fi[conjugateOf((i - 1088) / 32)](La[2112 + i % 32]); }
  /// All words; nu_j weighs the approval's row j.
  void words(const F* nu, V& a2, V& a5) const {
    a2 = head; a2.resize(1404); a5.assign(11520, ZERO); V wv(2176), X(128);
    copy(rho.begin(), rho.end(), &a2[1200]); copy(de.begin(), de.end(), &a2[1228]);
    for (int i = 0; i < 2176; i++) wv[i] = w(i);
    for (int q = 0; q < 37; q++) {
      for (int b = 0; b < 4; b++) a2[16 + 4 * q + b] = F(J[q] >> b & 1);
      if (J[q] / 16 - q < 28) a2[164 + 28 * q + J[q] / 16 - q] = ONE;
      a2[1364 + q] = WT[(J[q] + 32) / 32];
      for (int r = 0; r < 151; r++) {
        F y = r < 68 ? dot(&wv[32 * r], Zg[q].data(), 32) : r < 135 ? dot(&qw[4 * (r - 68)], &qn[4 * q], 4) : ZERO;
        a5[256 * q + r] = nu[5 * q + 4] * y + dot(nu + 5 * q, &gw[4 * r], 4);
      }
      Xfill(WT[J[q] + 32], ONE, 101, X.data());
      for (int e = 0; e < 5; e++) for (int r = 0; r < 101; r++) a5[256 * (40 + e) + r] += nu[5 * q + e] * X[r];
    }
  }
 private:
  static V words(const void* p, size_t n) { return pv::words(p, n); }
};
}
