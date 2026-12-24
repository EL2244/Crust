// top.h: the words of heads and tops, in the order in which their circuit files number them.
#pragma once
#include "front.h"
#include "merge_slot.h"
namespace pv {
/// d1, nx, the names of the notes, and a and a'
inline B headRecord(const Stmt& x) {
  return zf(x.stub.substr(0, 60), 64) + x.head.substr(Stmt::NX, 32) + zf(x.head.substr(Stmt::NF, 64 + 64 * x.p()), 128) + x.head.substr(Stmt::A, 32) + x.head.substr(Stmt::AP, 32);
}
struct Top {
  const MergeRecord& r; const MergeType& T; int cl, stratum, rB, rC, rD, rG, rE, rF, rH, rCol;
  /// The climb is laid out for 0, 2, 4 or 8 steps.
  static int form(const MergeRecord& r) { return r.depth < 1 ? 0 : r.depth < 3 ? 1 : r.depth < 5 ? 2 : 3; }
  explicit Top(const MergeRecord& r) : r(r), T(r.T), cl(form(r) == 3 ? 8 : 2 * form(r)) {
    int f = T.f; stratum = 4 * T.t * T.dep; rB = stratum + 4 * T.t + T.nr * (8 * cl + 4) + f; rC = rB + f; rD = rC + f; rG = rD + (T.one ? 0 : f);
    rE = rG + 1; rF = rE + 1; rH = rF + (T.one ? 0 : 3); rCol = rH + 1;
  }
  D32 digest() const {
    B s = B(1, T.id) + char(r.depth) + r.name, place(16, 0);
    for (int i = 0; i < 8; i++) if (T.w[i].B) s += r.root[i], memcpy(&place[2 * T.ri[i]], &r.place[i], 2);
    s = zf(s, 546) + place; for (u32 p : r.pos) s += le(p, 2);
    auto put = [&](const F* x, int n) { for (int i = 0; i < n; i++) { F y = phiInv(x[i]); s.append((char*)&y, 16); } };
    F one[11] = {r.y, r.a[0], r.a[1], r.a[2], r.a[3], r.r1, T.one ? r.nv : ZERO, r.r2, r.t, T.one ? ZERO : r.r3, r.th};
    put(one, 11); put(r.u13.data(), 13); s += B(48, 0); put(r.a1.data(), 64); put(r.uu.data(), 64); put(r.uh.data(), 64); put(r.ud.data(), 64);
    return call3(102, 3, tree(134, s), tree(150, r.seedBytes()), D32());
  }
  /// All words but those on the symbols of the columns.
  Words words(const V& nu) const {
    Words w; V &a = w[0], &l = w[1]; int f = T.f, ms = T.ms, N2 = T.N2, at[7], n = 0;
    for (int q = 0; q < T.t; q++) for (int d = 0; d < T.dep; d++) a.push_back(F(r.pos[q] >> d & 1));
    for (int i = 0; i < 8; i++) if (T.w[i].B) for (int e = 0; e < cl; e++) a.push_back(F(r.place[i] >> e & 1));
    for (int e = 0; e < cl; e++) a.push_back(F(e >= int(r.depth)));
    for (int e = 0; e <= cl; e++) a.push_back(F(e == int(r.depth)));
    for (int i = 0; i < 8; i++) if (T.w[i].B) for (int k = 0; k < 4; k++) a.push_back(F::at(&r.root[i][16 * k]));
    V pw{ONE}; for (int i = 1; i < 2 * ms; i++) pw.push_back(pw.back() * r.t);
    for (int i = 0; i <= ONE_GATE; i++) a.push_back(T.one ? pw[i] * r.a[0] : pw[i]);
    a.push_back(r.y);
    for (int i = 0; i < 7; i++) { at[i] = n; if (i != 1) n += T.w[i].L / 16; }
    int codes = max(T.ng, T.mu * NZ); l.resize(n + codes + NZ);
    auto add = [&](int o, F c, const F* x, int k) { for (int i = 0; i < k; i++) l[o + i] += c * x[i]; };
    for (int q = 0; q < T.t; q++) for (int k = 0; k < 4; k++) l[4 * (r.pos[q] >> T.dep) + k] = nu[stratum + 4 * q + k];
    V X1 = Xt(r.r1, ONE, 316), X2 = Xt(r.r2, ONE, N2); int v = T.one ? at[4] + 2 * ms - 1 : at[6], P = at[2] + 316 * f;
    for (int c = 0; c < f; c++) {
      add(at[2] + 316 * c, nu[rB + c], X1.data(), 316); add(at[3] + N2 * c, nu[rB + c], T.sumRows.data(), 256); add(at[3] + N2 * c, nu[rC + c], X2.data(), N2);
      l[at[4] + (2 * ms - 1) * c + ms - 1] += nu[rC + c]; add(at[4] + (2 * ms - 1) * c, nu[rD + c], pw.data(), 2 * ms - 1);
      if (!T.one) add(at[5], nu[rD + c] * r.a[c], Xt(WT[c], ONE, 13).data(), 13);
    }
    add(P, nu[rE], r.a1.data(), 64);
    F cu = nu[T.one ? rC : rG], cp = nu[T.one ? rC : rF + 2]; V Xth = Xt(r.th, nu[rH], NZ);
    for (int i = 0; i < WIDE; i++) l[v + i] += cu * r.U(i) + Xth[i];
    for (int e = 0; e < 25; e++) add(v + 64 * e, cp * r.u13[e / 2], &ZE[64 * (e & 1)], 64);
    l[v + 1620] += cp * r.u13[12] * ZE[64]; copy(Xth.begin(), Xth.end(), &l[n + codes]);
    if (T.one) add(P, nu[rB] * r.nv, r.LA.data(), 64);
    else {
      V X3 = Xt(r.r3, ONE, 13); int Q = at[3] + N2 * f, z = at[5] + 13;
      add(at[5], nu[rG], X3.data(), 13); add(Q, nu[rF], T.sumGroups.data(), T.NQ); add(P, nu[rF], r.LA.data(), 64);
      add(z, nu[rF + 1], T.sumSlots.data(), 7); add(Q, nu[rF + 1], X2.data(), T.NQ); add(z, nu[rF + 2], X3.data(), 7);
    }
    for (int q = 0; q < T.t; q++) { V X = Xt(WT[r.pos[q]], nu[rCol + q], codes); for (int k = 0; k < codes; k++) l[n + k] += X[k]; }
    return w;
  }
  /// The symbols of the columns under their words, when call i weighs em_i. A block is the input of its call plus the output of the call before.
  void columns(const V& nu, const V& em, Front& out) const {
    int cb = T.cb, rho = T.rho, extras = T.col.extras(), tail = min(64, 4 * T.NL - 64 * (cb - 1)); V S = r.seeds(), slot = r.slotWeights(), bits(64 * T.NG); F I[128];
    basisAt(r.th, I); Lin coord(I);
    for (int g = 0; g < T.NG; g++) { F b0, b1; int h; r.row(g, slot, b0, b1, h); for (int a = 0; a < 64; a++) bits[64 * g + a] = coord(r.LA[a] * b0 + ZE[64 * h + a] * b1); }
    for (int h = 0; h < 2; h++) {
      V sum[3] = {V(rho), V(rho), V(rho)}, o(68);   // over all blocks but the last; all; those with a further lane
      for (int b = h; b < cb; b++) {
        F e[32], C[128]; for (int q = 0; q < T.t; q++) e[q] = nu[rCol + q] * em[q * cb + b - h];
        V Om = sumAt(r.pos, e, T.t, max(rho, 128 * T.mu));
        for (int j = 0; j < rho; j++) { F x = Om[j] * S[b * rho + j]; sum[1][j] += x; if (b + 1 < cb) sum[0][j] += x; if (b < extras) sum[2][j] += x; }
        for (int p = 0; p < T.mu; p++) {
          phase(Om, T.mu, p, C); Lin4 map(C);
          for (int k = 0; k < 17; k++) {
            int L = k < 16 ? 16 * b + k : 16 * cb + b, g = L * T.mu + p;
            if (L >= T.NL || g >= T.NG) continue;
            for (int i = 0; i < 4; i++) { Acc s; for (int u = 0; u < 16; u++) s.add(DUt[u], map(bits[64 * g + 16 * i + u])); o[4 * k + i] += ZE[64] * s.get(); }
          }
        }
      }
      for (int z = 0; z < 68; z++) { F y = o[z] + dot(sum[z > 63 ? 2 : z < tail].data(), &S[(cb + z) * rho], rho); for (int i = 0; i < 16; i++) (h ? out.UF : out.UB)[16 * z + i] += y * ZE[i]; }
    }
  }
};
}
