// verifier.h: child verifier (front), on forms.h
#pragma once
#include "forms.h"
#include "relation.h"
#include "layers_verifier.h"
#include "commit_verifier.h"
#include <set>
static VF mats(VF a, size_t lim = 3) {
  for (auto &x : a)
    if (x.big_(lim)) x = mat(x);
  return a;
}
static VF tens(const VF &hi, const VF &lo, size_t n = 1 << 20) {
  VF o;
  for (auto &h : hi)
    for (auto &l : lo)
      if (o.size() < n) o.push_back(mul(h, l));
  return o;
}
// sum over terms of a product of slot values, factored by a fixed rule (common factors, product sets, then the slot with fewest cofactors)
enum { SL = 9 };
typedef std::array<int, SL> Tu;
typedef std::set<Tu> Ts;
struct Pl {
  struct N {
    int slot;
    vector<int> a, b;
  };
  vector<N> n;
  std::map<Ts, int> mm;
  vector<int> rt; // slot >= 0: sum of val(slot, a_i) (-1 = 1); else sum of node a_i x node b_i
  static Ts pj(const Ts &T, int m) {
    Ts o;
    for (Tu t : T) {
      for (int i = 0; i < SL; i++)
        if (!(m >> i & 1)) t[i] = -1;
      o.insert(t);
    }
    return o;
  }
  int mk(const Ts &T) {
    auto q = mm.find(T);
    if (q != mm.end()) return q->second;
    N o = {-1};
    int act = 0, var = 0, m = 0;
    for (int i = 0; i < SL; i++) {
      size_t k = pj(T, 1 << i).size();
      if (k > 1 || (*T.begin())[i] >= 0) act |= 1 << i;
      if (k > 1) var |= 1 << i;
    }
    if (!(act & act - 1)) {
      o.slot = act ? __builtin_ctz(act) : 0;
      for (auto &t : T) o.a.push_back(t[o.slot]);
    } else {
      if (!var) {
        int k = __builtin_popcount(act) / 2;
        for (int q = act; k--; q &= q - 1) m |= q & -q;
      } else if (act != var) m = var;
      else
        for (int q = var - 1 & var; q; q = q - 1 & var)
          if (pj(T, q).size() * pj(T, var ^ q).size() == T.size()) {
            m = q;
            break;
          }
      if (m) o.a = {mk(pj(T, m))}, o.b = {mk(pj(T, act ^ m))};
      else {
        std::map<Ts, Ts> best;
        for (int i = 0; i < SL; i++)
          if (var >> i & 1) {
            std::map<int, Ts> c;
            for (Tu t : T) {
              int k = t[i];
              t[i] = -1;
              c[k].insert(t);
            }
            std::map<Ts, Ts> g;
            for (auto &x : c) {
              Tu t;
              t.fill(-1);
              t[i] = x.first;
              g[x.second].insert(t);
            }
            if (best.empty() || g.size() < best.size()) best = g;
          }
        for (auto &x : best) o.a.push_back(mk(x.second)), o.b.push_back(mk(x.first));
      }
    }
    n.push_back(o);
    return mm[T] = n.size() - 1;
  }
} plan;
struct Ev {
  std::function<F(int, int)> val;
  std::map<int, F> mm;
  void parts(int k, VF &a, VF &b) {
    auto &o = plan.n[k];
    if (o.slot >= 0) {
      F s;
      for (int i : o.a) s += i < 0 ? F(1) : val(o.slot, i);
      a.push_back(s);
      b.push_back(F(1));
    } else
      for (size_t i = 0; i < o.a.size(); i++) a.push_back(ev(o.a[i])), b.push_back(ev(o.b[i]));
  }
  F ev(int k) {
    auto q = mm.find(k);
    if (q != mm.end()) return q->second;
    VF a, b;
    parts(k, a, b);
    F y = a.size() == 1 ? mul(a[0], b[0]) : dot(a, b);
    if (y.big_(12)) y = mat(y);
    return mm[k] = y;
  }
  F ev(const Ts &T) { return ev(plan.mk(T)); }
  void parts(const Ts &T, VF &a, VF &b) { parts(plan.mk(T), a, b); }
};
static void child_verify(VT &t, const Fmt &f, const Shape &sh, VF sw) {
  int LR = f.LR, LJ = f.LJ, o = LR + LJ, n = o + 8;
  const E Y(0, 1);
  static vector<Te> TE = terms();
  Pcv pc(f, sh);
  sw.push_back(hintk(rd()));
  t.absorb(sw);
  F p = pc.commit(t, sw[NST]);
  VF r(n + 6), x(n + 6), ir(o), q(o);
  r[0] = p;
  ir[0] = finv(p);
  q[0] = finv(p + F(1));
  for (int b = 1; b <= n; b++) r[b] = mul(r[b - 1], r[b - 1]);
  for (int b = 1; b < o; b++) ir[b] = mul(ir[b - 1], ir[b - 1]), q[b] = mul(q[b - 1], q[b - 1]);
  F th[3] = {F(1), r[n], mul(r[n], r[n])}, v;
  for (int b = 0; b < 6; b++) r[n + b] = F(rzc(b));
  for (int j = 0; j < MR; j++) v += sc(sw[11 + 6 * j], E(1 << j));
  for (int b = 0; b < 8; b++) v = mul(v, r[o + b] + F(!(47 >> b & 1)));
  for (int b = 0; b < o; b++) x[b] = rnd(t, v, r[b], 2);
  for (int b = 0; b < 6; b++) x[n + b] = rnd(t, v, r[n + b], 2);
  for (int b = o; b < n; b++) x[b] = rnd(t, v, r[b], 2);
  VF m;
  F c1 = t.recv(m, 2), c2 = mul(c1, c1), ct[2] = {c1, c2}, h = x[n - 1];
  VF el = mats(eqf(&x[o], 2)), et = mats(eqf(&x[o + 2], 2)), La = tens(et, el), Q = mats(eqf(&x[o + 4], 3));
  auto kv = [&](int ka, u64 c) { return sc(th[ka / 3], E(c * (ka % 3 == 0), c * (ka % 3 == 1), c * (ka % 3 == 2))); };
  {
    std::map<int, std::array<F, 3>> g;
    for (auto &e : TE)
      if (e.w < 0) g[16 * e.q + e.lam][e.ka / 3] += sc(e.w == -1 ? F(1) : sw[-2 - e.w], kv(e.ka % 3, e.co).v);
    VF a[8][3], b[8], y;
    for (auto &z : g) {
      b[z.first / 16].push_back(La[z.first % 16]);
      for (int j = 0; j < 3; j++) a[z.first / 16][j].push_back(z.second[j]);
    }
    for (int k = 0; k < 8; k++) y.push_back(dot({th[1], th[2]}, {dot(a[k][1], b[k]), dot(a[k][2], b[k])}, dot(a[k][0], b[k])));
    v = dot({m[0], c2}, {m[1] + c1, mul(h + F(1), dot(Q, y), m[1])}, v);
  }
  F rf[3];
  {
    F P(1), e(1);
    VF a, b;
    for (int j = 0; j < o; j++) {
      F u = mul(x[j], ir[j]), w = mul(x[j] + F(1), q[j]);
      a.push_back(P);
      b.push_back(u + x[j]);
      if (j + 1 < o) P = mul(P, w + x[j] + F(1));
      e = mul(e, u + w);
    }
    rf[1] = dot(a, b);
    rf[2] = e;
  }
  VF wl(25), rI(o + 4);
  wl[0] = mul(mul(c2, h + F(1)), x[o + 6] + F(1) + Q[4]);
  wl[1] = sc(wl[0], Y);
  wl[2] = sc(wl[1], Y);
  wl[3] = mul(wl[0], th[1]);
  rI[0] = x[o];
  rI[1] = x[o + 1];
  rI[LR + 2] = x[o + 2];
  rI[LR + 3] = x[o + 3];
  for (int b = 0; b < o; b++) rI[b < 4 ? 2 + b : b < 4 + LJ ? LR + b : 2 + b - LJ] = x[b];
  LF_ lf = lav(t, rI, wl, v);
  VF pt(15);
  for (int b = 14; b >= 0; b--) {
    VF h;
    F y = pt[b] = t.recv(h, 2);
    v = mul(y, mul(y, h[1], v + h[1]), h[0]);
  }
  auto sq = [&](int b, int k) { return mats(eqf(&pt[b], k)); };
  VF zl = sq(0, 3), z2 = sq(3, 2), zh = tens(sq(5, 1), z2), ll = sq(6, 2), lh = sq(8, 2), S = tens(sq(12, 3), sq(10, 2), NSL),
     El = tens(eqf(&rI[LR + 2], 2), eqf(&rI[0], 2)), lw(25);
  F xl;
  for (int i = 0; i < 8; i++) xl += sc(zl[i], E(1ull << i));
  xl = mat(xl);
  vector<std::pair<int, u64>> kc;
  Ev ev;
  ev.val = [&](int s, int i) -> F {
    switch (s) {
    case 0:
      return i < 2 ? ct[i] : rf[i - 2];
    case 1:
      return Q[i];
    case 2:
      return i < 16 ? La[i] : El[i - 16];
    case 3:
      return kv(kc[i].first, kc[i].second);
    case 4:
      return S[i];
    case 5:
      return lh[i];
    case 6:
      return ll[i];
    case 7:
      return i < 8 ? zl[i] : xl;
    }
    if (i < 8) return zh[i];
    F y;
    for (int j = 0; j < 8; j++)
      if (i >> j & 1) y += sc(zh[j], E(1ull << 8 * j));
    return y;
  };
  for (int l = 0; l < 21; l++) {
    Ts T;
    for (int a = 0; a < NC; a++) {
      int k = in_src(a, l);
      if (k >= 0) T.insert({-1, -1, 16 + a, -1, k / 16, k / 4 % 4, k % 4, -1, -1});
    }
    lw[l] = ev.ev(T);
  }
  F om = tab(lf, lw, zl, zh);
  {
    std::map<int, Ts> fam[2];
    for (auto &e : TE)
      if (e.w >= 0) {
        std::pair<int, u64> k = {e.ka, e.co};
        int i = std::find(kc.begin(), kc.end(), k) - kc.begin();
        if (i == kc.size()) kc.push_back(k);
        int wd = !e.vw && e.j == 255;
        if (e.rf && e.t < 2 || !fam[wd][e.fam]
                                    .insert({e.t < 2 ? e.t
                                             : e.rf  ? 2 + e.rf
                                                     : -1,
                                             e.q, e.lam, i, e.w / 16, e.w / 4 % 4, e.w % 4,
                                             wd     ? -1
                                             : e.vw ? e.j % 8
                                                    : 8,
                                             wd     ? -1
                                             : e.vw ? e.j / 8
                                                    : 256 + e.j})
                                    .second)
          abort();
      }
    VF a, b, c, d;
    for (auto &z : fam[1]) ev.parts(z.second, a, b);
    for (auto &z : fam[0]) ev.parts(z.second, c, d);
    c.push_back(dot(a, b));
    d.push_back(mul(xl, ev.val(8, 511)));
    om = mul(h + F(1), dot(c, d), om);
  }
  // bit rows: pi = g1 + 2 k + 4 t + 16 rho, half = g0; source word wS + pi likewise
  {
    const int X = XA + 3;
    VF a8 = mats(eqf(&x[n], 3)), a4 = mats(eqf(&x[n + 3], 2));
    F u0 = x[n + 5], u1 = x[o], k = x[o + 1], p0 = pt[5], p1 = pt[6], pk = pt[7], one(1), L0[8], L1[8], H[4], aq = c1 + one, ap = c2 + one;
    for (int j = 0; j < 8; j++) L0[j] = dot(&a8[0], &zl[j], 8 - j), L1[j] = dot(&a8[8 - j], &zl[0], j);
    for (int j = 0; j < 4; j++) H[j] = dot(a4, {z2[j], z2[j + 1 & 3], z2[j + 2 & 3], z2[j + 3 & 3]});
    F e0 = mul(a8[0], a4[0]), top = mul(mul(e0, zl[7]), z2[3]), c0 = mul(L0[0], H[0]), cS = dot({L0[7], L1[7]}, {H[3], H[0]}, top), cq[32],
      M0[8], M1[8], M2[8], ae = mul(aq, e0);
    for (int j = 0; j < 8; j++) M0[j] = mul(aq, L0[j]), M1[j] = mul(aq, L1[j]), M2[j] = mul(ae, zl[j]);
    for (int j = 0; j < 32; j++) {
      int i = j + 31 & 31;
      cq[j] =
          dot({L0[j % 8], L1[j % 8], M0[i % 8], M1[i % 8], M2[i % 8]}, {H[j / 8], H[j / 8 + 1 & 3], H[i / 8], H[i / 8 + 1 & 3], z2[i / 8]});
    } // cq(o) = sum_z (e(z) + (1+c1) e(z+1)) p(z+o)
    F w0 = mul(u0, p0), s1 = u1 + p1, cg[4], kk = mul(k, pk);
    cg[0] = mul(one + u0 + p0, one + s1);
    cg[2] = cg[0] + one + u0 + p0;
    cg[1] = mul(s1, u0 + p0, w0 + p0);
    cg[3] = cg[1] + u0 + p0;
    F T1[8], T0[8];
    for (int j = 0; j < 8; j++) T1[j] = dot(&Q[j], &S[X], 7 - j), T0[j] = mul(Q[7], S[X + 7 - j], T1[j]); // cg(d) = sum_g e(g) p(g+d)
    const int be[5] = {0, 12, 19, 31, 38}, ga[5] = {0, 16, 24, 40, 48};
    F ch[2], i0 = mul(S[X - 1], lh[2]);
    for (int d = 0; d < 2; d++) {
      VF a, b;
      for (int t = 0; t < 4; t++) {
        F *T = t ? T1 : T0;
        VF y, z;
        for (int s = 0; s < 5; s++) {
          VF i, j;
          int s_ = s % 4;
          for (int D = 0; D < 8 - !!t; D++)
            if (s == 4 || D || s < t + d)
              i.push_back(s == 4 ? Q[D] : T[D]), j.push_back(cq[(d ? 48 * D + ga[t + 1] - ga[s_] : 38 * D + be[t] - be[s_]) + 64 & 31]);
          y.push_back(dot(i, j));
          z.push_back(s == 4 ? i0 : lh[s]);
        }
        int e = t / 2, m = d ? 3 : 1;
        a.push_back(et[t]);
        b.push_back(
            dot({cg[m * e & 3], cg[m * (e - 1) & 3]}, {dot({y[0], y[1], y[4]}, {z[0], z[1], z[4]}), dot({y[2], y[3]}, {z[2], z[3]})}));
      }
      ch[d] = dot(a, b);
    }
    F ek_ = one + k + pk, g0 = mul(cg[0], ek_), q7 = mul(Q[7], S[X + 7]), lo = dot({et[0], et[1]}, {lh[0], lh[1]}),
      hi = dot({et[2], et[3]}, {lh[2], lh[3]}), ss = mul(g0, dot({T1[0], q7}, {lo + hi, lo})), Tm = dot(&Q[0], &S[X - 1], 7);
    VF a = {mul(g0, T1[0]), dot({ek_ + kk, kk}, {cg[0], cg[2]})},
       b = {dot({et[1], et[3]}, {lh[0], lh[2]}), dot({mul(T1[0], et[2]), mul(Tm, et[0])}, {lh[1], lh[3]})};
    auto v0 = ev.val;
    ev.val = [&](int s, int i) -> F { return s == 0 && i > 4 ? u0 + F(i == 5) : s == 8 && i / 2 == 4 ? p0 + F(i == 8) : v0(s, i); };
    auto we = [&](int i) { return ev.ev(Ts{{5 + i % 2, i / 32, i / 2 % 16, -1, -1, -1, -1, -1, -1}}); };
    auto wp = [&](int i) {
      int w = AX + i / 2;
      return ev.ev(Ts{{-1, -1, -1, -1, w / 16, w / 4 % 4, w % 4, -1, 8 + i % 2}});
    };
    F fw[2];
    for (int j = 0; j < 7; j++) {
      F e = we(8 * blake.mt[j] + blake.mg[j]), f = we(232 + j);
      a.insert(a.end(), {e + f, e});
      b.insert(b.end(), {wp(blake.a[232 + j].p), wp(H0 + 232 + j)});
      fw[j % 2] += f;
    }
    F pp = dot(a, b), ww = dot({fw[0], fw[1]}, {wp(blake.a[232].q), wp(blake.a[233].q)});
    F eh = one + u0 + p0, e2 = mul(one + s1, ek_), ZE = mul(mul(c0, eh), e2),
      ZS = dot({mul(e2, eh), top}, {cS, dot({e2, dot(&el[1], &ll[0], 3)}, {u0 + w0, p0 + w0})}),
      bw = dot({mul(q7, hi), mul(mul(Q[7], S[XA]), ZE)},
               {mul(c1 + c2, ZS, ZE), dot({c1, ap}, {dot({et[2], et[3]}, {lh[1], lh[0]}), dot({et[2], et[3]}, {lh[0], lh[2]})})});
    om = mul(h, dot({pk + kk, k + kk, c0, cS, cq[0]}, {ch[0], ch[1], ss + pp, dot({aq + c2, ap}, {ss, pp}), ww}, bw), om);
  }
  u64 a = rd(), b = rd();
  F w = hint(E(a, b, rd()));
  azm(om, w, v, "end");
  VF pq;
  for (int j = 0; j < 10; j++) pq.push_back(pt[j]);
  for (int j = 0; j < LJ; j++) pq.push_back(rI[LR + 4 + j]);
  for (int j = 10; j < 15; j++) pq.push_back(pt[j]);
  for (int j = 0; j < LR; j++) pq.push_back(rI[2 + j]);
  pc.open(t, pq, w);
}
