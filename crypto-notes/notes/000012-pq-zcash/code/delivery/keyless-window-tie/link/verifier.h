// The link's verifier as constraints. Include after builder.h, node_verifier.h, f127.h; call gdsl_init() once.
//   LinkVerifier v(layout, format); v.run(digest, R);
// reads the proof. Afterwards r and value are the export, points the challenges that the wallet is given, and values what
// it must recompute from them (wallet_values). Checks 20 to 49 can be deleted in tests.
#pragma once
#include "f127_dsl.h"
#include "gkr_verifier.h"
#include "opening_verifier.h"
#include "layout.h"
struct LinkVerifier {
  Layout Y;
  Vf t;
  LV r, points, values;
  L value;
  LinkVerifier(const Layout &l, Fm &f) : Y(l), t(f) {}
  struct Claim { // a value at (p^(2^-j), fixed bits): coordinate at[b] of p, or -1, -2 for the bits 0, 1
    LV p;
    vector<int> at;
    int j;
    L v;
  };
  L given() { return values.push_back(in()), ap(values.back(), gMASK); }
  static vector<int> iota_(int o, int n) {
    vector<int> v;
    R(i, n) v.push_back(o + i);
    return v;
  }
  static vector<int> join(vector<vector<int>> a) {
    vector<int> v;
    for (auto &x : a) v.insert(v.end(), x.begin(), x.end());
    return v;
  }
  // opens a claim on omega(x, j) = B(x)^(2^j) at (p, s)
  void powers(vector<Claim> &c, const L &v, const LV &p, const LV &s, vector<int> at) {
    LV b = grcv(t, 127), e = geq(s);
    PV q;
    R(j, 128) q.push_back({e[j], gfr(b[j % 127], j)});
    gzero(32, q, v);
    R(j, 127) c.push_back({p, at, (int)j, b[j]});
  }
  // Lemma 3(e): all claims on one table become one, at y
  L merge(const vector<Claim> &c, LV &y) {
    LV w = geq(gchs(t, lg(c.size())), c.size()), val;
    for (auto &x : c) val.push_back(x.v);
    L v = gdot(w, val);
    y = grounds(t, v, c[0].at.size(), 0);
    L o = grcv(t, 1)[0];
    map<vector<int>, PV> gr;
    R(i, c.size()) {
      LV a, b;
      vector<int> k;
      R(n, y.size())
        if (c[i].at[n] >= 0) a.push_back(c[i].p[c[i].at[n]]), b.push_back(y[n]), k.push_back(0);
        else k.push_back(c[i].at[n]);
      gr[k].push_back({w[i], geq2(a, b, -c[i].j)});
    }
    PV s;
    for (auto &g : gr) {
      L x = 1;
      R(n, y.size())
        if (g.first[n]) x = gmul(x, y[n] + (g.first[n] == -1));
      s.push_back({x, gdot(g.second)});
    }
    gzero(33, {{gdot(s), o}}, v);
    return o;
  }
  L seven(const LV &p, int o) { return gmul(gmul(p[o], p[o + 1]), p[o + 2]); }
  void run(array<L, 2> digest, L rows) {
    int pn = Y.pn, a = Y.a, np = Y.s.np, K = Y.s.k, P = 1 << pn;
    sec = "link";
    t.pe = {digest[0], digest[1], rows, 0}; // the root then fills one half of a block
    Root c1 = open_root(t, 0, Y.rows1, 0);
    LV c = t.raw(G_PHI, 2 + a + Y.b);
    points = sub(c, 0, 2), r = sub(c, 2, a + Y.b);
    Root c2 = open_root(t, 1, 1, Y.row2);
    for (auto &x : gchs(t, 3, G_ZETA)) points.push_back(x);
    LV J = grcv(t, 6 * 2048), wl = grcv(t, 4);
    points.push_back(gch(t, G_XI));
    LV A, H;
    R(i, Y.ne) A.push_back(given());
    R(i, Y.groups) H.push_back(given());
    L ci = given();
    // the tops of the trees, and tests (i) and (ii)
    sec = "tops";
    LV P1 = grcv(t, P), P2 = grcv(t, P), T = grcv(t, 5 * P), X = grcv(t, 12), XR = X;
    R(v, np) {
      gzero(40, {{gmul(P1[v], P2[v]), gmul(T[v], T[4 * P + v])}}, 1);
      if (v % K) gzero(41, {{T[2 * P + v - 1], T[P + v]}}, 1);
      if (v % K == K - 1 || v == np - 1) CK(42, T[3 * P + v] + H[v / K]);
    }
    if (DEL == 43) XR = grcv(t, 12);
    R(i, 4) X.push_back(1), XR.push_back(DEL == 44 ? grcv(t, 1)[0] : gexp(wl[i]));
    R(i, 3 * P) T.push_back(DEL == 45 ? grcv(t, 1)[0] : i < 8 ? A[i] : i >= P && i - P < 1 << Y.jb ? A[8 + i - P] : L(1));
    vector<Claim> cl, cg, cy;
    LV p, pJ1, pJ2, pub[6];
    L v, be, om, vJ1, vJ2, vpub[6];
    sec = "powers";
    p = gchs(t, pn), v = gmle(P2, p);
    gdown(t, v, p, 21);
    pJ1 = sub(p, pn, 21), p.resize(pn);
    gleaf(t, v, pJ1, vJ1, om);
    powers(cl, om, cat(p, sub(pJ1, 0, 14)), sub(pJ1, 14, 7), join({iota_(pn, 11), iota_(0, pn), iota_(pn + 11, 3)}));
    p = gchs(t, pn + 3), v = gmle(T, p);
    gdown(t, v, p, 14);
    LV q = sub(p, pn, 17);
    p.resize(pn);
    gleaf(t, v, q, be, om);
    powers(cl, om, cat(p, sub(q, 0, 10)), sub(q, 10, 7), join({iota_(pn + 3, 7), iota_(pn, 3), {-1}, iota_(0, pn), {-2, -2, -2}}));
    { // the coefficients that the prover sent
      LV e = geq(sub(q, 3, 7), 12), f = geq(sub(q, 10, 7));
      PV s;
      R(l, 12) {
        PV d;
        R(j, 127) d.push_back({bit(wl[2 * (l / 3 % 2) + (l < 6)], j), f[(j + W_DIGIT[l % 3]) % 127]});
        s.push_back({e[l], dot(d)});
      }
      vpub[5] = gdot({{gmul(gmul(q[0] + 1, q[1] + 1), q[2] + 1), gdot(s)}}, be);
      pub[5] = cat(cat(cat(sub(q, 3, 7), sub(q, 0, 3)), cat({0}, sub(q, 10, 7))), {1, 1, 1});
    }
    sec = "limbs";
    v = gmul(merge(cl, p), ci);
    gdown(t, v, p, 14, 11, 6);
    LV pL = sub(p, 0, pn + 14);
    q = sub(p, pn + 14, 14);
    L vL;
    gleaf(t, v, q, vL, vpub[3]);
    pL = cat(pL, q), pub[3] = cat(q, {0, 0, 0, 0, 1, 0, 1});
    sec = "table";
    p = gchs(t, pn), v = gmle(P1, p);
    gdown(t, v, p, 18);
    q = sub(p, pn, 18), p.resize(pn);
    gleaf(t, v, q, vpub[0], om);
    pub[0] = cat(q, {0, 1, 0});
    int w = Y.nx - pn;
    powers(cg, om, cat(p, sub(q, 0, 11)), sub(q, 11, 7),
           Y.s.sparse ? join({iota_(pn, w), iota_(0, pn), iota_(pn + w, 11 - w)}) : join({iota_(pn, 11), iota_(0, pn)}));
    v = merge(cg, p);
    gdown(t, v, p, Y.nd + 3, Y.nx, 6);
    int fix = Y.s.sparse ? Y.nx : Y.nx + Y.nf;
    q = sub(p, fix, p.size() - fix), p.resize(fix);
    gleaf(t, v, q, be, om);
    sec = "code";
    LV u = sub(q, q.size() - 3, 3), z, pw_, yz, yi, ro;
    z = cat(sub(p, 0, Y.s.sparse ? 4 : 11), {u[2], u[1], u[0]});
    pw_ = Y.s.sparse ? sub(p, 4, Y.lp) : sub(p, 11, Y.lp);
    v = be + seven(u, 0);
    yz = grounds(t, v, Y.nz, 0);
    L ga = gch(t), o1, o2;
    v = gdot({{ga, om + 1}}, v);
    yi = grounds(t, v, a, 0);
    LV m = grcv(t, 2);
    LV late;
    if (Y.s.sparse) late = cat(cat(cat(sub(q, Y.nf, Y.nd), sub(q, 0, Y.nf)), yi), cat(z, yz));
    else {
      R(b, a) ro.push_back(q[a - 1 - b]);
      exact_forms(ro, yi, z, yz, geq(sub(p, 11 + Y.lp, Y.lj)), rows, o1, o2);
    }
    L vT = m[0] + yz.back(), fin = v;
    LV pT = cat(cat(sub(yz, 0, Y.nz - 1), pw_), yi), b8 = grcv(t, 8), e8 = geq(u);
    {
      PV s;
      R(k, 8) s.push_back({e8[k >> 2 | (k & 2) | (k & 1) << 2], gfr(b8[k], k)});
      gzero(34, s, m[1]);
      vector<int> at = iota_(0, 11);
      R(k, pn + 1) at.push_back(k < Y.jb ? 11 + k : -1);
      at.insert(at.end(), {-2, -1});
      R(k, 8) at.back() = k < 7 ? -1 : -2, cy.push_back({yi, at, (int)k, b8[k]});
    }
    sec = "xi";
    p = gchs(t, 4), v = gmle(X, p);
    gdown(t, v, p, 17);
    q = sub(p, 4, 17), p.resize(4);
    gleaf(t, v, q, vJ2, vpub[1]);
    pJ2 = cat(cat(sub(q, 10, 7), sub(q, 0, 10)), p), pub[1] = cat(cat(sub(q, 0, 10), {0}), cat(sub(q, 10, 7), {0, 0, 1}));
    p = gchs(t, 4), v = gmle(XR, p);
    gdown(t, v, p, 18);
    q = sub(p, 2, 20), p.resize(2);
    gleaf(t, v, q, vpub[2], om);
    pub[2] = cat(sub(q, 2, 18), {p[0], gmul(q[0], q[1]), 0});
    {
      vector<int> at = join({iota_(3, 11), iota_(0, 3)});
      R(k, pn - 3) at.push_back(-1);
      at.insert(at.end(), {-2, -1, -1});
      powers(cy, om, cat({p[1]}, sub(q, 0, 13)), sub(q, 13, 7), at);
    }
    sec = "queries";
    v = merge(cy, p);
    gdown(t, v, p, 8, 11, 6);
    q = sub(p, pn + 14, 8);
    gleaf(t, v, q, be, vpub[4]);
    L vY = be + seven(q, 5);
    LV pY = cat(cat({q[7], q[6], q[5], q[0], q[1], q[2], 0, 0, q[3], q[4]}, sub(p, 0, 11)), sub(p, 11, pn + 2));
    pub[4] = cat(cat({p[pn + 13]}, q), {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1});
    sec = "public";
    {
      LV g = geq(gchs(t, 3), 6);
      v = gdot(g, LV(vpub, vpub + 6));
      LV y = grounds(t, v, 21, 0);
      PV s;
      R(i, 6) s.push_back({g[i], geq2(pub[i], y)});
      gzero(35, {{gdot(s), given()}}, v);
      points = cat(cat(points, y), late);
      if (Y.s.sparse) o1 = given(), o2 = given();
      gzero(36, {{o2, m[0]}, {gmul(ga, o1), m[1] + 1}}, fin);
    }
    finish_(c1, c2, J, pL, vL, pT, vT, pY, vY, cat(sub(pJ1, 14, 7), sub(pJ1, 0, 14)), vJ1, pJ2, vJ2);
  }
  // Lemma 4(c): the weights of the exact code, and of the rows below R
  void exact_forms(const LV &ro, const LV &yi, const LV &z, const LV &yz, const LV &o, const L &rows, L &o1, L &o2) {
    int a = Y.a;
    LV e0, e1, f[2][2];
    L all = 1, lt;
    R(b, 15) {
      e1.push_back(b < a ? gmul(ro[b], yi[b]) : L());
      e0.push_back(b < a ? e1[b] + ro[b] + yi[b] + 1 : L(1));
      L zb = b < 14 ? z[b] : L(), x = gmul(zb, yz[b]);
      f[1][1].push_back(x), f[1][0].push_back(x + yz[b]), f[0][1].push_back(x + zb), f[0][0].push_back(x + zb + yz[b] + 1);
      if (b < a) { // lt = the sum over i < R in the bits up to b
        L k = bit(rows, b), lo = gmul(e0[b], lt), hi = gdot({{e0[b], all}, {e1[b], lt}});
        lt = dot({{k, lo + hi}}, lo);
        all = gmul(all, e0[b] + e1[b]);
      }
    }
    o1 = dot({{bit(rows, a), all + lt}}, lt);
    vector<array<L, 8>> M(15);
    R(b, 15) R(k, 8) M[b][k] = gmul(k & 4 ? e1[b] : e0[b], f[k >> 1 & 1][k & 1][b]);
    PV s;
    R(j, o.size()) {
      LV c{1};
      R(b, 15) {
        vector<PV> n(j + 1);
        R(k, c.size()) R(i, 2) R(x, 2) {
          int y = x + j * i + k;
          n[y / 2].push_back({c[k], M[b][4 * i + 2 * x + (y & 1)]});
        }
        c.clear();
        for (auto &x : n) c.push_back(gdot(x));
      }
      s.push_back({o[j], sum(&c[0], c.size())});
    }
    o2 = gdot(s);
  }
#include "verifier_end.h"
};
