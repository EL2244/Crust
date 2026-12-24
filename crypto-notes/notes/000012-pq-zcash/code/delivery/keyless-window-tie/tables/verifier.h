// The verifier of Protocol S as constraints. Checks 40 to 42 can be deleted in tests.
#pragma once
static void tables_verify(Vf &t, const TLayout &y, const LV &root, const vector<LV> &pt, const LV &val) {
  int m = y.lo + 7;
  sec = "S";
  t.pe = root;
  for (auto &p : pt) t.pe.insert(t.pe.end(), p.begin(), p.end());
  t.pe.insert(t.pe.end(), val.begin(), val.end());
  LV tau = t.raw(0, 4), s(VB), r;
  L v = sum_rounds(t, dot(&eql(&tau[0], 4)[0], &val[0], NT), s, VB, VB, 0);
  LV g = t.rcv(2);
  CK(40, {{g[0], g[1]}}, v);
  L lam = t.raw(0, 1)[0];
  v = dot({{lam, g[1]}}, g[0]);
  R(k, 4) { // down the product tree
    LV q(m + k);
    R(i, m + k) {
      int b = y.order(k, i);
      g = t.rcv(2);
      L x = q[b] = t.raw(0, 1)[0];
      v = k ? dot({{r[b], g[0] + g[1]}, {x, g[0]}, {frob(x, 1), g[1]}}, v) : quad(v, &g[0], x);
    }
    g = t.rcv(2);
    CK(41, {{g[0], g[1]}}, v);
    L z = t.raw(0, 1)[0];
    v = dot({{z, g[0] + g[1]}}, g[0]);
    q.insert(q.begin(), z);
    r = q;
  }
  LV q(16); // the bit in the slot (9), then the part (7)
  v = sum_rounds(t, v, q, 16, 16, 0);
  LV u = t.rcv(128), eb_ = eql(&r[4 + y.lo], 7), eq_ = eql(&q[9], 7), ej = eql(&r[0], 4), eh = eql(&q[4], 4);
  L basis = q[8] * (q[7] + 1) * ej[15];
  R(b, 7) basis = basis * (sc(q[b], fr(2, b) ^ 1) + 1);
  PV w;
  R(k, 2 * NPT) {
    PV p, a;
    R(b, PARTS) if (y.type(b) == k) p.push_back({eb_[b], eq_[b]});
    LV h(pt[k / 2].begin() + (k & 1 ? XB : 0), pt[k / 2].begin() + (k & 1 ? PB_ : XB));
    if (!(k & 1)) h.insert(h.end(), tau.begin(), tau.end());
    h.insert(h.end(), s.begin(), s.end());
    h.resize(60);
    R(j, 15) a.push_back({ej[j] * eh[j], (h[4 * j] + q[0] + 1) * (h[4 * j + 1] + q[1] + 1) * ((h[4 * j + 2] + q[2] + 1) * (h[4 * j + 3] + q[3] + 1))});
    w.push_back({dot(p), dot({{dot(a), q[8] + 1}, {basis, k & 1 ? lam : L(1)}})});
  }
  CK(42, {{dot(w), dot(&eql(&q[0], 7)[0], &u[0], 128)}}, v);
  LV p1(&r[4], &r[4 + y.lo]), sg = t.raw(0, 7), es = eql(&sg[0], 7);
  p1.insert(p1.end(), &q[9], &q[0] + 16), p1.insert(p1.end(), &q[7], &q[9]);
  PV p;
  R(i, 128) {
    LV x;
    R(k, 128) x.push_back(sc(u[k], fr((u128)1 << k, i)));
    p.push_back({es[i], frob(cm(sum(&x[0], 128)), 128 - i)});
  }
  OpenShape os = y.open();
  open_verify(t, os, {{0, 3 << os.mu[0] - 2, 0, root}}, dot(p), [&](const LV &z) {
    sec = "S";
    PV a;
    R(i, 128) {
      L x = 1;
      R(b, y.vars()) x = x * (frob(p1[b], 128 - i) + z[b] + 1);
      a.push_back({es[i], x});
    }
    return dot(a);
  });
}
// A verifier of a step that takes the values of program tables on trust (circuits U and W). number maps proof-node's
// table numbers to places in val; the program's own table is at place own_.
struct Trusting : Vf {
  map<int, int> number;
  int own_;
  LV val;
  Trusting(Fm &f, map<int, int> n, int o, LV v) : Vf(f), number(n), own_(o), val(v) {}
  L look(int i, TV tv) { int t = f.P[0]->clm[i].tab; return t < TP ? tv(t) : val[number.at(t)]; }
  L own(int) { return val[own_]; }
};
