// Step 8: change of field, ring switch, the values sent in the clear, and the opening. Part of LinkVerifier.
struct Part { // k eq(p, .) on the words from address o
  L k;
  LV p;
  long o;
};
void finish_(Root &c1, Root &c2, LV &J, LV pL, L vL, LV pT, L vT, LV pY, L vY, LV pJ1, L vJ1, LV pJ2, L vJ2) {
  sec = "field";
  int pn = Y.pn;
  LV g = gchs(t, 5), qu = t.rcv(Y.quotient());
  L v = gdot(g, {vL, vT, vY, vJ1, vJ2});
  LV th = pw(t.raw(G_THETA, 1)[0], 129), u;
  for (auto &x : qu) u.push_back(lift(x, th, 128));
  LV big = pw(th[128], u.size());
  v = dot({{dot(&big[0], &u[0], u.size()), th[127] + th[1] + 1}}, lift(v, th));
  for (LV *p : {&g, &pL, &pT, &pY, &pJ1, &pJ2})
    for (auto &x : *p) x = lift(x, th);
  // pL = (m 11, nu, kappa 3, i 11, u2, u1, u0)
  LV m = sub(pL, 0, 11), nu = sub(pL, 11, pn), ka = sub(pL, 11 + pn, 3), i_ = sub(pL, 14 + pn, 11), low[5];
  low[0] = {pL[pn + 27], pL[pn + 26], pL[pn + 25], m[0], m[1], m[2], m[3]};
  low[1] = sub(pT, 0, 7), low[2] = sub(pY, 0, 7), low[3] = sub(pJ1, 0, 7), low[4] = sub(pJ2, 0, 7);
  L k7 = g[0] * (ka[0] * ka[1] * ka[2] * (m[10] + 1));
  long o2 = (long)Y.row2 << Y.lk;
  vector<Part> parts[3] = {{{g[0], cat(cat(sub(m, 4, 7), i_), nu), -1},
                            {k7 * (m[9] + 1), cat(cat(sub(m, 4, 2), i_), nu), Y.oS},
                            {k7 * m[9], cat(cat(sub(m, 4, 3), i_), cat(nu, sub(m, 7, 2))), o2}},
                           {{g[1], sub(pT, 7, pT.size() - 7), Y.oT}},
                           {{g[2], sub(pY, 7, pY.size() - 7), o2}}};
  sec = "switch";
  LV s[5];
  PV a;
  R(h, 5) {
    s[h] = t.rcv(128);
    LV e = eql(&low[h][0], 7);
    R(c, 128) a.push_back({e[c], s[h][c]});
  }
  value = t.rcv(1)[0];
  CK(37, a, v);
  LV sg = t.raw(0, 10), ej = eql(&sg[0], 7), eh = eql(&sg[7], 3, 6), w[5], x;
  R(h, 5) {
    PV p;
    R(j, 128) {
      LV y;
      R(c, 128) y.push_back(sc(frob(s[h][c], j), (u128)1 << c));
      w[h].push_back(eh[h] * ej[j]);
      p.push_back({w[h][j], sum(&y[0], 128)});
    }
    x.push_back(dot(p));
  }
  L we = eh[5] * ej[0];
  sec = "clear";
  {
    LV y(14);
    L c = sum_rounds(t, x[3] + x[4], y, 14, 14, 0), al[2], j6;
    R(h, 2) {
      PV p;
      R(j, 128) {
        L z = frob(g[3 + h], j);
        R(b, 14) z = z * (frob((h ? pJ2 : pJ1)[7 + b], j) + y[b] + 1);
        p.push_back({w[3 + h][j], z});
      }
      al[h] = dot(p);
    }
    LV lo = eql(&y[0], 6), hi = eql(&y[6], 8), d;
    u32 rot = mid([](int i) { return i < 127 ? (u128)1 << (i + 5) % 127 : 0; });
    R(i, 7 * 32) {
      PV p;
      R(k, 64) p.push_back({lo[k], i < 192 ? J[64 * i + k] : ap(J[64 * i + k - 2048], rot)});
      d.push_back(dot(p));
    }
    L j5 = dot(&hi[0], &d[0], 192);
    j6 = dot(&hi[192], &d[192], 32);
    CK(38, {{al[0], j5 + j6}, {al[1], j5}}, c);
  }
  v = dot({{we, value}}, x[0] + x[1] + x[2]);
  open_verify(t, Y.open, {c1, c2}, v, [&](const LV &y) {
    sec = "weights";
    auto place = [&](long o, int n) { // the bits of the address above the first n
      L z = 1;
      for (int b = n; b < Y.vars; b++) z = z * (y[b] + !(o >> b & 1));
      return z;
    };
    PV all;
    L y7 = y[pn + 18] * y[pn + 19] * y[pn + 20];
    R(h, 3)
      for (auto &q : parts[h]) {
        int n = q.p.size();
        PV p;
        R(j, 128) {
          L z = frob(q.k, j);
          R(b, n) z = z * (frob(q.p[b], j) + y[b] + 1);
          if (q.o < 0) { // the packing digits, kappa < 7
            L e = (frob(ka[0], j) + y[n] + 1) * (frob(ka[1], j) + y[n + 1] + 1);
            z = z * dot({{e, frob(ka[2], j) + y[n + 2] + 1}, {frob(k3(ka), j), y7}});
          }
          p.push_back({w[h][j], z});
        }
        all.push_back({dot(p), q.o < 0 ? place(0, n + 3) : place(q.o, n)});
      }
    L z = we;
    R(b, r.size()) z = z * (r[b] + y[b] + 1);
    all.push_back({z, place(Y.oT, r.size())});
    return dot(all);
  });
}
L K3;
L k3(const LV &k) { return K3.empty() ? K3 = k[0] * k[1] * k[2] : K3; }
