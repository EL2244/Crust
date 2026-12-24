// statement.h: statement words (vars 3..10): name, anchor, g, val (2 each; g, val, items in K[Z]/(Z^2+Z+X^121)).
// Streams: one a slot, then the node's
static u32 inbit(Prog &p, int fam) {
  u32 b = p.in(NS);
  p.chk(Qf().m(b, b).l(b), fam);
  return b;
}
static u32 acall(Prog &p, u32 tag, vector<u32> a) {
  a.resize(10, NO);
  return p.call(a.data(), tag, 2, -1);
}
static void slot(Prog &p, int c, u32 &X) {
  p.v0[c] = p.nv;
  p.c0[c] = p.calls.size();
  p.o0[c] = p.ops.size();
  int b = 1 + 5 * c;
  p.sec = b;
  u32 u = p.cvar(12);
  X = p.cvar(12);
  p.unit[b] = u;
  p.pp[c] = u + 11;
  p.sec = 0;
  p.defx(u, Qf().l(0));
  p.defx(u + 1, Qf().l(1));
  p.defx(u + 2, Qf().l(2));
  Qf m;
  for (int k = 0; k < 4; k++) {
    u32 f = p.unit[b + 1 + k] = u + 3 + k;
    p.op({IN, 0, f, 0, 0, NS});
    Qf q;
    q.l(f);
    for (int e = 0; e <= k; e++) q.m(f, u + 3 + e);
    p.chk(q, F_FLAG);
    p.op({FREE, 0, p.mk[c][k] = u + 7 + k, 0, 0, 1});
    m.m(f, u + 7 + k);
  }
  p.put(DEF, F_MASK, u + 11, m);
  p.sec = b + 1;
  p.cv[c] = p.nv;
  {
    EV a(p, c, 0, u + 1);
    a.emit();
    const int o[8] = {2, 3, 0, 1, 4, 5, 6, 7};
    for (int i = 0; i < 8; i++) p.defx(X + i, Qf().l(a.x[o[i]]));
  }
  KB k{p, c, 0, X};
  p.sec++;
  k.V();
  p.sec++;
  k.S();
  p.sec++;
  k.reads();
  p.sec = 0;
}
static void mknode(Prog &p) {
  const int C_ = P.NC;
  u32 X[NS], ch[NS][6], *fl[NS];
  for (int c = 0; c < NS; c++) fl[c] = p.unit + 2 + 5 * c, slot(p, c, X[c]);
  p.v0[NS] = p.nv;
  p.c0[NS] = p.calls.size();
  p.o0[NS] = p.ops.size();
  vector<u32> bit, it, dg(2 * NS);
  Fm lf[NS];
  // lift: the own anchor opened to its span; a slot keeps the anchor or climbs to the span
  u32 aw[7];
  for (auto &v : aw) v = p.in(NS);
  u32 an = acall(p, H_anchor, {aw[0], NO, aw[1], aw[2], aw[3], aw[4], aw[5], aw[6]});
  for (int c = 0; c < NS; c++) {
    for (int i = 0; i < 6; i++) ch[c][i] = p.mu(X[c] + 2 + i, fl[c][0]);
    dg[2 * c] = ch[c][0];
    dg[2 * c + 1] = ch[c][1];
    lf[c] = fv(fl[c][1]) + fv(fl[c][2]) + fv(fl[c][3]);
    for (int i = 0; i < 10; i++) dg.push_back(p.mu(X[c] + 2 + i, lf[c]));
    u32 l = inbit(p, F_LIFT), d = X[c];
    for (int h = 0; h < P.ad; h++) {
      u32 o[5];
      Qf z;
      z.l(0);
      for (int i = 1; i < 5; i++) {
        o[i] = p.in(NS);
        Qf q;
        q.l(o[i]);
        for (int e = 1; e <= i; e++) q.m(o[i], o[e]);
        p.chk(q, F_LIFT);
        z.l(o[i]);
      }
      o[0] = p.def(z);
      u32 v = p.var(10), x[10];
      p.op({PLACE, 0, v, NS, 0, p.lst({d, d + 1, o[0], o[1], o[2], o[3], o[4]})});
      for (int k = 0; k < 2; k++) {
        Qf f;
        f.l(d + k);
        for (int i = 0; i < 5; i++) f.m(v + 2 * i + k, o[i]);
        p.chk(f, F_LIFT);
      }
      for (int j = 0; j < 10; j++) x[j] = v + j;
      d = p.call(x, TA_ANN + h, 2, -1);
    }
    u32 n = p.def(Qf().m(fc(1) + fv(l), fv(fl[c][0]) + fv(fl[c][1])));
    for (int k = 0; k < 2; k++)
      p.chk(Qf().m(d + k, l).m(aw[5 + k], l), F_LIFT), p.chk(Qf().m(an + k, l).m(5 + k, l), F_LIFT),
          p.chk(Qf().m(X[c] + k, n).m(5 + k, n), F_LIFT);
  }
  // one run of cells opens all names; mark c ends the list of slot c
  Qf nm[NS][2], vl[NS][2];
  u32 pr[NS], &Qp = pr[NS - 1], y = NO;
  for (auto &e : pr) e = NO;
  Fm ac[2] = {fc(1), {}};
  auto mul2 = [&](const Fm &b0, const Fm &b1) {
    Fm c1 = b1;
    for (auto &e : c1) e.second = mul(e.second, (K)1 << 121);
    u32 u = p.def(Qf().m(b0, ac[0]).m(c1, ac[1])), w = p.def(Qf().m(b1, ac[0]).m(b0 + b1, ac[1]));
    ac[0] = fv(u);
    ac[1] = fv(w);
  };
  auto mark = [&](u32 &pre) {
    u32 r = p.in(NS);
    Qf q;
    q.m(r, r).l(r);
    if (pre != NO) q.m(r, pre);
    p.chk(q, F_SEL);
    pre = pre == NO ? r : p.def(Qf().l(pre).l(r));
    return r;
  };
  for (int i = 0; i <= C_; i++) {
    u32 r[NS], si[2] = {NO, NO};
    for (int c = 0; c < NS; c++) r[c] = mark(pr[c]);
    for (int c = 1; c < NS; c++) p.chk(Qf().l(r[c]).m(r[c], pr[c - 1]), F_SEL);
    if (i)
      for (int k = 0; k < 2; k++) {
        si[k] = y + k;
        for (int c = 0; c < NS; c++) {
          nm[c][k].m(si[k], r[c]);
          if (c < NS - 1)
            si[k] = p.def(Qf().l(si[k]).m(si[k], r[c]));
          else if (JN && i < C_) // idle cells are all alike
            si[k] = p.def(Qf().l(si[k]).m(si[k], Qp));
        }
      }
    for (int k = 0; k < 2; k++)
      for (int c = 0; c < NS; c++) {
        vl[c][k].m(ac[k], fv(r[c]));
        if (i && c < NS - 1) ac[k] = fv(p.def(Qf().m(ac[k], fc(1) + fv(r[c])).l(r[c], !k)));
      }
    if (i == C_) break;
    u32 g[2], x[10];
    for (int k = 0; k < 2; k++) {
      Qf q;
      q.l(ch[0][2 + k]);
      for (int c = 1; c < NS; c++) q.m(ch[c - 1][2 + k], pr[c - 1]).m(ch[c][2 + k], pr[c - 1]);
      g[k] = p.def(q);
    }
    for (int j = 0; j < 8; j++) it.push_back(x[j] = p.in(NS));
    x[8] = si[0];
    x[9] = si[1];
    for (int k = 0; k < 4; k++) {
      mul2(fv(g[0]) + fv(x[2 * k]), fv(g[1]) + fv(x[2 * k + 1]));
      u32 b = p.in(NS);
      p.chk(Qf().m(b, b).l(b).m(b, Qp), F_SEL);
      bit.push_back(b);
    }
    y = p.call(x, TA_LIST, 2, JN ? -6 : -1);
  }
  for (u32 e : pr) p.chk(Qf().l(e).l(0), F_SEL);
  for (int c = 0; c < NS; c++)
    for (int k = 0; k < 2; k++)
      p.chk(nm[c][k].l(ch[c][k]), F_NAME), p.chk(vl[c][k].l(ch[c][4 + k]).l(0, !k).l(fl[c][0], !k), F_VAL);
  // bits: mk items made a slot, 3 zero pads, 5-mk items used a slot (an item used is 0 or has its bit set)
  const int mk = 2 - JN, us = 3 + JN, u0 = mk * NS + 3;
  for (int i = 0; i < u0 + us * NS; i++) {
    u32 b = inbit(p, F_SEL);
    bit.push_back(b);
    for (int k = 0; k < 2; k++) {
      u32 w = i < mk * NS ? dg[2 * NS + 10 * (i / mk) + 2 * (i % mk) + k]
              : i < u0    ? NO
                          : dg[2 * NS + 10 * ((i - u0) / us) + 2 * (mk + (i - u0) % us) + k];
      it.push_back(w);
      if (i >= u0) p.chk(Qf().l(w).m(w, b), F_SEL);
    }
  }
  int nb = bit.size();
  for (int w = 0; 128 * w < nb; w++) {
    Qf q;
    for (int i = 0; i < 128 && 128 * w + i < nb; i++) q.l(bit[128 * w + i], BAS[i]);
    dg.push_back(p.def(q, F_REC));
  }
  while (dg.size() % 8 > 5) dg.push_back(NO);
  for (int i = 0; i < 3; i++) dg.push_back(p.fre(1));
  if (NS > 2) std::swap_ranges(&dg[4], &dg[8], &dg[8]); // two names a call
  y = NO;
  for (size_t i = 0; i < dg.size(); i += 8) {
    vector<u32> x(dg.begin() + i, dg.begin() + std::min(dg.size(), i + 8));
    x.resize(8, NO);
    if (i) x.push_back(y), x.push_back(y + 1);
    y = acall(p, TA_DIG + i / 8, x);
  }
  y = acall(p, TA_COIN, {3, 4, y, y + 1});
  p.op({STMT, 0, 0, 0, 0, y});
  for (int k = 0; k < 2; k++) p.chk(Qf().l(y + k).l(7 + k), F_NAME);
  Fm sv[2];
  ac[0] = fc(1);
  ac[1] = {};
  for (int i = 0; i < nb; i++) {
    if (i == nb - us * NS) sv[0] = ac[0], sv[1] = ac[1], ac[0] = fv(9), ac[1] = fv(10);
    u32 w[2];
    for (int k = 0; k < 2; k++) {
      Qf q;
      q.m(7 + k, bit[i]).l(bit[i], !k).l(0, !k);
      if (it[2 * i + k] != NO) q.m(it[2 * i + k], bit[i]);
      w[k] = p.def(q);
    }
    mul2(fv(w[0]), fv(w[1]));
  }
  for (int k = 0; k < 2; k++) p.chk(Qf().l(ac[k]).l(sv[k]), F_VAL);
  for (auto &v : p.Zt[NS]) v = p.fre(1);
  for (int i = 0; i < P.NT; i++) p.T[2 * NS][i] = p.fre(1);
  p.ub = p.fre(1);
  u32 z = p.fre(0), u = p.fre(1);
  p.chk(Qf().m(z, z).m(u, z), F_MASK);
  u32 x[10];
  for (auto &v : x) v = p.fre(0);
  p.call(x, TA_DUM, 8, -3);
  if (JN) {
    for (auto &v : x) v = p.fre(0);
    p.call(x, TA_LIST, 2, -5);
  }
}
