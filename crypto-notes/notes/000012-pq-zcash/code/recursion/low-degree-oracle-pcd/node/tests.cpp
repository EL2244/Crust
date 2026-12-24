// tests.cpp: proof trees from wire bytes, negative tests with controls, extractor.  tests mode layers threads [arg];
// GPATH picks the path (gate.h)
#include <array>
#include <string>
#include "extractor.h"
static std::string fs(u32 f) {
  std::string s;
  for (int i = 1; i <= F_GAP; i++)
    if (f >> i & 1) s += std::string(s.size() ? "+" : "") + FN[i];
  return f ? s : "accept";
}
static Obj wire(const Obj &o) {
  FILE *f = tmpfile();
  u32 h[3] = {(u32)o.pf.size(), (u32)o.list.size(), (u32)o.h};
  fwrite(h, 4, 3, f);
  fwrite(o.pf.data(), 16, h[0], f);
  fwrite(o.list.data(), 16, h[1], f);
  rewind(f);
  Obj r;
  if (fread(h, 4, 3, f) != 3) DIE("io");
  r.pf.resize(h[0]);
  r.list.resize(h[1]);
  r.h = h[2];
  if (fread(r.pf.data(), 16, h[0], f) != h[0] || fread(r.list.data(), 16, h[1], f) != h[1]) DIE("io");
  fclose(f);
  return r;
}
static int np, nok;
static Obj ok(const Obj &o) {
  Obj r = wire(o);
  np++;
  nok += !acc(r);
  return r;
}
static int opof(int t, int fam, int sec, int k = 0, int from = 0) {
  for (int i = from; i < (int)PN.ops.size(); i++) {
    auto &o = PN.ops[i];
    if (o.t == t && (fam < 0 || o.fam == fam) && o.sec == sec && !k--) return i;
  }
  DIE("op");
}
static int callop(u32 tag, int k) {
  for (int i = 0; i < (int)PN.ops.size(); i++) {
    auto &o = PN.ops[i];
    if (o.t == CALL && PN.calls[o.x].tag == tag && !k--) return i;
  }
  DIE("call");
}
// "false rows" counts violated constraints. The prover recounts them only for a forced proof (FORCE), so other lines
// repeat the last count.
static int pass, tot;
static void expect(const char *n, u32 got, u32 want) {
  bool g = got == want;
  pass += g;
  tot++;
  printf("%s %-58s %s (witness: %s, false rows %u)\n", g ? "ok  " : "FAIL", n, fs(got).c_str(), fs(LASTF).c_str(),
         LASTB);
  fflush(stdout);
}
static Cheat FORCE(bool patch = 0) {
  Cheat c;
  c.force = 1;
  c.patch = patch;
  return c;
}
#define B(f) (1u << f)
// each cheat returns an object that breaks family f only; var (0, 4, 15) is the round left unground, and in other
// families picks a case
static Obj cheat(int f, int var, const Obj &a, const Obj &b) {
  Cheat c = FORCE();
  Step s(a, b, 6), u(a, {}, 5);
  Obj t;
  K f0 = rk(), f1 = rk();
  Note n0 = NT_[0], n2 = NT_[2], n3 = NT_[3];
  auto up = [&] { return Step(t, b, 6).run(c); };
  auto V = [&](const Note &n, u64 x = 0) { return Tx({n}, AC_[0].avk, 100, 10, 5, x); };
  switch (f) {
  case F_GR: {
    Cheat d;
    d.nogrind = var;
    do t = u.run(d);
    while (!P.del && !verify(t.pf));
    return up();
  }
  case F_TOP:
    t = a;
    t.pf[t.pf.size() - 40] ^= 1;
    return up();
  case F_FIN:
    u.extra = {f0, f1};
    t = u.run(FORCE(1));
    return up();
  case F_EXP:
    SWAPT = 1;
    t = u.run();
    SWAPT = 0;
    c.swap = 1;
    return up();
  case F_MUX: {
    Cheat d;
    d.det = 1;
    s.run(d);
    VK v = LASTV;
    int o1 = opof(PLACE, -1, 2, 0), o2 = opof(PLACE, -1, 2, 1);
    c.hook = [=](int n, K *w) {
      if (n == o1) {
        int k = w[PN.aux[PN.ops[n].x + 2]] ? 2 : 0;
        w[PN.ops[n].v + k] ^= 1;
      }
      if (n == o2) memcpy(w + PN.ops[n].v, &v[PN.ops[n].v], 160);
    };
    return s.go(c);
  }
  case F_BOOL:
  case F_REC: {
    int o = opof(BITS, -1, 2, 2 + SB);
    c.hook = [=](int n, K *w) {
      if (n == o) {
        w[PN.ops[n].v + 121] ^= 1;
        if (f == F_BOOL) w[PN.ops[n].v + 120] ^= mul(BAS[121], inv(BAS[120]));
      }
    };
    return s.run(c);
  }
  case F_PAD: {
    int o = opof(DEF, F_PAD, 0);
    c.hook = [=](int n, K *w) {
      if (n == o) w[PN.ops[n].v] = f0;
    };
    return Step(b, {}, b.h).run(c);
  }
  case F_COPY: {
    Step e(fund(2), {}, 2);
    int o = callop(H_V + 2, 0);
    c.hook = [&](int n, K *w) {
      if (n == o - 1) w[PN.ops[n].v] = f0;
      if (n == o) e.s[0].mk[0] = {w[PN.ops[n].v], w[PN.ops[n].v + 1]};
    };
    c.force = 0;
    e.run(c);
    c.force = 1;
    return e.run(c);
  }
  case F_LIFT: {
    Ledger k = LG;
    LG.add(77, rd2());
    LG.an.clear();
    LG.rt.clear();
    LG.sp.clear();
    LG.snap.clear();
    LG.blocks(4);
    t = mkleaf(1, 2);
    LG = k;
    return up();
  }
  case F_NAME: {
    K x[8];
    verify(a.pf, x);
    t = a;
    K fi = inv(f0);
    for (int k = 0; k < 2; k++)
      t.list[k] = x[4 + k] ^ mul(f0, x[4 + k] ^ t.list[k]),
      t.list[2 + k] = x[4 + k] ^ mul(fi, x[4 + k] ^ t.list[2 + k]);
    return up();
  }
  case F_VAL:
    if (var == 4) {
      u.build();
      VK tr = u.out;
      u.out[0] = f0;
      sortl(u.out);
      Cheat d;
      d.vlist = &tr;
      t = u.go(d);
      if (verify(t.pf) || acc(t) != (P.del ? 0 : B(F_VAL))) DIE("val");
      return up();
    }
    if (var) {
      n2.lo = 0;
      return Step(V(n2).V, b, 6).run(c);
    }
    s.extra = {f0, f1};
    return s.run(c);
  case F_SEL:
    if (var) {
      n2.lo = 0;
      Slot v = V(n2).V;
      v.us[0] = Z2;
      return Step(v, b, 6).run(c);
    } else {
      s.extra = {f0, f1};
      s.build();
      size_t e = s.w.size() - 6 * NS - 3 - 12;
      s.w[e] = f0;
      s.w[e + 1] = f1;
      s.w[e + 8] = 1;
      return s.go(c);
    }
  case F_SUM:
    return Step(V(n0, 1).V, b, 6).run(c);
  case F_V: {
    if (var == 15) {
      Slot v = fund(5);
      Step e(v, b, 6);
      int o = callop(H_V + 2, 0);
      K fl = w2b(v.w[7]);
      e.s[0].w[7] = nw(fl ^ 1);
      c.hook = [&](int n, K *w) {
        if (n == o) e.s[0].mk[0] = {w[PN.ops[n].v], w[PN.ops[n].v + 1]};
      };
      c.force = 0;
      e.run(c);
      c.force = 1;
      return e.run(c);
    }
    if (var) return Step(Tx({n0}, AC_[0].avk, 100, 3000, 5).V, b, 6).run(c);
    Ledger k = LG;
    n0.mint(AC_[0].avk, 9999, n0.i + 64);
    LG.snap[5] = LG.t;
    Slot v = V(n0).V;
    LG = k;
    return Step(v, b, 6).run(c);
  }
  case F_READ:
    if (var) {
      Slot r = reads(n2);
      t = Step(r, {}, 5).run();
      return Step(V(n2).V, t, 6).run(c);
    }
    return Step(V(n2).V, b, 6).run(c);
  case F_GAP:
    return Step(reads(n3), b, 6).run(c);
  case F_OH: {
    Slot r = reads(n2);
    int o = opof(INB, -1, 5, 4 + P.hd - 3);
    c.hook = [=](int n, K *w) {
      if (n == o) w[PN.ops[n].v] = w[PN.ops[n].v + 1] = 1;
    };
    return Step(r, b, 6).run(c);
  }
  case F_SIG: {
    if (var == 4) {
      Tx x({NT_[4]}, AC_[1].avk, 100, 10, 5);
      return Step(x.S(AC_[1], 1, 0, 0), x.S(AC_[1], 1, 1, 1), 5).run(c);
    }
    Tx x = V(n0);
    Acct e = var ? AC_[1] : AC_[0];
    if (var) {
      Tx y({NT_[4]}, e.avk, 100, 10, 5);
      e.t = 1;
      Slot g = y.S(e, 0, 0, 0);
      g.w[0] = nw(2);
      return Step(g, b, 6).run(c);
    }
    e.k[0].sd = rd2();
    return Step(x.S(e, 0, 0, 0), b, 6).run(c);
  }
  case F_ROUTE: {
    Slot g = V(n0).S(AC_[0], 0, 0, 0);
    size_t i = g.w.size() - 2 * SH[0] - 4 * SD - 3 * JN;
    g.w[i] ^= 1;
    return Step(g, b, 6).run(c);
  }
  }
  DIE("cheat");
}
int main(int c, char **v) {
  int mode = atoi(v[1]);
  P.nl = atoi(v[2]);
  int th = atoi(v[3]), d = c > 4 ? atoi(v[4]) : 8;
  setup(th, getenv("GPATH") ? atoi(getenv("GPATH")) : 0);
  shape();
  world(30, 25, 60, mode == 5 ? 2 << d : 0);
  if (mode == 1 || mode == 5) {
    vector<Obj> l;
    vector<Body> bs;
    for (int i = 0; i < 1 << d; i++)
      if (mode == 1)
        l.push_back(ok(mkleaf(i % 7, 7 + i % 5)));
      else {
        Note a = XN[2 * i], b = XN[2 * i + 1];
        int h = 7 + i % 5; // real payments: two notes spent, signed; every 8th has an old note
        if (b.i >> PB == (u64)LG.x) {
          Tx t({a, b}, AC_[0].avk, 100 + i, 10, h);
          bs.push_back(t.b);
          l.push_back(ok(two(t.V, t.J(t.S(AC_[0], 0, 0, 0)), h).run()));
        } else {
          Slot r = reads(b);
          Tx t({a, b}, AC_[0].avk, 100 + i, 10, h);
          bs.push_back(t.b);
          if (SB > 1) {
            l.push_back(ok(Step({r, {}, t.S(AC_[0], 0, 0, 0), t.J(t.V)}, h).run()));
            continue;
          }
          Obj v = ok(Step(t.V, r, h).run());
          l.push_back(ok(Step(v, t.J(t.S(AC_[0], 0, 0, 0)), h).run()));
        }
      }
    for (int h = 1; h <= d; h++) {
      vector<Obj> u;
      if (l.size() < 2) break;
      for (size_t i = 0; i < l.size(); i += NS)
        u.push_back(ok(
            Step(vector<Slot>(&l[i], &l[0] + std::min(l.size(), i + NS)), 12 + h + (int)(i / NS % 2) * (h < d)).run()));
      l = u;
      printf("level %d: %zu nodes, %zu items, %d of %d accepted\n", h, l.size(), l[0].list.size() / 2, nok, np);
      fflush(stdout);
    }
    if (mode == 5) {
      Cheat e;
      e.term = 1;
      auto w = packT(Step(l[0], {}, 41).run(e).pf);
      u32 f = check(bs, l[0].pf, l[0].h), g = check(bs, unpackT(w), 41, 1);
      bs[1].fee++;
      printf("validator from %zu bodies: %s; terminal form %zu B: %s; one fee changed: %s\n", bs.size(), fs(f).c_str(),
             w.size(), fs(g).c_str(), fs(check(bs, unpackT(w), 41, 1)).c_str());
    }
    Step s(l[0], {}, 40);
    s.keep = [](int i) { return i % 5 != 2; };
    Obj o = ok(s.run());
    Step r = two(o, {}, 40);
    Obj o2 = ok(r.run());
    std::set<K> w(o.pf.begin(), o.pf.end());
    int sh = 0;
    for (K x : o2.pf) sh += (x >> 64) && w.count(x);
    printf("cut to %zu items, re-released (shared words %d: name, anchor, equal nonces); %d of %d accepted\n",
           o.list.size() / 2, sh, nok, np);
  }
  if (mode == 2) {
    Obj a = ok(mkleaf(0, 0));
    for (int h = 1; h <= d; h++) {
      Step s(a, {}, h);
      Obj b;
      const char *k;
      if (h % 4 == 1)
        s.s[1] = fund(h), k = "child+V";
      else if (h % 4 == 2) {
        Tx t({NT_[0], NT_[1]}, AC_[0].avk, h, 10, h - 1);
        b = ok(Step(t.S(AC_[0], 0, 0, 0), t.V, h - 1).run());
        s.s[1] = b;
        k = "merge with a payment";
      } else if (h % 4 == 3)
        s.keep = [](int i) { return i != 1; }, k = "cut";
      else
        s.s[1] = a, k = "overlap";
      Obj n = ok(s.run());
      a = n;
      printf("depth %d %s: %zu items, groups %u, %d of %d accepted\n", h, k, a.list.size() / 2, LASTG, nok, np);
      fflush(stdout);
    }
  }
  if (mode == 3) {
    Obj a = merge(mkleaf(1, 2), mkleaf(2, 3), 4), b = mkleaf(3, 3);
    expect("honest", acc(merge(a, b, 6)), 0);
    {
      int n = 0, r = 0;
      for (size_t i = 0; i < a.pf.size(); i += d) {
        Obj t = a;
        t.pf[i] ^= (K)1 << r64() % 128;
        n++;
        r += acc(t) != 0;
      }
      printf("%s flips rejected %d of %d\n", r == n ? "ok  " : "FAIL", r, n);
      pass += r == n;
      tot++;
      Obj t = a;
      t.pf.push_back(0);
      expect("longer proof", acc(t), B(F_LEN));
      t = a;
      t.list[1] ^= 1;
      expect("other list", acc(t), B(F_NAME) | B(F_VAL));
      t = a;
      t.h = 5;
      expect("other anchor", acc(t), B(F_LIFT));
      Step s(a, a, 6);
      s.rep = 1;
      t = s.run();
      expect("repeated items: proof true, list refused", acc(t) | verify(t.pf), B(F_LEN));
    }
    {
      Cheat d;
      d.det = 1;
      Obj x = merge(a, b, 6, d);
      VK w = LASTW;
      Obj y = merge(a, b, 6, d);
      expect("stuck coins, same inputs: the same proof", x.pf != y.pf, 0);
      d.term = 1;
      merge(a, b, 6, d);
      int e = 0;
      for (int u = 0; u < 1280; u++) e += w[P.plane(NS, u / 10, u % 10)] == LASTW[P.plane(NS, u / 10, u % 10)];
      expect("stuck coins, other form: no mask word shared", e, 0);
      d.term = 0;
      Step s(a, b, 6);
      s.key[1] ^= 1;
      s.run(d);
      e = 0;
      for (int u = 0; u < 1280; u++) e += w[P.plane(NS, u / 10, u % 10)] == LASTW[P.plane(NS, u / 10, u % 10)];
      expect("stuck coins, other key: no mask word shared", e, 0);
      s.key = Z2;
      expect("honest: merge without a key", acc(s.run()), 0);
      Step z(a, fund(6), 6);
      z.key = Z2;
      expect("V without a key: the prover refuses", z.run().pf.size(), 0);
    }
    for (int st = 0; st < 8; st++) {
      Cheat e = FORCE();
      e.arr = [=](int s, K *x) {
        if (s == st) x[3] ^= 1;
      };
      char n[64];
      sprintf(n, "changed message, stage %d (trees 0-3, Z, T, D2, alpha)", st);
      expect(n, acc(merge(a, b, 6, e)), B(F_FIN));
    }
    {
      Cheat e;
      e.badpos = 1;
      Obj t = merge(a, b, 6, e);
      expect("position out of range", acc(t) & B(F_EXP), B(F_EXP));
    }
    for (int del = 0; del < 2; del++) { // false gate and false accumulator carried up three levels
      P.del = del ? B(F_AF) : 0;
      compile();
      Obj x = mkleaf(1, 2), y = mkleaf(2, 2);
      Step s(fund(1), {}, 2);
      s.build();
      K f0 = rk(), f1 = rk();
      s.out = {f0, f1};
      int o = callop(H_V + 2, 0);
      Cheat e = FORCE();
      e.hook = [=](int n, K *w) {
        if (n == o) w[PN.ops[n].v] = f0, w[PN.ops[n].v + 1] = f1;
      };
      expect(del ? "control: false gate, no patch, query deleted" : "false gate (forged item)", acc(s.go(e)), B(F_FIN));
      e.patch = 1;
      Obj t = s.go(e);
      expect(del ? "control: patched, query deleted" : "false gate moved into the accumulator", acc(t),
             del ? 0 : B(F_AF));
      expect("false accumulator under an unpatched parent", acc(merge(x, t, 3, FORCE())), B(F_FIN));
      if (!del) expect("honest parent refuses", merge(x, t, 3).pf.size(), 0);
      for (int k = 0; k < 3; k++) {
        t = k & 1 ? merge(t, y, 3 + k, FORCE(1)) : merge(x, t, 3 + k, FORCE(1));
        expect(del ? "control: carried up, query deleted" : "carried up one level", acc(t), del ? 0 : B(F_AF));
      }
    }
    for (int del = 0; del < 2; del++) { // false child carried in the table accumulator
      P.del = del ? B(F_AT) : 0;
      compile();
      Obj x = mkleaf(1, 2);
      Step u(x, {}, 3);
      u.extra = {rk(), rk()};
      Obj t = u.run(FORCE(1));
      expect("false row, patched to the last check", acc(t), B(F_FIN));
      int o = opof(ASKP, -1, 2), q = opof(CHK, F_FIN, 2);
      K r[2], dl = 0;
      Step s(t, {}, 3);
      s.build();
      for (int k = 0; k < 2; k++) {
        Cheat e;
        e.hook = [&](int n, K *w) {
          if (n == o) w[PN.ops[n].v] ^= k;
          if (n == q) r[k] = PN.ev(PN.ops[n], w);
        };
        s.go(e);
      }
      dl = mul(r[0], inv(r[0] ^ r[1]));
      Cheat e = FORCE();
      e.hook = [&](int n, K *w) {
        if (n == o) w[PN.ops[n].v] ^= dl;
      };
      expect("wrong child, false table value", acc(s.go(e)), B(F_FIN));
      e.patch = 1;
      t = s.go(e);
      expect(del ? "control: patched, table query deleted" : "moved into the table accumulator", acc(t),
             del ? 0 : B(F_AT));
      for (int k = 0; k < 2; k++) {
        t = merge(x, t, 4, FORCE(1));
        expect(del ? "control: carried up" : "carried up one level", acc(t), del ? 0 : B(F_AT));
      }
    }
    {
      P.del = 0;
      P.lam = 127;
      compile();
      Obj x = mkleaf(1, 2);
      P.lam = 128;
      compile();
      expect("child of another ivk", acc(merge(x, b, 4, FORCE())), B(F_FIN));
    }
    // Each cheat must be refused, and accepted once its family is deleted. The witness check must also name that family
    // and no other, except for F_PAD and F_COPY, whose cheats show only as a false row.
    for (int f : {F_GR,   F_TOP, F_FIN, F_EXP, F_MUX, F_BOOL, F_REC, F_PAD, F_COPY, F_LIFT,
                  F_NAME, F_VAL, F_SEL, F_SUM, F_V,   F_READ, F_GAP, F_OH,  F_SIG,  F_ROUTE})
      for (int var : {0, 4, 15})
        if (!var || f == F_GR || f == F_VAL || f == F_SIG || f == F_V || (var == 4 && (f == F_SEL || f == F_READ)))
          for (int del = 0; del < 2; del++) {
            P.del = del ? B(f) : 0;
            compile();
            Obj x = mkleaf(1, 2), y = mkleaf(3, 3), t = cheat(f, var, x, y);
            char n[80];
            sprintf(n, "%s family '%s' (%d)", del ? "control: deleted" : "cheat on", FN[f], var);
            u32 g = acc(t);
            if (!del && LASTF != B(f) && f != F_PAD && f != F_COPY) g = ~0u;
            expect(n, g, del ? 0 : B(F_FIN));
          }
    P.del = 0;
    compile();
    {
      Note n = NT_[2], o = n;
      o.top = LG.x - 7;
      Slot r = reads(o);
      Obj h = Step(r, reads(o), -1).run(), g = Step(reads(n, &o), h, -1).run();
      expect("V under anchor 0", acc(Step(fund(3), {}, -1).run(FORCE())), B(F_FIN));
      Tx t({n, NT_[0]}, AC_[0].avk, 50, 10, 6);
      Obj v = Step(t.V, g, 6).run();
      expect("honest: kept history joined to 7 new epochs, then V, S", acc(Step(v, t.S(AC_[0], 0, 0, 0), 7).run()), 0);
      for (int of = 0; of < 2; of++) {
        Tx x({NT_[0], NT_[1]}, AC_[0].avk, {10, 20, 30}, 10, 6, 0, of);
        Obj p = Step(x.Vs[0], x.Vs[1], 6).run(), q = Step(x.S(AC_[0], 0, 0, 0, 0), x.S(AC_[0], 0, 0, 0, 1), -1).run(),
            m = !JN  ? merge(p, q, 7)
                : of ? Step({x.J(x.Vs[1], 1), q, x.J(x.Vs[0])}, 7).run()
                     : Step({x.J(x.S(AC_[0], 0, 0, 0, 0)), x.J(x.S(AC_[0], 0, 0, 0, 1), 1), {}, p}, 7).run();
        expect(of ? "honest: two cells, ground owed to cell 1, from the body" : "honest: two cells, from the body",
               check({x.b}, m.pf, 7), 0);
        if (of) {
          expect("body without its S items", check({x.b}, p.pf, 6), B(F_NAME) | B(F_VAL));
          expect("proof with an unused history item", check({x.b}, merge(m, g, 7).pf, 7), B(F_NAME) | B(F_VAL));
          Body y = x.b;
          y.memo[0][0] ^= 1;
          expect("memo changed", check({y}, m.pf, 7), B(F_NAME) | B(F_VAL));
          y = x.b;
          std::swap(y.A[0], y.A[1]);
          expect("cells swapped", check({y}, m.pf, 7), B(F_NAME) | B(F_VAL));
          if (JN) {
            expect("items not joined", check({x.b}, merge(p, q, 7).pf, 7), B(F_NAME) | B(F_VAL));
            expect("joined to an S item that nobody made", acc(Step(x.J(x.Vs[0]), {}, 6).run(FORCE())), B(F_FIN));
            expect("two slots feeding each other", acc(Step(x.J(x.Vs[0]), x.J(x.S(AC_[0], 0, 0, 0)), 6).run(FORCE())),
                   B(F_FIN));
          }
          Tx z({NT_[0], NT_[1]}, AC_[0].avk, {10, 20, 30}, 10, 6, 5, 1);
          expect("two cells, overspend in the ring", acc(Step(z.Vs[0], z.Vs[1], 6).run(FORCE())), B(F_FIN));
        }
      }
      for (int k = 0; k < 3; k++) {
        Cheat e = FORCE();
        e.wit = [=](K *W) { W[k == 0 ? TB.pp[1] : k == 1 ? P.flagp(1, 3) : TB.dset.back().o[0][1]] ^= 1; };
        expect(k == 0   ? "false mask product"
               : k == 1 ? "two kinds in one slot"
                        : "digit set in a leaf slot",
               acc(Step(v, fund(6), 6).run(e)), B(F_FIN));
      }
    }
    printf("%d of %d as expected\n", pass, tot);
  }
  if (mode == 6) {
    Node n;
    n.h = (u64)LG.x << 12 | 99;
    auto pay = [&](Tx &t) { return Step(t.V, t.J(t.S(AC_[0], 0, 0, 0)), 6).run().pf; };
    auto ex = [&](const char *w, const char *got, const char *want) {
      bool g = !strcmp(got, want);
      pass += g;
      tot++;
      printf("%s %-50s %s\n", g ? "ok  " : "FAIL", w, got);
    };
    Tx s({}, AC_[0].avk, 500, 10, 6), t({NT_[0], NT_[1]}, AC_[0].avk, 7000, 10, 6),
        d2({NT_[0], NT_[0]}, AC_[0].avk, 9000, 10, 6), u({NT_[1]}, AC_[0].avk, 70, 10, 6),
        g({}, AC_[0].avk, VMAX, 10, 6);
    t.b.expiry = n.h + 5;
    t.b.memo.resize(11, rd2());
    VK ps = pay(s), pt = pay(t), pd = pay(d2), pu = pay(u), pg = pay(g);
    ex("payment from an empty pool", n.block({t.b}, pt, 6), "lnPool");
    ex("funding by a lane input", n.block({s.b}, ps, 6), "accept");
    ex("lane input again", n.block({s.b}, ps, 6), "lnOnce");
    ex("one note twice in a cell (proof true)", check({d2.b}, pd, 6) ? "proof" : n.block({d2.b}, pd, 6), "nodup");
    ex("vbal over MAX (proof true)", check({g.b}, pg, 6) ? "proof" : n.block({g.b}, pg, 6), "vbal");
    Node m = n;
    m.branch++;
    ex("other branch", m.block({t.b}, pt, 6), "branch");
    Body y = t.b;
    y.branch++;
    ex("body moved to the other branch", m.block({y}, pt, 6), "proof");
    m = n;
    m.h += 9;
    ex("expired", m.block({t.b}, pt, 6), "expiry");
    y = t.b;
    y.expiry = 0;
    ex("expiry removed", m.block({y}, pt, 6), "proof");
    m = n;
    m.h += 8192;
    ex("too old", m.block({u.b}, pu, 6), "age");
    ex("unknown anchor", n.block({t.b}, pt, -1), "known");
    Tx f({NT_[0]}, AC_[0].avk, {70}, 10, 6, 1000, 0, 1);
    VK pf = pay(f);
    ex("value in with no lane input (proof true)", check({f.b}, pf, 6) ? "proof" : n.block({f.b}, pf, 6), "lnFund");
    y = u.b;
    y.tg.pop_back();
    ex("a tag missing", n.block({y}, pu, 6), "count");
    for (int e : {LG.x + 1, -2}) {
      y = u.b;
      y.e = e;
      ex(e < 0 ? "negative epoch" : "epoch with no anchor yet", n.block({y}, pu, 6), "idx");
    }
    m = n;
    m.h -= 4096;
    ex("mined before its epoch", m.block({u.b}, pu, 6), "idx");
    y = t.b;
    y.memo[10][0] ^= 1;
    ex("last memo word changed", n.block({y}, pt, 6), "proof");
    ex("payment", n.block({t.b}, pt, 6), "accept");
    ex("replay", n.block({t.b}, pt, 6), "p0");
    ex("second spend of a note", n.block({u.b}, pu, 6), "p0");
    m = Node();
    m.pool = 99;
    m.h = n.h + 4096;
    ex("mined one epoch later", m.block({u.b}, pu, 6), "accept");
    ex("and again", m.block({u.b}, pu, 6), "p1");
    printf("%d of %d as expected\n", pass, tot);
  }
  if (mode == 7) { // final proofs, read from their wire bytes
    auto fin = [](const Obj &o) { return accept(unpackT(packT(o.pf)), o.list, LG.anc(o.h), 1); };
    auto T = [](Cheat c = Cheat()) { return c.term = 1, c; };
    {
      Obj a = mkleaf(1, 2), b = mkleaf(2, 3), m = merge(a, b, 4), t = merge(a, b, 4, T());
      expect("honest", fin(t), 0);
      auto w = packT(t.pf);
      auto read = [&](const vector<u8> &x) { return accept(unpackT(x), t.list, LG.anc(4), 1); };
      int n = 0, r = 0;
      for (size_t i = 0; i < w.size(); i += d) {
        auto x = w;
        x[i] ^= 1 << r64() % 8;
        n++;
        r += read(x) != 0;
      }
      printf("%s flips rejected %d of %d\n", r == n ? "ok  " : "FAIL", r, n);
      pass += r == n;
      tot++;
      auto x = w;
      x.push_back(0);
      expect("one byte more", read(x) & B(F_LEN), B(F_LEN));
      x.resize(w.size() - 1);
      expect("one byte less", read(x) & B(F_LEN), B(F_LEN));
      Obj u = t;
      u.list[1] ^= 1;
      expect("other list", fin(u), B(F_NAME) | B(F_VAL));
      u = t;
      u.h = 5;
      expect("other anchor", fin(u), B(F_LIFT));
      expect("final proof read as mergeable", acc(t) & B(F_FIN), B(F_FIN));
      expect("mergeable proof read as final", accept(m.pf, m.list, LG.anc(4), 1) & B(F_FIN), B(F_FIN));
      expect("final proof as a child: honest parent refuses", merge(t, b, 5).pf.size(), 0);
      expect("final proof as a child", acc(merge(t, b, 5, FORCE())), B(F_FIN));
    }
    for (int f : {F_GR, F_TOP, F_FIN, F_AF, F_AT})
      for (int del = 0; del < 2; del++) {
        P.del = del ? B(f) : 0;
        compile();
        Obj a = mkleaf(1, 2), b = mkleaf(2, 3), t;
        char n[80];
        auto ex = [&](const char *what, int i, const Obj &o) {
          sprintf(n, "%s family '%s': %s %d", del ? "control: deleted" : "cheat on", FN[f], what, i);
          expect(n, fin(o), del ? 0 : B(f));
        };
        if (f == F_GR)
          for (int r : {4, 15, 19 + SB}) { // r1 and the places of both levels
            Cheat e = T();
            e.nogrind = r;
            ex("unground round", r, merge(a, b, 4, e));
          }
        if (f == F_TOP) {
          t = merge(a, b, 4, T());
          size_t i = 0;
          for (auto &o : PX.ops) {
            if (o.t == IN) i++;
            if (o.t != PATH) continue;
            i += 2 * P.sh[o.e0].ib();
            if (o.e1 != 1) continue;
            Obj u = t;
            u.pf[i - 1] ^= 1;
            ex("sibling changed in tree", o.e0 - 4, u);
          }
        }
        Step u(a, {}, 3);
        u.extra = {rk(), rk()};
        if (f == F_FIN) ex("items from nothing", 1, u.run(T(FORCE(1))));
        if (f == F_AF) {
          Step s(fund(1), {}, 2);
          s.build();
          K f0 = rk(), f1 = rk();
          s.out = {f0, f1};
          int o = callop(H_V + 2, 0);
          Cheat e = FORCE(1);
          e.hook = [=](int n, K *w) {
            if (n == o) w[PN.ops[n].v] = f0, w[PN.ops[n].v + 1] = f1;
          };
          ex("false gate, levels carried", 0, s.go(T(e)));
          ex("false gate, levels carried", 1, merge(s.go(e), b, 4, T(FORCE(1))));
        }
        if (f == F_AT) {
          Obj x = u.run(FORCE(1));
          Step s(x, {}, 3);
          s.build();
          int o = opof(ASKP, -1, 2), q = opof(CHK, F_FIN, 2);
          K r[2];
          for (int k = 0; k < 2; k++) {
            Cheat e;
            e.hook = [&](int n, K *w) {
              if (n == o) w[PN.ops[n].v] ^= k;
              if (n == q) r[k] = PN.ev(PN.ops[n], w);
            };
            s.go(e);
          }
          K dl = mul(r[0], inv(r[0] ^ r[1]));
          Cheat e = FORCE(1);
          e.hook = [&](int n, K *w) {
            if (n == o) w[PN.ops[n].v] ^= dl;
          };
          ex("false child, levels carried", 0, s.go(T(e)));
          ex("false child, levels carried", 1, merge(s.go(e), b, 4, T(FORCE(1))));
        }
      }
    printf("%d of %d as expected\n", pass, tot);
  }
  if (mode == 8) { // one changed witness for each single check of a payment, a signature, a history or a lift
    struct Case {
      int f;
      const char *n;
      std::function<Step()> make;
    };
    const Dg &k = AC_[0].avk;
    Obj kid;
    auto add = [](K &w, __int128 d) { w = nw(w2b(w) + d); };
    auto V = [&](Slot s, std::function<void(VK &)> e) { return e(s.w), Step(s, {}, 6); };
    auto one = [&] { return Tx({NT_[0]}, k, 100, 10, 6).V; };
    auto cell = [&](int j) { return Tx({NT_[0], NT_[1], NT_[0]}, k, {10, 20}, 10, 6, 0, 0).Vs[j]; };
    auto sig = [&] { return Tx({NT_[0]}, k, 100, 10, 6).S(AC_[0], 0, 0, 0); };
    auto old = [&] {
      Note n = NT_[2];
      return reads(n);
    };
    // words of V: 7 flags, 8 value in, 9 fee, 10 lane, 16 rho before, 18 sum before, 22 rho, 24 tau, 26 ground,
    // 30 last epoch, 31 start bits, 32 change, 34 sum after
    vector<Case> cs = {
        {F_V, "first cell does not start the ring", [&] { return V(one(), [&](VK &w) { w[31] = 0; }); }},
        {F_V, "fee outside the last cell", [&] { return V(cell(0), [&](VK &w) { w[9] = nw(5); }); }},
        {F_V, "value in outside the first cell",
         [&] { return V(cell(1), [&](VK &w) { add(w[8], 1), add(w[34], -1); }); }},
        {F_V, "ring starts with a ground owed", [&] { return V(one(), [&](VK &w) { add(w[18], (K)1 << 64); }); }},
        {F_V, "rho changes between cells", [&] { return V(cell(1), [&](VK &w) { w[16] ^= 1; }); }},
        {F_V, "rho not from the ground", [&] { return V(one(), [&](VK &w) { w[24] ^= 1; }); }},
        {F_V, "ground is not the lane input", [&] { return V(fund(6), [&](VK &w) { w[10] ^= 1; }); }},
        {F_V, "lane ground with no lane flag", [&] { return V(fund(6), [&](VK &w) { add(w[7], -4); }); }},
        {F_V, "ground is not the note spent",
         [&] {
           return V(cell(0), [&](VK &w) {
             w[26] ^= 1;
             Dg r = hh(H_rho, {{w[24], w[25]}, {w[26], w[27]}});
             w[22] = r[0], w[23] = r[1];
           });
         }},
        {F_V, "past the last epoch", [&] { return V(one(), [&](VK &w) { w[30] = nw(LG.x - 1); }); }},
        {F_V, "change over MAX",
         [&] { return V(one(), [&](VK &w) { add(w[32], VMAX), add(w[34], -(__int128)VMAX); }); }},
        {F_V, "fee over its cap", [&] { return V(one(), [&](VK &w) { w[9] = nw(21); }); }},
        {F_V, "output over MAX",
         [&] {
           return V(Tx({NT_[0]}, k, VMAX + 1, 10, 6, VMAX + 1).V, [&](VK &w) { add(w[34], -(__int128)VMAX - 1); });
         }},
        {F_SIG, "cell past the signed range", [&] { return V(sig(), [&](VK &w) { w[3] = w[2]; }); }},
        {F_SIG, "signer not a member", [&] { return V(sig(), [&](VK &w) { w[32] ^= 1; }); }},
        {F_READ, "record not in the history", [&] { return V(old(), [&](VK &w) { w[12] ^= 1; }); }},
        {F_READ, "gap not in the file", [&] { return V(old(), [&](VK &w) { w[w[21] ? 13 : 19] ^= 1; }); }},
        {F_LIFT, "own anchor opened falsely",
         [&] {
           Step s(kid = mkleaf(1, 2), {}, 6);
           s.build();
           s.w[4 * NS + 1] ^= 1;
           return s;
         }},
        {F_LIFT, "older anchor kept with no lift", [&] {
           Step s(kid = mkleaf(1, 2), {}, 6);
           s.build();
           s.w[4 * NS + 7] = 0;
           return s;
         }}};
    for (int f : {F_V, F_SIG, F_READ, F_LIFT})
      for (int del = 0; del < 2; del++) {
        P.del = del ? B(f) : 0;
        compile();
        for (auto &c : cs) {
          if (c.f != f) continue;
          Step s = c.make();
          if (f == F_V || f == F_SIG) { // the item that the changed words give
            int o = callop(f == F_V ? H_V + 2 : H_S, 0);
            Cheat e;
            e.hook = [&](int n, K *w) {
              if (n == o) s.s[0].mk[0] = {w[PN.ops[n].v], w[PN.ops[n].v + 1]};
            };
            s.run(e);
          }
          u32 g = acc(f == F_LIFT ? s.go(FORCE()) : s.run(FORCE()));
          if (!del && (LASTF != B(f) || LASTB > 2)) g = ~0u;
          char n[80];
          sprintf(n, "%s '%s': %s", del ? "control: deleted" : "cheat on", FN[f], c.n);
          expect(n, g, del ? 0 : B(F_FIN));
        }
      }
    printf("%d of %d as expected\n", pass, tot);
  }
  if (mode == 4) {
    logf_ = logger;
    {
      K x[10] = {}, y[8];
      hash1(x, 0, 8, y);
    }
    VK sk = {NT_[0].nk[0], NT_[2].nk[0], AC_[0].k[0].Pp[0], AC_[1].k[2].Pp[0]};
    vector<Obj> l;
    {
      Note n = NT_[2];
      Slot r = reads(n);
      Obj h = Step(r, reads(n), 4).run(), g = Step(reads(n), h, 4).run();
      Tx t({n, NT_[0]}, AC_[0].avk, 50, 10, 4), u({NT_[4]}, AC_[1].avk, 50, 10, 4);
      l = {Step(t.V, g, 4).run(), Step(t.S(AC_[0], 0, 0, 0), u.V, 4).run(),
           Step(u.S(AC_[1], 0, 0, 0), u.S(AC_[1], 2, 0, 1), 4).run(), mkleaf(1, 4)};
    }
    Obj a = merge(l[0], l[1], 5), b = merge(l[2], l[3], 5);
    a = merge(a, b, 6);
    for (int h = 3; h <= d; h++) {
      Step s(a, {}, 6 + h);
      if (h % 2)
        s.s[1] = a;
      else
        s.keep = [](int i) { return i != 0; };
      SPOIL = h % 2 ? 0 : 12;
      Obj n;
      do n = s.run();
      while (acc(n));
      SPOIL = 0;
      a = n;
    }
    u32 f = acc(a);
    logf_ = 0;
    printf("top %s, %zu items; log keeps %zu of %lu calls\n", fs(f).c_str(), a.list.size() / 2, LOG.size(), LALL);
    NL = 0;
    Ex e;
    bool g = e.go(a.pf, 0);
    int m = 0;
    for (K s : sk) m += std::count(e.secrets.begin(), e.secrets.end(), s) > 0;
    printf("(even levels: every 12th column of stratum 0 spoiled in each tree; last fit %lu)\n", e.fitn);
    printf("extracted %d: %d nodes, depth %d, %d leaves, %d of 4 witness words, %lu gates found in the log\n", g,
           e.nodes, e.depth, e.leaves, m, e.gates);
    for (int t : {P.fb * P.e1, P.fb * P.e1 + 1}) {
      Ex e3;
      e3.tamper = t;
      int g = e3.go(l[3].pf, 0);
      printf("%d wrong columns that fit, each level: extracted %d, %d found\n", t, g, e3.nerr);
    }
    for (size_t i = 0; i < LOG.size(); i++)
      if (LOG[i].tag == H_nk && LOG[i].x[0] == sk[1]) LOG[i].x[1] ^= 1;
    Ex e2;
    printf("control (logged nk calls for one note altered): extracted %d\n", e2.go(a.pf, 0));
  }
}
