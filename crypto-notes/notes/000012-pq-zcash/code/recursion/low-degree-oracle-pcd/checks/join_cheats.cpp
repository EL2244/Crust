// join_cheats.cpp: cheats with controls on the four-child node.  join_cheats part layers threads (1 joins, 2 lists and
// accumulators, 3 long lists and a memory scan)
#include <array>
#include <string>
#include <set>
#include "extractor.h"
static std::string fs(u32 f) {
  std::string s;
  for (int i = 1; i <= F_GAP; i++)
    if (f >> i & 1) s += std::string(s.size() ? "+" : "") + FN[i];
  return f ? s : "accept";
}
static Cheat FORCE(bool p = 0) {
  Cheat c;
  c.force = 1;
  c.patch = p;
  return c;
}
#define B(f) (1u << f)
// ex(name, verdict, expected): a case passes if the verifier's verdict (0 accepts) is the expected one. A cheat that
// breaks two families of constraints is expected to fail even when one is deleted.
static int ok, tot;
static void ex(const char *n, u32 got, bool acc_) {
  bool g = (got == 0) == acc_;
  ok += g;
  tot++;
  printf("%s %-66s %s (wit %s, rows %u, groups %u)\n", g ? "ok  " : "FAIL", n, fs(got).c_str(), fs(LASTF).c_str(),
         LASTB, LASTG);
  fflush(stdout);
  LASTB = 0;
}
static int callop(u32 tag, int sec, int k = 0) {
  for (int i = 0; i < (int)PN.ops.size(); i++) {
    auto &o = PN.ops[i];
    if (o.t == CALL && o.sec == sec && PN.calls[o.x].tag == tag && !k--) return i;
  }
  DIE("call");
}
static Slot jn(Slot s, Dg b, bool use = 1) {
  Dg a = s.mk[0];
  s.w.resize(s.w.size() - 3);
  s.w.push_back(1);
  put(s.w, {b});
  s.jn = use ? b : Z2;
  s.mk[0] = s.k == 2 ? hh(H_VS, {a, b}) : hh(H_VS, {b, a});
  return s;
}
static size_t M0() { return 4 * NS + 7 + NS * (1 + 12 * P.ad); }
static size_t mk(int i, int c) { return M0() + i * (NS + 12) + c; }
int main(int c, char **v) {
  int part = atoi(v[1]);
  P.nl = atoi(v[2]);
  setup(atoi(v[3]), 0);
  shape();
  world(30, 25, 60, 8);
  auto &A = AC_[0];
  auto &Q = AC_[1];
  if (part == 1)
    for (int del = 0; del < 2; del++) { // join
      Tx x({NT_[0], NT_[1]}, A.avk, 7000, 10, 5), y({XN[0]}, A.avk, 100, 10, 5), q({NT_[4]}, Q.avk, 100, 10, 5);
      Slot sx = x.S(A, 0, 0, 0), sy = y.S(A, 0, 0, 0);
      if (!del) {
        P.del = 0;
        compile();
        ex("honest (V,V,S,S)", check({x.b}, two(x.V, x.J(sx), 5).run().pf, 5), 1);
        ex("honest, two payments in one step", check({x.b, y.b}, Step({x.V, y.J(y.V), x.J(sx), sy}, 5).run().pf, 5), 1);
        Obj o = Step({jn(x.V, Z2)}, 5).run();
        ex("steal: V joined to 0, proof", acc(o), 1);
        ex("steal: V joined to 0, from the body", check({x.b}, o.pf, 5), 0);
        o = Step({jn(x.V, y.b.itemS(0)), sy}, 5).run();
        ex("graft: V of x, S of y, proof", acc(o), 1);
        ex("graft: from body x", check({x.b}, o.pf, 5), 0);
        ex("graft: from body y", check({y.b}, o.pf, 5), 0);
        Slot r = q.S(Q, 0, 0, 0);
        o = Step({jn(q.V, r.mk[0]), r}, 5).run();
        ex("steal: V joined to a lone quorum row, proof", acc(o), 1);
        ex("  from the body", check({q.b}, o.pf, 5), 0);
        {
          Slot t = r;
          t.w.resize(t.w.size() - 3);
          t.w.push_back(1);
          put(t.w, {q.b.itemV(0)});
          t.jn = q.b.itemV(0);
          o = Step({q.V, t}, 5).run();
          ex("unfinished S with the join bit: swallows V, makes R only",
             acc(o) | (o.list.size() != 2 || o.list[0] != r.mk[0][0]), 1);
          t.mk[0] = q.b.itemVS(0);
          ex("steal: unfinished S claims the pair item", acc(Step({q.V, t}, 5).run(FORCE())), 0);
        }
        Obj p = two(x.V, x.J(sx), 5).run();
        o = Step({p, jn(sy, x.b.itemVS(0))}, 6).run();
        ex("rejoin: S of y on the pair item of x, proof", acc(o), 1);
        ex("  from body x", check({x.b}, o.pf, 6), 0);
        ex("  from body y", check({y.b}, o.pf, 6), 0);
        { ex("split: pair item used as item S", acc(Step({p, jn(x.V, x.b.itemS(0))}, 6).run(FORCE())), 0); }
        {
          Cheat e = FORCE();
          Slot s = x.J(x.V);
          s.w[s.w.size() - 3] = 0;
          s.jn = Z2;
          int o1 = callop(H_VS, 3);
          e.hook = [=](int n, K *w) {
            if (n == o1 + 1 || n == o1 + 2) w[PN.ops[n].v] = w[PN.ops[o1].v + n - o1 - 1];
          };
          ex("steal: join bit 0, pair item forced out", acc(Step({s}, 5).run(e)), 0);
        }
        {
          Slot s = x.J(sx);
          ex("mint: S at anchor 0 joined to a V nobody made", acc(Step({{}, {}, {}, s}, -1).run(FORCE())), 0);
          Obj h = Step({sx}, -1).run();
          ex("honest: S at anchor 0 in slot 3, V joins", check({x.b}, Step({x.J(x.V), {}, {}, h}, 7).run().pf, 7), 1);
          Obj vv = Step({x.V}, 5).run();
          ex("V child pulled under anchor 0", acc(Step({{}, {}, vv, s}, -1).run(FORCE())), 0);
        }
      }
      P.del = del ? B(F_VAL) : 0;
      compile();
      const char *t = del ? "control (val deleted)" : "cheat";
      char n[99];
      auto N = [&](const char *s) {
        sprintf(n, "%s: %s", t, s);
        return n;
      };
      {
        Step s({x.J(x.V), x.J(x.V), sx}, 5);
        s.rep = 1;
        Obj o = s.run(FORCE());
        ex(N("one S item used by two V slots"), verify(o.pf), del);
      }
      {
        ex(N("four slots in a ring V S V S"),
           verify(Step({jn(x.V, x.b.itemS(0)), jn(sx, y.b.itemV(0)), jn(y.V, y.b.itemS(0)), jn(sy, x.b.itemV(0))}, 5)
                      .run(FORCE())
                      .pf),
           del);
      }
      {
        Slot a = q.S(Q, 2, 0, 1);
        ex(N("finishing row on an R nobody made, twice"), verify(Step({a, a, q.J(q.V), q.J(q.V)}, 5).run(FORCE()).pf),
           del);
      }
      {
        Note m = NT_[2];
        Slot r1 = reads(m), r2 = reads(m), r3 = reads(m);
        Tx z({m}, A.avk, 10, 10, 5);
        ex(N("history with the middle run left out"), verify(Step({r1, r3, z.V}, 5).run(FORCE()).pf), del);
        if (!del) ex("honest: 25 epochs and V in one step", acc(Step({r3, r1, z.V, r2}, 5).run()), 1);
      }
      P.del = del ? B(F_SEL) : 0;
      compile();
      t = del ? "control (select deleted)" : "cheat";
      for (int k = 0; k < 4; k++) {
        vector<Slot> s(4);
        s[k] = jn(k & 1 ? sx : x.V, k & 1 ? x.b.itemV(0) : x.b.itemS(0), 0);
        ex(N("join use undeclared, from the body"), check({x.b}, Step(s, 5).run(FORCE()).pf, 5), del);
      }
      P.del = del ? B(F_SUM) : 0;
      compile();
      t = del ? "control (sum deleted)" : "cheat";
      {
        Tx z({NT_[0]}, A.avk, 100, 10, 5, 1 << 20);
        ex(N("mint 2^20 in slots 2, 3"), check({z.b}, two(z.J(z.S(A, 0, 0, 0)), z.V, 5).run(FORCE()).pf, 5), del);
      }
      P.del = del ? B(F_GAP) : 0;
      compile();
      t = del ? "control (gap deleted)" : "cheat";
      {
        Note m = NT_[3];
        Slot r1 = reads(m), r2 = reads(m), r3 = reads(m);
        Tx z({m}, A.avk, 10, 10, 5);
        ex(N("double spend over the spent file"), acc(Step({z.V, r3, r2, r1}, 5).run(FORCE())), del);
      }
      P.del = del ? B(F_SIG) : 0;
      compile();
      t = del ? "control (sig deleted)" : "cheat";
      {
        Slot a = q.S(Q, 1, 0, 0), b = q.S(Q, 1, 1, 1);
        ex(N("one signer twice, V joins"), check({q.b}, Step({{}, a, b, q.J(q.V)}, 5).run(FORCE()).pf, 5), del);
      }
    }
  if (part == 2) {
    Obj l[4];
    Dg f = rd2();
    for (int del = 0; del < 2; del++) {
      char n[99];
      const char *t;
      auto N = [&](const char *s) {
        sprintf(n, "%s: %s", t, s);
        return n;
      };
      auto mkl = [&] {
        for (int i = 0; i < 4; i++) l[i] = mkleaf(i, 4);
      };
      P.del = del ? B(F_SEL) : 0;
      compile();
      mkl();
      t = del ? "control (select deleted)" : "cheat";
      {
        Step s({l[0], {}, {}, {}}, 5);
        s.extra = {f[0], f[1]};
        s.build();
        size_t e = mk(1, 0) + NS;
        s.w[e] = f[0];
        s.w[e + 1] = f[1];
        s.w[e + 8] = 1;
        ex(N("item in the first cell past the last mark"), acc(s.go(FORCE())), del);
      }
      {
        Step s({l[0], {}, {}, {}}, 5);
        s.extra = {f[0], f[1]};
        s.build();
        size_t e = mk(1, 0) + NS;
        s.w[e] = f[0];
        s.w[e + 1] = f[1];
        s.w[e + 8] = 1;
        s.w[mk(1, 3)] = 0;
        ex(N("last mark never set"), acc(s.go(FORCE())), 0);
      }
      // junk cell first; void slot 3 or 1 marked early, out of order, to reset the state
      {
        Step s({l[0], {}, {}, {}}, 5);
        s.extra = {f[0], f[1]};
        s.build();
        size_t e = mk(1, 0) + NS;
        s.w[e] = f[0];
        s.w[e + 1] = f[1];
        s.w[e + 8] = 1;
        s.w[mk(1, 3)] = 0;
        s.w[mk(2, 3)] = 1;
        s.w[mk(2, 1)] = 1;
        ex(N("slot 1 marked twice to drop a junk cell"), acc(s.go(FORCE())), 0);
      }
      {
        Step s({l[0], l[1], l[2], l[3]}, 5);
        s.build();
        s.w[mk(2, 1)] = 0;
        s.w[mk(3, 1)] = 1;
        s.w[mk(3, 2)] = 0;
        s.w[mk(2, 2)] = 1;
        for (int j = 0; j < 12; j++) std::swap(s.w[mk(1, 0) + NS + j], s.w[mk(2, 0) + NS + j]);
        ex(N("marks 1, 2 out of order"), acc(s.go(FORCE())), 0);
      }
      P.del = del ? B(F_NAME) | B(F_VAL) : 0;
      compile();
      if (del) mkl();
      t = del ? "control (name, val deleted)" : "cheat";
      for (int k = 1; k < 4; k++) {
        Step s({l[0], {}, {}, {}}, 5);
        s.extra = {f[0], f[1]};
        s.build();
        size_t e = mk(1, 0) + NS;
        s.w[e] = f[0];
        s.w[e + 1] = f[1];
        s.w[e + 8] = 1;
        for (int c = k; c < 4; c++) s.w[mk(1, c)] = 0, s.w[mk(2, c)] = 1;
        ex(N("junk list under a void slot"), acc(s.go(FORCE())), del);
      }
      {
        Step s({l[0], l[1], l[2], l[3]}, 5);
        s.build();
        for (int j = 0; j < 12; j++) std::swap(s.w[mk(2, 0) + NS + j], s.w[mk(3, 0) + NS + j]);
        ex(N("lists of slots 2, 3 swapped"), acc(s.go(FORCE())), del);
      }
      P.del = del ? B(F_AF) : 0;
      compile();
      if (del) mkl();
      t = del ? "control (askF deleted)" : "cheat";
      {
        K x[8];
        verify(l[3].pf, x);
        Obj z = l[3];
        K f0 = rk(), fi = inv(f0);
        for (int k = 0; k < 2; k++)
          z.list[k] = x[4 + k] ^ mul(f0, x[4 + k] ^ z.list[k]),
          z.list[2 + k] = x[4 + k] ^ mul(fi, x[4 + k] ^ z.list[2 + k]);
        int o = callop(TA_LIST, 0, 0), o2 = callop(TA_LIST, 0, 1);
        Cheat e = FORCE(1);
        e.hook = [=](int n, K *w) {
          if (n == o || n == o2) w[PN.ops[n].v] = x[0], w[PN.ops[n].v + 1] = x[1];
        };
        Obj u = two({}, z, 5).run(e);
        ex(N("false LIST gate in the doubled group, pair path, patched"), acc(u), del);
        u = Step({{}, {}, {}, u}, 6).run(FORCE(1));
        ex(N("  carried up in slot 3"), acc(u), del);
        u = two(u, l[0], 7).run(FORCE(1));
        ex(N("  carried up twice in a pair step"), acc(u), del);
      }
      {
        Cheat e = FORCE(1);
        e.wit = [](K *W) {
          for (int i = P.n1 * 48;; i++)
            if (TB.ce[i].tag[0] == TA_LIST) {
              W[P.cell(i % P.n1, i / P.n1, 3)] ^= 1;
              break;
            }
        };
        ex(N("free LIST cell changed, patched"), acc(Step({l[0]}, 5).run(e)), del);
      }
      {
        Cheat e = FORCE(1);
        e.wit = [](K *W) { W[TB.Y[3][5]] ^= 1; };
        ex(N("dead Y of slot 3 false, patched"), acc(Step({l[0]}, 5).run(e)), del);
      }
      P.del = del ? B(F_AT) : 0;
      compile();
      if (del) mkl();
      t = del ? "control (askT deleted)" : "cheat";
      for (int k : {4, 7}) {
        Cheat e = FORCE(1);
        e.wit = [=](K *W) { W[TB.val[k]] ^= 1; };
        ex(N("dead table value false, patched"), acc(Step({l[0]}, 5).run(e)), del);
      }
    }
    P.del = 0;
    compile();
    for (int i = 0; i < 4; i++) l[i] = mkleaf(i, 4);
    for (int k : {50, 51, 56, 57, 99}) {
      Cheat e = FORCE();
      e.arr = [=](int s, K *z) {
        if (s == 8) {
          if (k < 99)
            z[k * P.M + 7] ^= 5;
          else
            z[56 * P.M + 7] ^= 5, z[57 * P.M + 7] ^= 5;
        }
      };
      char n[64];
      sprintf(n, "curve moved at node %d", k);
      ex(n, acc(two(l[0], l[1], 5).run(e)), 0);
    }
    for (int k = 0; k < 4; k++) {
      Cheat e = FORCE();
      e.wit = [=](K *W) {
        W[k == 0 ? TB.pp[3] : k == 1 ? P.flagp(2, 3) : k == 2 ? TB.dset.back().top : TB.dset[3 * 61].top] ^= 1;
      };
      ex(k == 0   ? "false mask product, slot 3"
         : k == 1 ? "two kinds in slot 2"
                  : "top bit set in a leaf slot",
         acc(Step({l[0], {}, l[1], fund(5)}, 5).run(e)), 0);
    }
    {
      Cheat d;
      d.det = 1;
      Step s = two(l[0], l[1], 5);
      Obj a = s.run(d);
      u32 g = LASTG;
      NOPAIR = 1;
      Obj b = s.run(d);
      NOPAIR = 0;
      printf("groups, with 100 added on the pair path: %u and %u\n", g, LASTG);
      ex("stuck tape: pair path = full path, byte for byte", a.pf != b.pf, 1);
      u8 *m = 0;
      admit(l[0].pf, m);
      b = s.run(d);
      ex("  with an admitted child (wide group cached)", a.pf != b.pf, 1);
      PREP.clear();
      KEPT.clear();
    }
    {
      Obj a = Step({l[0]}, 4).run(), b = Step({{}, {}, {}, l[0]}, 4).run();
      std::set<K> w(l[0].pf.begin(), l[0].pf.end()), w2(a.pf.begin(), a.pf.end());
      int s = 0, s2 = 0;
      for (K x : a.pf) s += (w2b(x) >> 40) && w.count(x);
      for (K x : b.pf) s2 += (w2b(x) >> 40) && w2.count(x);
      printf("watermark: words shared with the child %d, between releases %d\n", s, s2);
    }
  }
  if (part == 3) {
    Obj a = Step({fund(1), fund(2), fund(3), fund(4)}, 4).run();
    auto up = [&](vector<Slot> s, int keep) {
      Step t(s, 4);
      t.rep = 1;
      t.keep = [=](int i) { return i < keep; };
      Obj o = t.run();
      char n[64];
      sprintf(n, "%zu items, proof", o.list.size() / 2);
      ex(n, verify(o.pf), 1);
      return o;
    };
    for (int i = 0; i < 4; i++) a = up({a, a, a, a}, 9999);
    Obj p = up({a}, 257), r = up({a}, 253), s = up({a}, 260), u = up({a}, 256), h = up({a}, 148), k = up({a}, 152);
    up({p, p, p, r}, 9999);
    Obj z = up({s, s, s, u}, 9999);
    up({z}, 9999);
    up({{}, {}, h, h}, 9999);
    up({{}, {}, k, k}, 9999);
    // memory after a payment
    Tx x({NT_[0], NT_[1]}, A.avk, 7000, 10, 5);
    Step e({x.V, x.J(x.S(A, 0, 0, 0)), a}, 5);
    e.keep = [](int i) { return i > 1000; };
    SPY = 1;
    Obj o = e.run();
    SPY = 0;
    for (K w : o.pf) {
      auto i = SPYM.find(~(u64)w);
      if (i != SPYM.end()) i->second = "public word of the proof", SPYM[~(u64)w2b(w)] = i->second;
    }
    ex("payment for the scan", acc(o), 1);
    FILE *f = fopen("/proc/self/maps", "r");
    char ln[300];
    std::map<std::string, int> hit;
    while (fgets(ln, 300, f)) {
      u64 lo, hi;
      char pm[8];
      sscanf(ln, "%lx-%lx %s", &lo, &hi, pm);
      if (pm[0] != 'r' || pm[1] != 'w' || strstr(ln, "[v")) continue;
      bool st = strstr(ln, "[stack]") || hi - lo == 8 << 20;
      for (u64 q = lo; q + 16 <= hi; q += 8) {
        u64 w = *(u64 *)q;
        if (!w) continue;
        auto i = SPYM.find(~w);
        if (i != SPYM.end()) hit[std::string(i->second) + (st ? " on a stack" : " on the heap")]++;
      }
    }
    for (auto &t : hit) printf("left in memory: %s x%d\n", t.first.c_str(), t.second);
  }
  printf("%d of %d as expected\n", ok, tot);
}
