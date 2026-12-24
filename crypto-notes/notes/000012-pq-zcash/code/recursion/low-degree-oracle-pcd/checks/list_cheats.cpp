// list_cheats.cpp: list_cheats part layers threads (1 coin words bound in the parent; 2 lists at the cap, with four
// children)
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
static Obj up(vector<Slot> s, int keep, const Cheat &c = Cheat()) {
  Step t(s, 4);
  t.rep = 1;
  t.keep = [=](int i) { return i < keep; };
  return t.run(c);
}
int main(int c, char **v) {
  int part = atoi(v[1]);
  P.nl = atoi(v[2]);
  setup(atoi(v[3]), 0);
  shape();
  world(30, 25, 60, 8);
  if (part == 1) { // every output word of a coin call is bound in the parent
    {
      int n = 0;
      std::string s;
      for (auto &a : PN.calls)
        if (a.sec == 2 && a.cls == -4 && a.J == 2) s += " " + std::to_string(a.tag & 0xfff), n++;
      printf("narrow chain calls %d:%s\n", n, s.c_str());
    }
    for (int del = 0; del < 2; del++) {
      P.del = del ? B(F_AF) : 0;
      compile();
      Obj l = mkleaf(1, 4);
      vector<const Call *> cc[NS];
      for (auto &a : PN.calls)
        if (a.cls == -2) cc[(a.sec - 1) / 5].push_back(&a);
      int L = cc[0].size() - 1;
      int tst[][3] = {{0, 3, 4}, {0, 3, 7}, {NS - 1, 4, 3}, {NS - 1, 4, 6},
                      {1, 6, 5}, {0, L, 0}, {NS - 1, L, 6}, {1, L - 5, 5}};
      for (auto &t : tst)
        for (int pa = del; pa < 2; pa++) {
          Cheat e = FORCE(pa);
          u32 q = TB.pos[cc[t[0]][t[1]]->y[t[2]]];
          e.wit = [=](K *W) { W[q] ^= 1; };
          vector<Slot> s(NS);
          s[t[0]] = l;
          char n[99];
          sprintf(n, "%s: unread word %d of coin call %d, slot %d, %s", del ? "control (askF deleted)" : "cheat", t[2],
                  t[1], t[0], pa ? "patched" : "plain");
#if SB > 1
          Step st(s, 5);
#else
          Step st(s[0], s[1], 5);
#endif
          ex(n, acc(st.run(e)), del);
        }
    }
  }
#if SB > 1
  if (part == 2) { // a true list of 1,024 distinct items
    vector<Obj> l;
    for (int i = 0; i < 256; i++) l.push_back(Step({fund(4), fund(4), fund(4), fund(4)}, 4).run());
    puts("leaves");
    while (l.size() > 1) {
      vector<Obj> u;
      for (size_t i = 0; i < l.size(); i += 4) u.push_back(Step({l[i], l[i + 1], l[i + 2], l[i + 3]}, 4).run());
      l.swap(u);
    }
    Obj z = l[0];
    printf("%zu items\n", z.list.size() / 2);
    ex("1,024 distinct items", acc(z), 1);
    {
      Cheat e;
      e.term = 1;
      auto w = packT(Step({z}, 5).run(e).pf);
      printf("%zu B\n", w.size());
      ex("terminal form of it", accept(unpackT(w), z.list, LG.anc(5), 1), 1);
      ex("terminal proof as a node proof", verify(unpackT(w)), 0);
    }
    Obj y = Step({z, fund(4)}, 4).run();
    ex("1,025 items: proof", verify(y.pf), 1);
    ex("1,025 items: validator", acc(y), 0);
    {
      Step s({y}, 4);
      s.keep = [](int i) { return i != 500; };
      ex("control: cut back to 1,024", acc(s.run()), 1);
    }
    Obj y2 = Step({y, fund(4), fund(4), fund(4)}, 4).run();
    for (int i = 0; i < 3; i++) {
      Obj t = Step({y2, fund(4), fund(4), fund(4)}, 4).run();
      y2 = t;
    }
    printf("%zu items\n", y2.list.size() / 2);
    ex("1,037 items: proof", verify(y2.pf), 1);
    ex("1,037 items: validator", acc(y2), 0);
    {
      Obj t = y2;
      t.list.resize(2 * 1036);
      Step s({t}, 4);
      s.keep = [](int i) { return i < 1000; };
      ex("1,037-item child read through 259 cells", acc(s.run(FORCE())), 0);
    }
    Dg f = rd2();
    {
      Step s({z}, 5);
      s.keep = [](int i) { return i < 1000; };
      Obj o = s.run();
      ex("honest cut to 1,000, lifted", acc(o), 1);
      s.extra = {f[0], f[1]};
      ex("cut of the long list gains an item", acc(s.run(FORCE())), 0);
      ex("  patched", acc(s.run(FORCE(1))), 0);
    }
    {
      Obj t = z;
      t.list[2 * 1020] = f[0];
      t.list[2 * 1020 + 1] = f[1];
      Step s({{}, {}, {}, t}, 5);
      s.keep = [](int i) { return i > 1000; };
      ex("item 1,020 replaced while cutting", acc(s.run(FORCE())), 0);
    }
    {
      Step s({z}, 5);
      s.keep = [](int i) { return i > 1000; };
      s.extra = {z.list[6], z.list[7]};
      ex("dropped item listed without its bit", acc(s.run(FORCE())), 0);
    }
    P.del = B(F_VAL) | B(F_NAME);
    compile();
    Obj a = Step({fund(1), fund(2), fund(3), fund(4)}, 4).run();
    for (int i = 0; i < 4; i++) {
      Obj t = up({a, a, a, a}, 9999);
      a = t;
    }
    {
      Step s({a}, 5);
      s.rep = 1;
      s.keep = [](int i) { return i < 1000; };
      s.extra = {f[0], f[1]};
      ex("control (name, val deleted): cut gains an item", verify(s.run(FORCE()).pf), 1);
      Obj t = a;
      t.list[2 * 1020] = f[0];
      Step r({{}, {}, {}, t}, 5);
      r.rep = 1;
      ex("control: item replaced", verify(r.run(FORCE()).pf), 1);
    }
  }
#endif
  printf("%d of %d as expected\n", ok, tot);
}
