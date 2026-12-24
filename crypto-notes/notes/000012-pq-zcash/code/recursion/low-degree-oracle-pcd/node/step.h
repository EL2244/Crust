// step.h: one step of the node
#pragma once
#include "ledger.h"
#include <set>
static void sortl(VK &l) {
  Dg *p = (Dg *)l.data();
  std::sort(p, p + l.size() / 2);
}
// keep(i) runs over the items of the slots' lists in order, then the items made; items used are taken out; repeats are
// dropped. h = -1: anchor 0 (steps without V), lifted through an empty leaf of any span
static Dg HK = rd2(); // the caller's key for the coins
struct Step {
  Dg key = HK;
  Slot s[NS];
  int h = 0;
  std::function<bool(int)> keep;
  VK extra, w, out;
  bool rep = 0;
  Step(Slot a, Slot b, int h) : h(h) {
    s[0] = a;
    s[1] = b;
  }
  Step(vector<Slot> v, int h) : h(h) {
    for (size_t i = 0; i < v.size(); i++) s[i] = v[i];
  }
  void build() {
    w.clear();
    out.clear();
    for (auto &e : s)
      for (int k = 1; k < 5; k++) w.push_back(e.k == k);
    w.push_back(nw(LG.x));
    put(w, {h < 0 ? Z2 : LG.rt[h], LG.hist(), h < 0 ? Z2 : LG.sp[h]});
    for (auto &e : s) {
      bool l = (e.k == 1 || e.k == 2) && e.h < h;
      w.push_back(l);
      if (l)
        LG.span(h, e.h < 0 ? h : e.h, &w);
      else
        w.insert(w.end(), 12 * P.ad, 0);
    }
    VK t;
    int n = 0, c1 = 0;
    vector<int> en;
    vector<Dg> us;
    for (auto &e : s) {
      if (e.o) t.insert(t.end(), e.o->list.begin(), e.o->list.end());
      t.resize((t.size() + 7) & ~7);
      en.push_back(c1 = t.size() / 8);
      for (auto &u : {e.jn, e.us[0], e.us[1], e.us[2]})
        if (u != Z2) us.push_back(u);
    }
    if (c1 > P.NC) DIE("cap");
    t.resize(8 * P.NC);
    auto pick = [&](Dg d) {
      if (d == Z2) return w.push_back(0);
      auto u = std::find(us.begin(), us.end(), d);
      if (u != us.end()) return us.erase(u), w.push_back(1);
      bool k = !keep || keep(n);
      n++;
      for (size_t j = 0; k && !rep && j < out.size(); j += 2) k = out[j] != d[0] || out[j + 1] != d[1];
      if (k) put(out, {d});
      w.push_back(k);
    };
    for (int i = 0; i <= P.NC; i++) {
      for (int e : en) w.push_back(i == e);
      if (i == P.NC) break;
      w.insert(w.end(), &t[8 * i], &t[8 * i] + 8);
      for (int k = 0; k < 4; k++) pick({t[8 * i + 2 * k], t[8 * i + 2 * k + 1]});
    }
    for (auto &e : s)
      for (int i = 0; i < 2 - JN; i++) pick(e.mk[i]);
    out.insert(out.end(), extra.begin(), extra.end());
    int pad = -(int)(out.size() / 2) & 3;
    for (int k = 0; k < 3; k++) w.push_back(k < pad);
    for (auto &e : s) {
      if (JN) w.push_back(e.jn != Z2);
      for (auto &u : e.us) w.push_back(u != Z2);
    }
    sortl(out);
  }
  Obj go(const Cheat &c = Cheat()) {
    const VK *ss[NS + 1];
    for (int i = 0; i < NS; i++) ss[i] = s[i].o ? &s[i].o->pf : &s[i].w;
    ss[NS] = &w;
    return {prove(key.data(), out, LG.anc(h), ss, c), out, h};
  }
  Obj run(const Cheat &c = Cheat()) {
    build();
    return go(c);
  }
};
// two live slots: with four, each is repeated and round 2 halves
static Step two(Slot a, Slot b, int h) {
  return SB > 1 ? Step({a, a, b, b}, h) : Step(a, b, h);
}
static u32 acc(const Obj &o) { return accept(o.pf, o.list, LG.anc(o.h)); }
// validator's check: the list is what the bodies give, nothing else
static u32 check(const vector<Body> &bs, const VK &pf, int h, int term = 0) {
  VK l;
  for (auto &b : bs) {
    if (!b.shape()) return 1u << F_LEN;
    for (size_t j = 0; j < b.A.size(); j++)
      if (JN)
        put(l, {b.itemVS(j)});
      else
        put(l, {b.itemV(j), b.itemS(j)});
  }
  sortl(l);
  return accept(pf, l, LG.anc(h), term);
}
// block checks for a block with one proof (issuance, room and header are not checked); returns the rule that fails
struct Node {
  u64 h, pool = 0;
  u32 branch = 1;
  std::set<Dg> ids;
  std::set<std::pair<int, Dg>> F;
  const char *block(const vector<Body> &bs, const VK &pf, int a, int term = 0) {
    Node s = *this;
    for (auto &b : bs) {
      __int128 v = (int64_t)b.vbal;
      if (s.ids.count(b.id)) return "lnOnce";
      if (v < 0 && b.id == Z2) return "lnFund";
      if (v + b.fee > s.pool) return "lnPool";
      s.pool -= v + b.fee;
      if (b.id != Z2) s.ids.insert(b.id);
    }
    if (a < 0 || a >= (int)LG.an.size()) return "known";
    for (auto &b : bs) {
      if (!b.shape() || b.n > 4095) return "count";
      std::set<Dg> d(b.tg.begin(), b.tg.end());
      d.insert(b.cmc);
      if ((int)d.size() != 2 * b.n + 1) return "nodup";
      if (b.vbal + VMAX > 2 * VMAX) return "vbal";
      if (b.branch != branch) return "branch";
      if (b.expiry && h > b.expiry) return "expiry";
      if (h >> 12 > (u64)b.e + 1) return "age";
      if (b.e < 0 || b.e > LG.x || (u64)b.e > h >> 12) return "idx";
    }
    for (auto &b : bs)
      for (int i = 0; i < b.n; i++) {
        for (int k = 0; k < 2; k++)
          if (s.F.count({b.e + k, b.tg[2 * i + k]})) return k ? "p1" : "p0";
        int k = (h >> 12) - b.e;
        s.F.insert({b.e + k, b.tg[2 * i + k]});
      }
    if (check(bs, pf, a, term)) return "proof";
    *this = s;
    h++;
    return "accept";
  }
};
static const u64 KIVK = SB > 1 ? 0xc7ca6244c8119458ULL : 0x88f8ab225602bf4aULL; // low word of ivk at 11 layers
static Slot fund(int i) { return Tx({}, rd2(), 1000, 10, i).V; }
static Obj mkleaf(int i, int h, const Cheat &c = Cheat()) {
  Slot a = fund(i);
  return Step(a, fund(h), h).run(c);
}
static Obj merge(const Obj &a, const Obj &b, int h, const Cheat &c = Cheat()) { return Step(a, b, h).run(c); }
// world: accounts 1-of-1 and 2-of-3; notes 0,1 (and 4,5) born in the current epoch, 2 born 'age' epochs ago, 3 spent in
// epoch x-2
static Acct AC_[2];
static Note NT_[6];
static vector<Note> XN;
static void world(int x, int age, int nb, int nx = 0) {
  LG = Ledger();
  if (AC_[0].k.empty()) AC_[0].gen(1, 1), AC_[1].gen(2, 3);
  for (int i = 0; i < 6; i++)
    NT_[i] = Note(), NT_[i].mint(AC_[i / 4].avk, 5000 + i, (u64)(i == 2 || i == 3 ? x - age : x) << PB | i);
  XN.assign(nx, Note());
  for (int i = 0; i < nx; i++) XN[i].mint(AC_[0].avk, 3000 + i, (u64)(i % 16 == 5 ? x - 4 : x) << PB | (100 + i));
  for (int f = 0; f < x; f++) {
    vector<Dg> z(20 + f % 50);
    for (auto &d : z) d = rd2();
    if (f == x - 2) z[0] = NT_[3].nf(f);
    LG.file(z);
  }
  LG.blocks(nb);
}
static void shape() {
  if (P.nl == 11 && (u64)IVK[0] != KIVK) DIE("ivk differs from the known answer");
  int w = 0;
  auto &t = TB;
  for (auto &o : PT.ops) w += o.t == IN ? 1 : o.t == PLACE ? 8 : 0;
  printf("format: n1 %d G %d k0 %d t %d t1 %d NT %d; proof %d B; calls child %u V %u S %u reads %u, free cells %d; "
         "words of %u: %u %u %u %u, free %u; rows %u %u %u %u, common %u, global %u; slots %dx%u+%u; entries %u (%u "
         "with k); cap %d\n",
         P.n1, P.G, P.k0, P.t, P.t1, P.NT, 16 * w, t.kc[1], t.kc[2], t.kc[3], t.kc[4], t.nfree, t.pool, t.kw[1],
         t.kw[2], t.kw[3], t.kw[4], t.nwords, t.kr[1], t.kr[2], t.kr[3], t.kr[4], t.kr[0], t.kr[5], NS, t.ns, t.ng,
         t.nent, t.nk, 4 * (P.NC + 1 - NS));
}
