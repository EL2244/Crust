// The symbolic interpreter, which writes the program as gates and wiring equations,
// and the fixed point over the groups.
#pragma once
#include "program.h"

enum Ref { wA, wB, wC, wI, wSITE };  // an entry of a linear form: kind << 20 | index
typedef vector<std::pair<i64, K>> LC;
const int GATE_ROWS = 972 + 648;
// gate g lies in row gate_row(g) % M of wire column gate_row(g) / M
static inline int gate_row(int g) { return g < 972 ? g + g / 3 + 1 : M + 2 * (g - 972) + 1; }
struct Program {
  // a product x*y, or a quotient x/y
  struct Gate {
    LC x, y;
    bool quotient;
  };
  vector<Gate> gates;
  vector<std::pair<LC, int>> zeros;  // (V1)-(V4)
  vector<LC> wiring;                 // equations number E_WIRE, E_WIRE + 1, ...
  vector<Site> sites;
  std::map<Site, int> site_index;
  vector<Own> owns;
  vector<int> place;  // the place of each own value in I
  std::map<Own, int> own_index;
  vector<int> hash_b;  // place in I of the weight of a test's second lane
  int find(const Site& s) const {
    auto i = site_index.find(s);
    return i == site_index.end() ? -1 : i->second;
  }
};
static Program PROG[3];
static inline int free_place(int k) { return k < 972 ? k + k / 3 + 1 : 4 * (HL_.tests.size() + k - 972); }
const int I_ONE = NBASE, I_SYM = NBASE + 1, I_DIG = NBASE + 2;  // numbers of the fixed own values

struct Symbolic {
  static const bool scalar = true;
  bool sealed = false;
  struct V {
    LC l;
    V operator+(const V& o) const {
      V r = *this;
      r.l.insert(r.l.end(), o.l.begin(), o.l.end());
      return r;
    }
    V operator*(const K& c) const {
      V r = *this;
      for (auto& p : r.l) p.second *= c;
      return r;
    }
    V operator-(const V& o) const { return *this + o * MINUS1; }
  };
  Program& p;
  std::map<Group, int>& groups;
  static V ref(int kind, int i) { return V{{{kind << 20 | i, K(1)}}}; }
  V own(const Own& k) {
    if (!p.own_index.count(k)) {
      p.own_index[k] = p.owns.size();
      p.place.push_back(free_place(p.owns.size()));
      p.owns.push_back(k);
    }
    return ref(wI, p.place[p.own_index[k]]);
  }
  V site(const Site& s) {
    if (!p.site_index.count(s)) {
      p.site_index[s] = p.sites.size();
      p.sites.push_back(s);
      if (s.kind <= sFIX) groups[{s.page, s.lane, s.kind == sGEO ? s.type : -1}] = 1;
    }
    return ref(wSITE, p.site_index[s]);
  }
  template <class T> V copied_base(T& d, int z, int x) { return d.fix(PA, x_lane(z), 3 * x, fEXT); }
  V public_copy() { return V(); }
  void wire(int kind, int row, const V& x) { p.wiring.push_back((ref(kind, row) - x).l); }
  // While the program is written, a gate's output is named by the gate's number. Equal gates are shared.
  std::map<std::string, int> known;
  static std::string text(const LC& l) {
    return std::string((const char*)l.data(), l.size() * sizeof l[0]) + "|";
  }
  V gate(const V& x, const V& y, bool quotient) {
    auto it = known.emplace(text(x.l) + text(y.l) + "*/"[quotient], p.gates.size());
    if (it.second) p.gates.push_back({x.l, y.l, quotient});
    return ref(quotient ? wA : wC, it.first->second);
  }
  V mul(const V& x, const V& y) { return gate(x, y, false); }
  V mul_low(const V& x, const V& y) { return mul(x, y); }
  V div(const V& n, const V& d) { return gate(n, d, true); }
  void zero(const V& x, int which) { p.zeros.push_back({x.l, which}); }
  // Puts sites, own values and gates in an order that does not depend on the compiler, and wires them.
  void arrange(int fixed) {
    vector<int> site(p.sites.size()), place(M), row(p.gates.size()), depth(p.gates.size());
    int n = 0;
    for (auto& s : p.site_index) site[s.second] = n, p.sites[n] = s.first, s.second = n++;
    n = fixed;
    for (auto& k : p.own_index)
      if (k.second < fixed) place[p.place[k.second]] = p.place[k.second];
      else place[p.place[k.second]] = free_place(n), p.owns[n] = k.first, k.second = n++;
    vector<std::tuple<int, std::string, int>> order;
    vector<std::string> name(p.gates.size());
    auto rename = [&](LC& l, bool gates) {
      for (auto& e : l) {
        int kind = e.first >> 20, i = e.first & 0xfffff;
        if ((kind < wI) == gates) e.first = kind << 20 | (gates ? row[i] : kind == wI ? place[i] : site[i]);
      }
    };
    for (size_t g = 0; g < p.gates.size(); g++) {
      Oracle h(D_SETUP);
      for (LC* l : {&p.gates[g].x, &p.gates[g].y}) {
        rename(*l, false);
        for (auto& e : *l) {
          int i = e.first & 0xfffff;
          if (e.first >> 20 < wI) h.add(name[i].data(), 16), depth[g] = std::max(depth[g], depth[i] + 1);
          else h.add(&e.first, 4);
          h.add(e.second);
        }
        h.add(&p.gates[g].quotient, 1);
      }
      name[g].resize(16), h.get(&name[g][0], 16);
      order.push_back({depth[g], name[g], g});
    }
    std::sort(order.begin(), order.end());
    vector<Program::Gate> sorted;
    for (auto& o : order)
      row[std::get<2>(o)] = gate_row(sorted.size()), sorted.push_back(p.gates[std::get<2>(o)]);
    p.gates = sorted;
    for (size_t g = 0; g < p.gates.size(); g++) {
      auto& t = p.gates[g];
      rename(t.x, true), rename(t.y, true);
      wire(t.quotient ? wC : wA, gate_row(g), V{t.x}), wire(wB, gate_row(g), V{t.y});
    }
    for (auto& z : p.zeros) rename(z.first, false), rename(z.first, true), p.wiring.push_back(z.first);
  }
};
static inline int bit_column(int u) { return 12 * (u / 256) + B0 + u / D % 2; }  // bit lane u < 512

static void write_program(int shape, std::map<Group, int>& groups) {
  Program& p = PROG[shape] = Program();
  Symbolic s{false, p, groups};
  for (int x = 0; x < NBASE; x++) s.own({oBASE, -1, x});
  s.own({oONE, -1}), s.own({oSYM, -1});
  for (int w = 0; w < 5; w++) s.own({oDIG, -1, w});
  Describe<Symbolic> d(s, shape);
  d.run();
  s.arrange(I_DIG + 5);
  // the rows that the quadratic and bilinear sites read
  p.hash_b.assign(HL_.tests.size(), -1);
  for (int u = 0; u < 324; u++) {
    Symbolic::V a, b, c;
    if (u < (int)HL_.tests.size()) {
      auto& t = HL_.tests[u];
      a = d.Ycell(24 + t.a / D, t.a % D);
      if (t.b >= 0) b = d.Ycell(24 + t.b / D, t.b % D);
      if (t.first_b) c = s.own({oHASHB, -1, u}), p.hash_b[u] = c.l[0].first & 0xfffff;
      if (t.b >= 0) s.wire(wC, 4 * u, c);
    }
    s.wire(wA, 4 * u, a), s.wire(wB, 4 * u, b);
  }
  for (int u = 0; u < 648; u++)
    s.wire(wA, M + 2 * u, u < 512 ? d.Ycell(bit_column(u), u % D) : Symbolic::V());
}
static int close_programs() {
  int rounds = 0;
  for (;; rounds++) {
    std::map<Group, int> next;  // lanes that the claims with own weights read
    for (int a = 0; a < 12; a++) next[{PA, a, -1}] = 1;
    for (int a = 28; a < 32; a += 2) next[{PA, a, -1}] = 1;
    for (int a = 0; a < 12; a++) next[{P3, a, -1}] = 1;
    for (int a = 0; a < 10; a++) next[{PT, a, -1}] = 1;
    for (int a = 12; a < 15; a++) next[{PU, a, -1}] = 1;
    for (int s = 0; s < 3; s++) write_program(s, next);
    if (next == GROUPS) break;
    GROUPS = next;
  }
  for (auto& p : PROG) {
    assert(p.gates.size() <= GATE_ROWS && E_WIRE + p.wiring.size() < SLOT_SHIFT);
    assert(p.owns.size() <= M - HL_.tests.size());
  }
  return rounds;
}
