// Counts of the program, and tests of (P1) to (P4), (S1) and (S2). The argument "probes" leaves out
// the degrees, which take most of the time.
#include "faults.h"
#include "test_util.h"
#include <set>

static const char* NAME[3] = {"LL", "NL", "NN"};
static Oracle coins(D_TEST);
// degree of the polynomial with the values v at 0, 1, 2, ..., by repeated differences
static int degree(KV v) {
  for (int d = 0; !v.empty(); d++) {
    bool zero = true;
    for (auto& x : v) zero &= x.z();
    if (zero) return d - 1;
    for (size_t i = 0; i + 1 < v.size(); i++) v[i] = v[i + 1] - v[i];
    v.pop_back();
  }
  return 1 << 30;
}
// the exponents of a sparse polynomial from its values at 1, g, g^2, ... (Berlekamp-Massey)
static vector<int> exponents(const KV& s, const K& g) {
  KV c = {K(1)}, b = {K(1)};
  K last(1);
  size_t L = 0, m = 1;
  for (size_t n = 0; n < s.size(); n++, m++) {
    K d;
    for (size_t i = 0; i <= L && i < c.size(); i++) d += c[i] * s[n - i];
    if (d.z()) continue;
    KV t = c;
    K f = d * kinv(last);
    c.resize(std::max(c.size(), b.size() + m));
    for (size_t i = 0; i < b.size(); i++) c[i + m] -= f * b[i];
    if (2 * L <= n) L = n + 1 - L, b = t, last = d, m = 0;
  }
  vector<int> e;
  K x(1), gi = kinv(g);
  for (int k = 0; k < 17000; k++, x *= gi) {
    K v;
    for (size_t i = c.size(); i--;) v = v * x + c[i];
    if (v.z()) e.push_back(k);
  }
  if (e.size() != L || 2 * L + 4 > s.size()) e = {-1};
  return e;
}
static void static_facts(int shape) {
  const Program& p = PROG[shape];
  // what each wire depends on: 1 a quotient, 2 a site outside m_1, 4 r, 8 xi, 16 a geometric site
  vector<int> dep[3], at(M, -1);
  for (auto& d : dep) d.assign(2 * M, 0);
  for (size_t i = 0; i < p.owns.size(); i++) at[p.place[i]] = i;
  auto of = [&](const LC& l) {
    int d = 0;
    for (auto& e : l) {
      int kind = e.first >> 20, i = e.first & 0xfffff;
      if (kind == wSITE) {
        auto& s = p.sites[i];
        d |= ((s.kind <= sFIX ? s.page != PA : s.kind >= sQH) ? 2 : 0) | (s.kind != sFIX ? 16 : 0);
      } else if (kind == wI) {
        auto& k = p.owns[at[i]];
        d |= k[0] == oRINV || k[0] == oRHO || (k[0] == oBASE && (k[2] == bR || k[2] == bRM)) ? 4
             : k[0] == oXI                                                                   ? 8
                                                                                             : 0;
      } else d |= dep[kind][i];
    }
    return d;
  };
  int quot = 0, in_r = 0, in_xi = 0, bad2 = 0, v1 = 0, bad3 = 0;
  for (size_t g = 0; g < p.gates.size(); g++) {
    int x = of(p.gates[g].x), y = of(p.gates[g].y), r = gate_row(g);
    if (!p.gates[g].quotient) {
      dep[wC][r] = x | y;
      continue;
    }
    quot++, in_r += y >> 2 & 1, in_xi += y >> 3 & 1, dep[wA][r] = x | y | 1;
    bad2 += ((x | y) & 1) || (y & 2) || (y & 12) == 0 || (y & 12) == 12;
  }
  for (auto& z : p.zeros) {
    if (z.second < 4) bad2 += of(z.first) & 1;
    if (z.second == 1) v1++, bad3 += (of(z.first) & 18) != 0;
  }
  std::set<int> copied;
  for (auto& s : p.sites)
    if (s.kind == sGEO && s.page >= P3) {
      if (s.type >= gLANE16 && s.type < gR) copied.insert(s.type);
      else bad3 += s.type != gXIK && s.type != gXINVK;
    }
  printf("%s: %zu gates of %d, %zu wiring equations (exponents %d to %zu), %zu places of I, %zu sites\n",
         NAME[shape], p.gates.size(), GATE_ROWS, p.wiring.size(), E_WIRE, E_WIRE + p.wiring.size() - 1,
         p.owns.size() + HL_.tests.size(), p.sites.size());
  printf("  (P2) %d quotients, %d divisors in r, %d in xi, violations %d\n", quot, in_r, in_xi, bad2);
  printf("  (P3) %zu copied pairs read, %d equations (V1), violations %d\n", copied.size(), v1, bad3);
  // two equations for a gate, (V1) to (V4), three for a row with an XOR test, two for the other
  // rows of the hash tests, and one for a row of the bit test
  size_t zeros = 2 * shape + (8 - 3 * shape) + 2;
  failures += bad2 + bad3 + (in_xi > 16) + (v1 != 2 * shape) + (copied.size() != 2 * shape) +
              (p.zeros.size() != zeros) +
              (p.wiring.size() != 2 * p.gates.size() + zeros + 232 + 2 * 324 + 648);
}
struct Keep : FoldHooks {
  Columns* C;
  void columns(Columns& c, NodeBody&) override { C = &c; }
};
static NodeRecord R;
static NodeBody Bd;
static Columns* C;
static vector<int> support(int values = 44) {  // the exponents of tau in Sigma(Phi) - C_0
  static K f[3 * M];
  static Native nat;
  static FV cfT(16 * M);
  K g(7, 11, 13), t(1);
  KV s;
  NodeRecord n = R;
  FV f_sent = Bd.cf[2];
  for (int j = 0; j < values; j++, t *= g) {
    n.c.tau = t;
    Powers p(n.c, tau_count(n.id));
    Point x(p, n.r);
    sum_polynomial(n.id, p, Bd, *C, f);
    for (int a = 0; a < 9; a++) Bd.cf[2][a] = f[a / 3 * M].a[a % 3];
    own_values(n, p, x), nat.run(n, Bd, cfT.data());
    s.push_back(nat.constant);
  }
  Bd.cf[2] = f_sent;
  return exponents(s, g);
}
static std::string ranges(const vector<int>& e) {  // such as "1 3-7"
  std::string s;
  for (size_t i = 0, j; i < e.size(); i = j) {
    for (j = i + 1; j < e.size() && e[j] == e[j - 1] + 1;) j++;
    s += (i ? " " : "") + std::to_string(e[i]) + (j > i + 1 ? "-" + std::to_string(e[j - 1]) : "");
  }
  return s;
}
struct Cell {  // a digit or bit, a field value, or a digit with the value that it belongs to
  i16* cell;
  u64* value = 0;
};
// Alters the cells, and compares the exponents at which this shows with the wanted ones. A "w" stands
// for exponents of the wiring of slot z, and an "h" for exponents of the hash equations.
static void probe(const char* what, const std::string& want, const vector<Cell>& cells, int z = -1,
                  int more = 0, std::function<vector<int>(int)> read = support) {
  auto alter = [&](int back) {
    for (auto& c : cells) {
      int d = c.cell ? (*c.cell ^ 1) - *c.cell : back ? -1 : 1;
      if (c.cell) *c.cell ^= 1;
      if (c.value) *c.value = ad(*c.value, fq(d));
    }
  };
  alter(0);
  vector<int> all = read(44 + 2 * more), e;
  alter(1);
  bool wire = false, hash = false;
  for (int x : all)
    if (x >= E_HASH) hash = true;
    else if (z >= 0 && x >= SLOT_SHIFT * z + E_WIRE && x <= SLOT_SHIFT * z + 3600) wire = true;
    else e.push_back(x);
  std::string got = ranges(e) + (wire ? e.empty() ? "w" : " w" : "") + (hash ? " h" : "");
  printf("  %-44s %s%s\n", what, got.c_str(), got == want ? "" : ("  WRONG, not " + want).c_str());
  failures += got != want, fflush(stdout);
}
static std::string shifted(std::set<int> e, int z) {
  vector<int> v;
  for (int x : e) v.push_back(x + SLOT_SHIFT * z);
  return ranges(v);
}
// Cells of a node slot's bit columns that meet one claim each: half 0 or 1 of every such row.
static void bit_cells(i16* b0, i16* b1, int child, int half, bool sealed, vector<Cell>& c, std::set<int>& e) {
  auto add = [&](i16* col, int row, int lane, int exponent) {
    c.push_back({col + row * D + lane}), e.insert(exponent);
  };
  int lane = 64 * half + 3;
  for (int k = 0; k < 3; k++) add(b0, nK2 + 5 * k, lane, eB2 + k), add(b0, nK3 + 2 * k, lane, eB3 + k);
  add(b0, nPS + 59 * half, lane, eWP), add(b0, nOS + 11 * half, lane, eWO);
  if (!sealed) add(b0, nES + 3 * half, lane, eWE);
  for (int g = 0; g < 24; g++) {
    if (node_slot(child, g / 12) && g % 12 >= 7) continue;
    if (g % 2 == half) add(g_col(g / 2) ? b1 : b0, g_row(g / 2) + 26 * half, lane, eG + g / 2);
    add(b0, nSL + g, 26 * half, eSL + g);
  }
  for (int z = 0; z < 2; z++)
    for (int n = 0, nd = node_slot(child, z); n < (nd ? 6 : 8); n++)
      add(b1, nV + 208 * z + 26 * n + (nd && n ? 4 : 0) + half * (nd && !n ? 29 : 25), lane, eVR + 8 * z + n);
}
static void fold_for_probes(Object o, vector<int> pick) {
  Keep k;
  MergeStats st;
  fold_tops(o, pick, st, &k);
  C = k.C, R = *o.tops[0]->rec;
  parse_node(R.id.shape, o.bodies[0].data(), o.bodies[0].size(), Bd);
}
static void random_body(NodeBody& b) {
  for (auto& v : b.cf)
    for (auto& x : v) x = coins.field();
  for (auto& x : b.mc) x = coins.below(64, 1) - 32;
}
int main(int ac, char**) {
  setup_all();
  printf("%zu groups; %d hash lanes, %zu tests, %zu word equations (exponents %d to %zu)\n", GROUPS.size(),
         HL_.lanes, HL_.tests.size(), HL_.eqs.size(), E_HASH, E_HASH + HL_.eqs.size() - 1);
  failures += HL_.eqs.size() != 244 || HL_.tests.size() != 283;
  for (int s = 0; s < 3; s++) static_facts(s);

  puts("(P1) exponents of tau at which altered cells show; leaf 1 of slot 0 owns 128 to 156");
  Object seven = leaves(0, 7), node = leaves(0, 12);
  Object o = seven;
  o.tops.push_back(load_leaf(7).tops[0]), o.bodies.push_back(load_leaf(7).bodies[0]);
  fold_for_probes(o, {0, 1, 2, 3, 4, 5, 6, 7});
  auto cell = [&](int col, int row, int lane) { return Cell{C->col[col] + row * D + lane}; };
  auto digit = [&](int col, int row, int a) {
    return Cell{C->col[col] + row * D + 8 * a, &C->vals[col][16 * row + a]};
  };
  auto own = [&](int lane, int k) { return Cell{0, &Bd.a(lane, k)}; };
  probe("no change", "", {});
  probe("Z_0, data row", "1 128-130", {cell(Z0, 4 * 20 + 1, 9)});
  probe("Z_1, mask row", "2 128-129", {cell(Z1, 4 * 17 + 1, 9)});
  probe("Z_2, sign row", "128-130 135", {cell(Z2, 4 * 315 + 1, 1)});
  for (int i : {4 * 316, 4 * 322 + 3})
    probe("Z_0, index 316 of leaf 0 or 322 of leaf 3", i % 4 ? "1 5 258" : "1 5 66", {cell(Z0, i, 9)});
  probe("Z_x, blinder row, low", "3 128 130", {cell(ZX, ZX_BL + 78 + 3, 9)});
  probe("Z_x, blinder row, top", "4 128 130", {cell(ZX, ZX_BL + 78 + 60, 9)});
  probe("Z_x, error row, top", "4 128", {cell(ZX, ZX_ERR + 33 + 25, 9)});
  probe("Z_x, unused row", "3", {cell(ZX, 3, 9)});
  typedef std::tuple<const char*, const char*, int> Row;
  for (auto [what, want, row] :
       {Row{"page, t_2", "128 132 134", row_t(2, 3)}, Row{"page, G_2", "131-132 134", PG_G + 4},
        Row{"page, nonce", "132 134", PG_N1}, Row{"page, t_0", "128 134", PG_T0},
        Row{"page, u_{3,7}", "15 129 134", row_u(3, 7)}, Row{"page, h_22", "130-131 134", row_h(2, 2, 1)},
        Row{"page, unused row", "134", 1200}})
    probe(what, want, {digit(PG + 1, row, 0)});
  for (auto [what, want, row] : {Row{"bit of the first prehash", "132 138 142", R_PRE + 288 + 40},
                                 Row{"bit of the second prehash", "133 139", R_PRE + 432 + 3},
                                 Row{"bit of o_1", "138-140 144", R_O + 32 + 7}})
    probe(what, want, {cell(B0, row, 65)});
  for (auto [what, want, a] : {Row{"quotient lane 0", "128", 0}, Row{"quotient lane 1", "128 132 138-139", 1},
                               Row{"quotient lane 3", "129", 3}, Row{"quotient lane 4", "129 140-141", 4},
                               Row{"quotient lane 6", "130", 6}})
    probe(what, want, {digit(U0, 5, 8 + a)});
  probe("message bit of a hash call", "140 146 h", {cell(24, 32 * 5 + 20, MSG_LANE + 2)});
  probe("output bit of a hash call", "152", {cell(24 + HL_.out_lane / D, 32 * 7 + 3, HL_.out_lane % D)});
  for (auto [what, want, x] : {Row{"copy of tau", "130", X_TAU}, Row{"copy of kappa", "130", X_KAPPA},
                               Row{"copy of xi", "130", X_XI}, Row{"copy of nu^-2", "130", X_NUINV + 1},
                               Row{"copy of the right side of (L4)", "131", X_L4}})
    probe(what, want, {own(x_lane(0, 1), x_off(1, 0) + 3 * x)});
  probe("copy of c_3", "128-130", {own(x_lane(0, 1), x_off(1, 3) + 5)});
  probe("copy of an x_I", "129", {{&Bd.mc[600 * D + 16 + 14]}});
  for (int z = 0; z < 2; z++)
    for (int half = 0; half < 2; half++) {  // one cell for each claim
      vector<Cell> c;
      std::set<int> e;
      int j = 12 * z, lane = 64 * half + 3;
      auto add = [&](Cell x, int exponent) { c.push_back(x), e.insert(exponent); };
      for (int a = 0; a < 42; a++) add(cell(j + B0 + a / 21, win_row(a % 21) + 20 * half, lane), 10 + a);
      for (int g = 0; g < 12; g++)
        add(own((j + g) / 2, g_off(g) + 127 * half), g < 4 ? 1 + g : leaf_exp(g % 4, g < 8 ? kACP : kAC2));
      for (int n = 0; n < 4; n++) {
        int bits = j + B0 + n / 2;
        for (int k = 0, h = 2 * (n % 2); k < 2; k++, h++) {
          add(cell(bits, lK2 + 5 * h, lane), leaf_exp(n, kB2 + k));
          add(cell(bits, lK3 + 2 * h, lane), leaf_exp(n, kB3 + k));
          add(cell(bits, lPS + 12 * h + 11 * half, lane), leaf_exp(n, kWP + k));
          add(cell(bits, lOS + 4 * h + 3 * half, lane), leaf_exp(n, kWO + k));
        }
        add(cell(bits, lES + 4 * (n % 2), lane), leaf_exp(n, kWE));
        for (int w = 0; w < 9; w++)
          add(own(x_lane(z, n), x_off(n, 0) + 3 * X_DIG + w), leaf_exp(n, kOUT + w));
        add(own(x_lane(z, n), x_off(n, 0) + 3 * X_L4 + half), leaf_exp(n, kL4));
        int quotients = 8 * (n % 2);
        add(digit(j + U0 + n / 2, 7 + n, quotients), leaf_exp(n, kT));
        add(digit(j + U0 + n / 2, 7 + n, quotients + 2 + half), leaf_exp(n, kU));
        add(digit(j + U0 + n / 2, 7 + n, quotients + 5 + 2 * half), leaf_exp(n, kF));
        add(own(j + PG + n, 383 * half), leaf_exp(n, kPRE2));
      }
      probe("a cell for each claim but 5 and 64(n+1)+4", shifted(e, z), c, -1, e.size());
    }
  probe("page, nonces of the four leaves in slot 1", "8260 8262 8324 8326 8388 8390 8452 8454",
        {digit(12 + PG, PG_N1, 0), digit(13 + PG, PG_N1, 0), digit(14 + PG, PG_N1, 0),
         digit(15 + PG, PG_N1, 0)});
  puts("  a node slot owns 1 to 5, 7 to 86 and the wiring exponents w");
  o = node;
  o.tops.push_back(node.tops[0]->child[0]), o.bodies.push_back(leaves(0, 8).bodies[0]);
  fold_for_probes(o, {0, 1});
  probe("no change", "", {});
  for (int z = 0; z < 2; z++) {
    int j = 12 * z;
    auto one = [&](const char* what, std::set<int> e, bool wire, Cell c, int more = 0) {
      probe(what, shifted(e, z) + (wire ? e.empty() ? "w" : " w" : ""), {c}, z, more);
    };
    one("Z_1", {2, 3, 5, 77}, 0, cell(j + Z1, 77, 9));
    one("M_c", {5, 80}, 1, cell(j + MC, 77, 30));
    one("T", {4}, 1, digit(j + TC, 77, 8));
    one("bit of a prehash", {10, 13}, 0, cell(j + B0, 500, 9));
    one("bit of o_1", {12, 13, 15, 19}, 0, cell(j + B0, R_O + 7, 9));
    one("gate input", {84}, 1, digit(j + U0, 201, 0));
    one("gate output", {84}, 1, digit(j + U0, 201, 6));
    one("unused gate row in the second column", {85}, 0, digit(j + U1, 201, 6));
    one("quotient lane 12", {1, 3}, 0, digit(j + U0, 9, 12));
    one("quotient lane 13", {2, 12, 13, 14}, 0, digit(j + U0, 9, 13));
    one("quotient lane 14", {15, 16, 17}, 0, digit(j + U0, 9, 14));
    one("I, the symbol", {5}, 0, digit(j + U0, free_place(I_SYM), 9));
    one("I, the place of 1", {86}, 1, digit(j + U0, free_place(I_ONE), 9), 150);
    one("I, a base", {83}, 0, digit(j + U0, free_place(bA), 9));
    one("I, a hash weight", {}, 1, digit(j + U0, 40, 9));
    for (int w = 0; w < 5; w++)
      one("I, a digest word", {21}, 0, digit(j + U0, free_place(I_DIG + w), 9 + w % 3));
    one("copy of psi", {3}, 0, {&Bd.mc[row_psi1(3) * D + 64 * z]});
    for (int half = 0; half < 2; half++) {
      vector<Cell> c;
      std::set<int> e;
      bit_cells(C->col[j + B0], C->col[j + B1], R.id.child[z], half, false, c, e);
      for (int k = 0; k < 7; k++) c.push_back(own((j + k) / 2, g_off(k) + 127 * half)), e.insert(eAC + k);
      for (int k = 0; k < 5; k++) c.push_back(own(j + MA + k, 383 * half)), e.insert(ePRE + k);
      c.push_back(own(j + half, 1023 * half)), e.insert(eT);
      probe("a cell for each claim with own weights", shifted(e, z), c, z, e.size());
    }
  }
  puts("(S1) exponents at which altered cells show in the sealed claims");
  struct Table : SealHooks {
    Columns* C;
    ClearPart clear;
    void table(Columns& c, ClearPart& p) override { C = &c, clear = p; }
  } sealed;
  seal_node(R, Bd, &sealed);
  C = sealed.C;
  auto seal_value = [&](const ClearPart& clear, const SealRho& rho, i16* const* W, size_t* count = 0) {
    SealClaims c = sealed_claims(R, clear, rho);
    vector<KV> v(c.forms.size(), KV(M));
    for (size_t k = 0; k < v.size(); k++) contract(W[c.forms[k].col], c.forms[k].pi, v[k].data());
    K s = c.constant;
    for (auto& e : c.terms) {
      if (e.k2 >= 0)
        for (int i = 0; i < M; i++) e.weight[i] *= v[e.k2][i];
      s += dot_ext(e.weight.data(), v[e.k1].data(), M);
    }
    if (count) count[0] = c.forms.size(), count[1] = c.terms.size();
    return s;
  };
  auto seal_support = [&](int values) {
    K g(7, 11, 13), t(1);
    KV s;
    for (int j = 0; j < values; j++, t *= g)
      s.push_back(seal_value(sealed.clear, {t, R.c.xi, R.c.sigma, R.c.nu, R.c.kappa}, C->col));
    return exponents(s, g);
  };
  auto sp = [&](const char* what, const std::string& want, const vector<Cell>& c, int more = 0) {
    probe(what, want, c, 0, more, seal_support);
  };
  sp("no change", "", {});
  sp("Z_0", "1-3 76", {cell(Z0, 77, 9)}), sp("Z_1", "1-3 77", {cell(Z1, 77, 9)});
  sp("M_c", "9 80 w", {cell(MC, 77, 30)}), sp("T", "4 w", {cell(TC, 77, 64)});
  sp("bit of a prehash", "10 13", {cell(B0, 500, 9)}),
      sp("bit of o_1", "12-13 15 19", {cell(B0, R_O + 7, 9)});
  sp("gate outputs", "84-85 w", {cell(U0, 201, 48), cell(U1, 201, 48)});
  sp("quotient lanes", "2-3 12-17", {cell(U0, 9, 96), cell(U0, 9, 104), cell(U0, 9, 112)});
  for (int k = 0; k < 8; k++)
    sp("a clear base", k % 2 ? "83" : "83 w", {{0, &sealed.clear.base[k].a[k % 3]}}, 40);
  for (int half = 0; half < 2; half++) {
    vector<Cell> c;
    std::set<int> e;
    bit_cells(C->col[B0], C->col[B1], R.id.shape, half, true, c, e);
    for (int k = 0; k < 7; k++) c.push_back(cell(AUX, AUX_G + 8 * k + 7 * half, 64)), e.insert(eAC + k);
    for (int k = 0; k < 5; k++) c.push_back(cell(AUX, AUX_PRE + 24 * k + 23 * half, 64)), e.insert(ePRE + k);
    c.push_back(cell(AUX, 63 * half, 64)), e.insert(eT);
    sp("a cell for each claim with own weights", shifted(e, 0), c, e.size());
  }
  {
    vector<Cell> c;
    for (int k = 0; k < 7; k++) c.push_back({(i16*)&sealed.clear.norm[k]});
    for (int k = 0; k < 3; k++) c.push_back({(i16*)&sealed.clear.e[k][31 * (k % 2)]});
    sp("the clear norms and e_n", "15-17 76-82", c);
  }
  if (ac > 1) return finish();

  puts("(P4) degrees, with random pages and hence false copies");
  static Native nat;
  static NodeBody rb;
  static FV cfT(16 * M);
  for (int shape : {LL, NN}) {
    NodeRecord n;
    n.id.shape = shape, n.id.child[0] = NL, n.id.child[1] = NL;
    random_body(rb);
    for (auto& x : cfT) x = coins.field();
    n.r = coins.ext(), n.a = coins.ext();
    K a[5], d[5];
    for (int i = 0; i < 5; i++) a[i] = coins.ext(), d[i] = coins.ext();
    KV phi, c0;
    for (int t = 0; t < 20200; t++) {  // along a random line through the space of rho_1
      n.c = {a[0] + d[0].s(t), a[1] + d[1].s(t), a[2] + d[2].s(t), a[3] + d[3].s(t), a[4] + d[4].s(t)};
      Powers p(n.c, tau_count(n.id));
      Point x(p, n.r);
      own_values(n, p, x), nat.run(n, rb, cfT.data());
      K clear = kpw(n.c.xi, 320);
      for (int b = 0; b < 8 && shape == LL; b++)
        clear *= rb.x(x_lane(b / 4, b % 4), x_off(b % 4, 0) + 3 * X_XI) - n.c.xi;
      phi.push_back(nat.difference * clear), c0.push_back(nat.constant * clear);
    }
    int dp = degree(phi), dc = degree(c0);
    printf("  %s: xi^320 times %d divisors: degree %d for Phi(r) and %d for C_0 (2^14.3 = 20171)\n",
           NAME[shape], shape == LL ? 8 : 0, dp, dc);
    failures += dp > 20171 || dc > 20171;
  }
  for (int shape = 0; shape < 3; shape++) {
    NodeRecord n;
    n.id.shape = shape, n.id.child[0] = NN, n.id.child[1] = LL;
    n.c = {coins.ext(), coins.ext(), coins.ext(), coins.ext(), coins.ext()}, n.a = coins.ext();
    random_body(rb);
    std::fill(rb.cf[2].begin(), rb.cf[2].end(), 0);
    static Col W[P];
    for (auto& w : W) {
      w.resize(N + 64);
      for (auto& x : w) x = coins.below(64, 1) - 32;
    }
    Powers p(n.c, tau_count(n.id));
    const Program& pr = PROG[shape];
    int shift = 0;  // the divisors b Y^-i - 1 are cleared by Y^i
    for (int z = 0; z < shape; z++) {
      shift += 256;
      for (int y = gXI; y < NGEO; y++) shift += GEO[y].stride;
    }
    KV phi, div;
    K r0 = coins.ext();
    for (int t = 0; t < 5200; t++) {
      n.r = r0 + K(t);
      Point x(p, n.r);
      for (int j = 0; j < P; j++) {
        K y[D];
        yeval(W[j].data(), x.L.data(), y);
        for (int l = 0; l < 3 * D; l++) rb.m3(j, l) = y[l / 3].a[l % 3];
      }
      table_page(x.L, cfT.data()), own_values(n, p, x), nat.run(n, rb, cfT.data());
      K d = x.pr[shift];
      for (size_t g = 0; g < pr.gates.size(); g++)
        if (pr.gates[g].quotient) d *= nat.w[wB][gate_row(g)];
      div.push_back(d), phi.push_back(d * nat.difference);
    }
    int a = degree(div), b = degree(phi);
    printf("  %s: d(Y) of degree %d; d Phi of degree %d = %d + %d (3m = %d)\n", NAME[shape], a, b, a, b - a,
           3 * M);
    failures += a > 2150 || b - a >= 3 * M;
  }
  {  // the sealed claims on a random table, along a random line through the space of their challenges
    static Col W[13];
    for (auto& w : W) {
      w.resize(N + 64);
      for (auto& x : w) x = coins.below(64, 1) - 32;
    }
    ClearPart clear;
    for (auto& x : clear.base) x = coins.ext();
    coins.get(clear.e, sizeof clear.e), coins.get(clear.norm, sizeof clear.norm);
    K a[5], d[5];
    for (int i = 0; i < 5; i++) a[i] = coins.ext(), d[i] = coins.ext();
    KV pi;
    size_t count[2];
    i16* cols[13];
    for (int j = 0; j < 13; j++) cols[j] = W[j].data();
    for (int t = 0; t < 6000; t++) {
      SealRho rho = {a[0] + d[0].s(t), a[1] + d[1].s(t), a[2] + d[2].s(t), a[3] + d[3].s(t),
                     a[4] + d[4].s(t)};
      pi.push_back(seal_value(clear, rho, cols, count) * kpw(rho.xi, 320));
    }
    int deg = degree(pi);
    failures += deg >= 8192 || count[0] > MAX_FORMS;
    size_t places = 0;
    for (int j = 0; j < 13; j++) places += SEAL_SHAPE.rows[j] * SEAL_SHAPE.width[j];
    printf(
        "(S1), (S2) top of shape %s: xi^320 Pi_s has degree %d (2^13 = 8192); %zu forms, %zu terms; %d bit "
        "rows, %zu places\n",
        NAME[R.id.shape], deg, count[0], count[1], SEAL_SHAPE.rows[B0] + SEAL_SHAPE.rows[B1], places);
  }
  return finish();
}
