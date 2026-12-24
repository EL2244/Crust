// Reads the circuit that setup records, with plain loops of its own, for Condition (T) of Appendix G, Section 3.
//   tables structure   checks the layout, and compares the decider's fast routines with the plain ones
//   tables cases       solves the constraints from their free variables, at random values and at those of honest proofs,
//                      and prints the values for verifier.py
//   tables without K   does the same at random values, with check number K deleted from the circuit
#include "circuit.h"

// Record the label of every check that the common circuit writes. Other product rows define a wire or belong to a rule.
static int label[NX];
static std::vector<F> native;  // what each check leaves over when the verifier runs on values
static inline void must_logged(int ck, W a, W b, W c) {
  if (!B.rec && on(ck)) native.push_back(a.v() * b.v() - c.v());
  if (B.rec && B.st < 0 && on(ck)) {
    if (B.hf == 0 && B.n1[0] == PR) std::fill(label, label + NX, -1);
    label[B.n1[B.hf]] = ck;
  }
  must(ck, a, b, c);
}
static inline void musteq_logged(int ck, W a, W b) { must_logged(ck, W0, W0, a - b); }
#define must must_logged
#define musteq musteq_logged
#include "driver.h"
#include <unistd.h>

static int failures, groups[2];
static void report(const char* what, bool ok) { printf("%-4s %s\n", ok ? "ok" : "FAIL", what); failures += !ok; }
static u64 counter;
static F random_word() { return hashF("fold-check", counter++); }

// An assignment: 92 lanes of committed cells, 40 virtual lanes and the free lanes.
static F cell[NR][S], virt[NID][NR], freelane[NXL * LS], slot_value[NXE], node[1 << 18];
static F& input(int e) { return cell[e >> 1][12 + (e & 1)]; }
static F& sbox_cell(int half, int h, int k) { return cell[16 * h + (k & 31) / 2][16 + 6 * half + 2 * (k >> 5) + (k & 1)]; }
static bool in_permutation(int row, int lane) { return lane >= 16 && lane < SE && B.act[128 * ((lane - 16) / 6) + row / 16]; }

static F variable(int row, int lane) {
  if (lane < S) return cell[row][lane];
  F s = F0;  // the readings of cells 0-61 and 62-63 in a row of Q
  for (int u = lane == S ? 61 : 63; u >= (lane == S ? 0 : 62); u--) s = s + s + cell[row][SE + u];
  return s;
}
static F linear(const Nd& n, const F* o, const F* c) {
  switch (n.op) {
    case O_ADD: return o[n.a] + o[n.b];
    case O_SUB: return o[n.a] - o[n.b];
    case O_DBL: return o[n.a] + o[n.a] + o[n.b];
    case O_M5: return fu(5) * o[n.a] + o[n.b];
    case O_CM: return o[n.a] * c[n.c];
    case O_CMA: return o[n.a] * c[n.c] + o[n.b];
    case O_CA: return o[1] * c[n.c] + o[n.a];
  }
  abort();
}
// The rules' tables, added up: each writes linear forms in its own virtual and free lanes into the slots that the common rows read.
static void rule_tables() {
  static F block[NMX], o[SBN + 2064];
  for (auto& m : MC) m.fw(block + m.o, freelane);
  std::fill(slot_value, slot_value + NXE, F0);
  for (int id = 0; id < NID; id++) {
    const Stp& s = SR[id];
    int w = w8(s);
    o[0] = F0;
    for (int i = 0; i < w; i++) o[1 + i] = virt[id][i];
    for (size_t i = 0; i < s.nd.size(); i++) {
      Nd n = s.nd[i];
      if (n.op == O_EXT) n.op = O_CMA;
      o[w + 1 + i] = n.op == O_LV ? freelane[n.b * LS + n.a] : n.op == O_MX ? block[n.a] : linear(n, o, s.cs.data());
    }
    for (auto& e : s.o) slot_value[e.first] += o[e.second];
  }
}
// The 96 S-box inputs of a permutation by the plain rounds of Poseidon. With solve set, each output cell is written as it is reached.
static void permutation(int half, int h, F* in, bool solve) {
  F s[5], one = node[B.po[128 * half + h]];
  for (int i = 0; i < 5; i++) s[i] = node[B.m[0][prow(half, h, i)]];
  for (int r = 0, k = 0; r < 64; r++) {
    if (r) for (int i = 0; i < 5; i++) s[i] += RC[5 * r + i] * one;
    for (int i = 0; i < (r < 4 || r > 59 ? 5 : 1); i++, k++) {
      in[k] = s[i];
      if (solve) sbox_cell(half, h, k) = sbox(s[i]);
      s[i] = sbox_cell(half, h, k);
    }
    F t[5];
    for (int i = 0; i < 5; i++) { t[i] = F0; for (int j = 0; j < 5; j++) t[i] += MX[5 * i + j] * s[j]; }
    memcpy(s, t, sizeof t);
  }
}
static bool is_var(int i) { return i && B.nd[i].op == O_VAR; }
static F group_sum(int x) { F s = F0; for (int i = 0; i < 32; i++) s += node[B.m[4][x + i]] * node[B.m[5][x + i]]; return s; }

// A row or group defines a variable if that variable is its whole right side and was created after everything on its left.
static std::vector<int> by_row, by_group;
static bool single;
static void find_definitions() {
  by_row.assign(B.NN, -1); by_group.assign(B.NN, -1); single = true;
  for (int x = 0; x < NX; x++) {
    int c = B.m[3][x];
    if ((x & (HF - 1)) >= PR && label[x] < 0 && is_var(c) && c > B.m[1][x] && c > B.m[2][x]) { single &= by_row[c] < 0; by_row[c] = x; }
    if (x % 32) continue;
    c = B.m[6][x];
    bool later = is_var(c);
    for (int i = 0; i < 32; i++) later &= c > B.m[4][x + i] && c > B.m[5][x + i];
    if (later) { single &= by_group[c] < 0 && by_row[c] < 0; by_group[c] = x; }
  }
}
// Evaluates the nodes in order of creation. With solve set, defined variables take the one value that their constraints allow.
// With cut set, a permutation keeps the values in its output cells, so that every equation has low degree in what is left free.
static std::vector<int> free_vars, order;
static void evaluate(bool solve, bool cut = false) {
  std::vector<char> done(256);
  free_vars.clear(); order.clear();
  node[0] = F0;
  for (int i = 1; i < B.NN; i++) {
    const Nd& n = B.nd[i];
    if (n.op == O_EXT) { node[i] = slot_value[n.a]; continue; }
    if (n.op != O_VAR) { node[i] = linear(n, node, B.cs.data()); continue; }
    if (solve) {
      if (by_row[i] >= 0) cell[n.a][n.b] = node[B.m[1][by_row[i]]] * node[B.m[2][by_row[i]]];
      else if (by_group[i] >= 0) cell[n.a][n.b] = group_sum(by_group[i]);
      else if (in_permutation(n.a, n.b)) {
        int half = (n.b - 16) / 6, h = n.a / 16;
        F in[96];
        if (!done[128 * half + h]++) { order.push_back(128 * half + h); if (!cut) permutation(half, h, in, true); }
      } else free_vars.push_back(i);
    }
    node[i] = variable(n.a, n.b);
  }
}

static void structure() {
  report("each defined variable has one defining row", single);
  {  // no two variables share a cell
    std::map<std::pair<int, int>, int> seen;
    bool distinct = true, outputs = true, order = true;
    for (int i = 1; i < B.NN; i++) if (is_var(i)) {
      int r = B.nd[i].a, l = B.nd[i].b;
      if (l < S) distinct &= !seen[{r, l}]++;
      else for (int u = l == S ? 0 : 62; u < (l == S ? 62 : 64); u++) distinct &= !seen[{r, SE + u}]++;
      if (in_permutation(r, l)) {
        int half = (l - 16) / 6, h = r / 16, k = 32 * ((l - 16) % 6 / 2) + 2 * (r % 16) + (l & 1);
        outputs &= k >= 91;
        for (int j = 0; j < 5; j++) order &= B.m[0][prow(half, h, j)] < i;
        order &= B.po[128 * half + h] < i;
      }
    }
    report("no two variables of the common circuit share a cell", distinct);
    report("outside its own rows, only the last five S-box outputs of a permutation are read", outputs);
    report("the inputs of a permutation precede its outputs", order);
    bool masks = true;  // the cells of the gate mask, and the free cells
    auto unread = [&](int r, int l) { masks &= !seen.count({r, l}) && !in_permutation(r, l); };
    for (int b = 0; b < 15; b++) for (int k = 0; k < 3; k++) unread(1984 + 4 * b + k, 20), unread(1984 + 4 * b + k, 21);
    for (int l = 0; l < SE; l++) if (cB[l] >= 0) unread(2047, l);
    for (int b = 0; b < 11; b++) for (int l : {14, 20, 21}) unread(2047 ^ 1 << b, l);
    report("no constraint reads a cell of the gate mask or a free cell", masks);
  }
  {  // what each half reads
    enum { CHILD0 = 1, CHILD1 = 2, INPUTS = 4, L14 = 8, L15 = 16, BOX0 = 32, BOX1 = 64, BITS = 128, RULE = 256, MASK = 512 };
    std::vector<int> reads(B.NN);
    for (int i = 1; i < B.NN; i++) {
      const Nd& n = B.nd[i];
      if (n.op == O_VAR) {
        int l = n.b;
        reads[i] = l < 6 ? CHILD0 : l < 12 ? CHILD1 : l < 14 ? INPUTS : l == 14 ? L14 : l == 15 ? L15 : l < 22 ? BOX0 : l < SE ? BOX1 : BITS;
        for (int j = 0; j < 7; j++) if (l >> 1 == 6 && 2 * n.a + (l & 1) == B.up[j]) reads[i] = MASK;
      } else if (n.op == O_EXT) reads[i] = RULE;
      else reads[i] = reads[n.a] | (n.op == O_CA ? reads[1] : n.op == O_CM ? 0 : reads[n.b]);
    }
    int lower = 0, rule_rows = 0;
    bool linear_only = true, shape = true;
    for (int x = 0; x < NX; x++) for (int t = 0; t < 7; t++) {
      int y = x & (HF - 1), k = B.m[t][x];
      if (x < HF) { lower |= reads[k] & ~RULE; if (reads[k] & RULE) rule_rows++, linear_only &= t == 3 && !B.m[1][x] && !B.m[2][x]; }
      if (k && t == 0) shape &= y < 4096 && (y & 31) < 5 && B.act[128 * (x / HF) + y / 32];
      if (k && t >= 1 && t <= 3) shape &= y >= PR;
      if (k && t == 6) shape &= x % 32 == 0;
    }
    for (int h = 0; h < 128; h++) if (B.act[h]) lower |= reads[B.po[h]];
    report("rows of S-boxes and rows of products are disjoint", shape);
    report("the lower half reads only lanes 0-5, 12, 13, 16-21 and Q, and none of the seven masking wires",
           !(lower & (CHILD1 | L14 | L15 | BOX1 | MASK)));
    report("rows of a rule in the lower half are linear", linear_only);
    bool wires = true;  // u_t is read once by M_t, and u_0 once more by M_3
    for (int j = 0; j < 7; j++) {
      memset(cell, 0, sizeof cell); memset(slot_value, 0, sizeof slot_value);
      input(B.up[j]) = F1;
      evaluate(false);
      wires &= B.up[j] >= 2176 && B.up[j] < 2184;
      for (int t = 0; t < 7; t++) {
        int n = 0;
        for (int x = 0; x < NX; x++) n += node[B.m[t][x]] != F0;
        wires &= n == (t == j || (j == 0 && t == 3));
      }
    }
    report("the wire u_t lies in rows 1088-1091, and occurs in one row of M_t and, for t = 0, one of M_3", wires);
    std::vector<char> upper(B.NN);  // nodes that depend on a variable which only an upper row fixes
    bool closed = true;
    for (int i = 1; i < B.NN; i++) {
      const Nd& n = B.nd[i];
      if (n.op == O_VAR) upper[i] = by_row[i] >= HF || by_group[i] >= HF || (in_permutation(n.a, n.b) && n.b >= 22);
      else if (n.op != O_EXT) upper[i] = upper[n.a] || (n.op != O_CA && n.op != O_CM && upper[n.b]);
    }
    for (int x = 0; x < HF; x++) for (int t = 0; t < 7; t++) closed &= !upper[B.m[t][x]];
    for (int h = 0; h < 128; h++) if (B.act[h]) closed &= !upper[B.po[h]];
    report("the lower half reads no variable that an upper row defines", closed);
    printf("     rows of a rule in the lower half: %d\n", rule_rows);
  }
  {  // names, and lanes that depend on eta
    bool names = true;
    for (int id = 0; id < NID; id++) for (auto& e : SR[id].o)
      if (e.first >= XI + 2 * I_NM && e.first < XI + 2 * I_R) names &= !(LUSE[id] & 16);
    report("a rule that reads a name does not switch the name's links off", names);
    bool constants = true, ties = true, own = true;
    bool blocked = true;
    int registered = 0;
    for (int id = 0; id < NID; id++) {
      std::map<int, int> at(SR[id].o.begin(), SR[id].o.end());  // slot -> node; node 1 is the rule's constant wire
      static Mo o;
      static Sw p;
      p.id = id, p.hn = 1;
      bool rule = id < S_N && (mk::run(p, 0, 0, o), mk::C.kind);  // the ledger's rules, as compiled onto ideal objects
      registered += rule;
      blocked &= rule || (at.count(2) && at[2] == 1 && !at.count(0) && !at.count(1));
      for (int j = 0; j < NSP; j++) {
        bool read = false;
        for (int i = 0; i < 5; i++) read |= at.count(XI + 2 * (I_P + 5 * j + i));
        constants &= !read || (at.count(XP + 320 + j) && at[XP + 320 + j] == 1);
      }
      for (int k = I_H; k < I_ST; k++) if (at.count(XI + 2 * k) || at.count(XI + 2 * k + 1)) {
        int flag = XO + O_F + (k - I_H) / 16;
        ties &= at.count(XI + 2 * k) && at.count(flag) && at[XI + 2 * k] == at[flag];
      }
      for (auto& n : SR[id].nd) {
        if (n.op == O_LV) own &= LN_[n.b].id == id;
        if (n.op == O_MX) for (auto& m : MC) if (n.a >= m.o && n.a < m.o + m.n) own &= m.id == id;
      }
    }
    for (auto& m : MC) {  // a block reads only the lanes of its rule
      static F o[NMX];
      memset(freelane, 0, sizeof freelane);
      for (int l = 0; l < NXL; l++) if (LN_[l].id != m.id) for (int i = 0; i < NR; i++) freelane[l * LS + i] = random_word();
      m.fw(o, freelane);
      for (int i = 0; i < m.n; i++) own &= o[i] == F0;
    }
    report("a rule that reads a permutation's output gives it the true round constants", constants);
    report("a rule reads a child's header words only in ties multiplied by that child's flag", ties);
    for (auto& l : LN_) own &= l.col <= 5;
    report("a rule reads only its own free lanes, and none of them reads Y", own);
    report("the first row of every unregistered table is 0 * 0 = 1", blocked);
    printf("     rules registered: %d\n", registered);
#ifdef STOCK
    memset(virt, 0, sizeof virt); memset(freelane, 0, sizeof freelane);
    for (int l = K0; l < K0 + 5; l++) for (int i = 0; i < NR; i++) freelane[l * LS + i] = random_word();
    rule_tables();
    bool only = true;
    for (int e = 0; e < XK; e++) only &= slot_value[e] == F0;
    report("the five lanes weighted by eta enter only the 1,920 linear rows", only);
#endif
  }
  for (int trial = 0; trial < 2; trial++) {  // the wiring claim as the decider evaluates it
    F r[LN], x[LX], rho = random_word(), alpha = random_word(), pw[SM];
    static F er[NR], ex[NX], m[7][NX];
    for (auto& v : r) v = random_word();
    for (auto& v : x) v = random_word();
    auto eq = [](const F* a, int n, F* o) { for (int i = 0; i < 1 << n; i++) { o[i] = F1; for (int b = 0; b < n; b++) o[i] *= i >> b & 1 ? a[b] : F1 - a[b]; } };
    eq(r, LN, er); eq(x, LX, ex);
    pw[0] = F1;
    for (int s = 1; s < SM; s++) pw[s] = pw[s - 1] * rho;
    memset(freelane, 0, sizeof freelane);
    for (int i = 0; i < NR; i++) {
      for (int s = 0; s < S; s++) cell[i][s] = er[i] * pw[s];
      for (int id = 0; id < NID; id++) virt[id][i] = er[i] * pw[S + id];
      for (int l = 0; l < NXL; l++) freelane[l * LS + i] = er[i] * pw[S + NID + l];
    }
    rule_tables(); evaluate(false);
    for (int t = 0; t < 7; t++) for (int y = 0; y < NX; y++) m[t][y] = node[B.m[t][y]];
    for (int h = 0; h < 256; h++) if (B.act[h]) {
      F in[96];
      permutation(h >> 7, h & 127, in, false);
      for (int k = 0; k < 96; k++) m[0][prow(h >> 7, h & 127, k)] = in[k], m[3][prow(h >> 7, h & 127, k)] = sbox_cell(h >> 7, h & 127, k);
    }
    F plain = F0;
    for (int y = 0; y < NX; y++) { F s = F0; for (int t = 6; t >= 0; t--) s = s * alpha + m[t][y]; plain += ex[y] * s; }
    static Reg g;
    F lo[128], hi[256], t[128], b[64], key = F0;
    g.init(r, rho, vJ[0]); eqF(x, 7, lo); eqF(x + 7, 8, hi); g.chi(hi, alpha, t);
    report("wiring claim: the decider's value is that of the recorded tables, at a random point", plain == dot(t, lo, 128));
    rowsB(g.er, b);
    for (int i = 0; i < NR; i++) for (int u = 0; u < 64; u++) key += er[i] * pw[u] * KB[64 * i + u];
    report("key claim: the same", key == dot(b, g.rp, 64));
  }
  for (int mb = 0; mb < 2; mb++) {  // the decider runs the verifier on values, with shortcuts of its own
    static Obj o;
    for (F* x = o.G1; x <= &o.nonce; x++) *x = random_word();
    for (auto& x : o.T) x = random_word();
    o.G1[MO + M_MB] = fu(mb);
    const Obj* c[2] = {&o, &o};
    F f[2] = {F1, F1};
    App p = {};
    u64 nu[2] = {};
    MM.reset(); MM.nat = 0; native.clear();
    circuit(c, f, p, VK, nu, 0, 0);
    memset(B.tD, 0, 16 * NX);
    for (int i = 0; i < NR; i++) {
      for (int s = 0; s < SE; s++) cell[i][s] = B.E[i * SE + s];
      for (int u = 0; u < 64; u++) cell[i][SE + u] = B.Q[i] >> u & 1 ? F1 : F0;
    }
    evaluate(true);
    bool same = !native.empty();
    size_t k = 0;
    for (int x = PR; k < native.size(); x++) if (label[x] >= 0) same &= native[k++] == node[B.m[1][x]] * node[B.m[2][x]] - node[B.m[3][x]];
    for (int e = 0; e < 1024; e++) same &= input(e) == XE(e);
    int open = 0;
    for (int x = 0; x < 32 * groups[0]; x += 32) open += group_sum(x) != node[B.m[6][x]];
    report("on a random object, the decider's run of the verifier leaves over what the tables do", same && open == 1 && B.nfail[0][C_APP] == 1);
  }
  {  // keys, commitments and digests
    bool small = true;
    for (int i = 0; i < NC; i++) { small &= KB[i] == KB[i % (NC / 2)] && !(KB[i].l[1] | KB[i].l[2] | KB[i].l[3]) && KB[i].l[0] < -59ULL; }
    report("B has two equal halves, with words below 2^64 - 59", small);
    static int8_t c[NC];
    for (int i = 0; i < NC; i++) c[i] = random_word().l[0];
    F u[256], v[256], t[64], w[64] = {};
    Col k = c;
    commit(&k, 1, u);
    for (int o = 0; o < 4; o++) {
      F* a = v + 64 * o;
      std::fill(a, a + 64, F0);
      for (int i = 0; i < NR; i++) for (int j = 0; j < 64; j++) { F y = fi(c[64 * i + j]); for (int l = 0; l < 64; l++) {
        F z = KA[(o * NR + i) * 64 + l] * y;
        if (j + l < 64) a[j + l] += z; else a[j + l - 64] -= z; } }
      nttT<F>(a);
    }
    report("a commitment equals the plain product", !memcmp(u, v, sizeof u));
    report("the private functional agrees on a column and its commitment", commit_check(&k, 1, v));
    prehash(u, 256, 1024, t);
    for (int i = 0; i < 1024; i++) for (int b = 0; b < 64; b++) if (u[i / 4].l[i % 4] >> b & 1)
      for (int l = 0; l < 32; l++) w[l + b % 32] += KB[64 * (1024 + i) + (b & 32) + l];
    report("an unreduced digest equals the plain sum", !memcmp(t, w, sizeof t));
  }
  {  // formal degrees, with the permutations cut
    std::vector<u64> d(B.NN, 1);
    u64 most = 0;
    d[0] = 0;
    for (int i = 1; i < B.NN; i++) {
      const Nd& n = B.nd[i];
      if (n.op == O_VAR) {
        if (by_row[i] >= 0) d[i] = d[B.m[1][by_row[i]]] + d[B.m[2][by_row[i]]];
        if (by_group[i] >= 0) for (int j = 0; j < 32; j++) d[i] = std::max(d[i], d[B.m[4][by_group[i] + j]] + d[B.m[5][by_group[i] + j]]);
      } else if (n.op != O_EXT) d[i] = std::max(d[n.a], n.op == O_CA ? 1 : n.op == O_CM ? 0 : d[n.b]);
    }
    for (int x = 0; x < NX; x++) most = std::max({most, d[B.m[1][x]] + d[B.m[2][x]], d[B.m[3][x]], d[B.m[4][x]] + d[B.m[5][x]]});
    report("with the outputs of permutations left free, every equation has degree below 2^20", most < 1 << 20);
  }
  int perms[2] = {};
  for (int h = 0; h < 256; h++) perms[h >> 7] += B.act[h];
  printf("     lanes %d, permutations %d and %d, product rows %d and %d, groups %d and %d\n", SM, perms[0], perms[1], B.N10 - PR, B.N1 - HF - PR, groups[0], groups[1]);
}

static void put(const F& a) { printf("%016llx%016llx%016llx%016llx\n", a.l[3], a.l[2], a.l[1], a.l[0]); }
static void put(const char* name, const F* a, int n) { printf("%s %d\n", name, n); for (int i = 0; i < n; i++) put(a[i]); }
static void constants() {
  int stock = 0, cap = 1, ranked = ST1, kid = -1, k0 = -1;
#ifdef STOCK
  stock = 1, kid = KID, k0 = K0;
#endif
#ifdef NOCAP
  cap = 0;
#endif
  printf("config %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n", stock, cap, ranked, NXL, kid, k0, NSP, NSR, NSGR, XG, XP, XI, XO, NXE, I_N);
  put("start", IS[0], 10);
  printf("luse"); for (int i = 0; i < NID; i++) printf(" %d", LUSE[i]);
  printf("\nuse"); for (int i = 0; i < I_N; i++) printf(" %d", (int)USE[i]);
  puts("");
  for (int l = 0; l < NXL; l++) { printf("lane %d %d\n", LN_[l].id, LN_[l].col); put("w", LN_[l].w, 64); }
}
// Solves from the free cells and prints them, with what is left over in every row and group that defines nothing.
static void solve_and_print(const char* name, bool honest) {
  evaluate(true, !honest);
  printf("case %d %s\n", honest, name);
  printf("permutations %zu\n", 11 * order.size());
  for (int h : order) {  // the first five S-box inputs, the wire that scales the constants, and the last five S-box outputs
    for (int i = 0; i < 5; i++) put(node[B.m[0][prow(h >> 7, h & 127, i)]]);
    put(node[B.po[h]]);
    for (int i = 91; i < 96; i++) put(sbox_cell(h >> 7, h & 127, i));
  }
  printf("free %zu\n", free_vars.size());
  for (int i : free_vars) { printf("%d %d ", B.nd[i].a, B.nd[i].b); put(node[i]); }
  for (int l = 0; l < 14; l++) { printf("column %d\n", NR); for (int i = 0; i < NR; i++) put(cell[i][l]); }
  printf("q %d\n", 288 * 64);
  for (int i = 512; i < 800; i++) for (int u = 0; u < 64; u++) put(cell[i][SE + u]);
  put("slots", slot_value, NXE);
  for (int h = 0; h < 2; h++) {
    for (int x = HF * h + PR; x < (h ? B.N1 : B.N10); x++) if (!is_var(B.m[3][x]) || by_row[B.m[3][x]] != x) {
      printf("row %d %d ", h, label[x]); put(node[B.m[1][x]] * node[B.m[2][x]] - node[B.m[3][x]]); }
    for (int x = HF * h; x < HF * h + 32 * groups[h]; x += 32) if (!is_var(B.m[6][x]) || by_group[B.m[6][x]] != x) {
      printf("group %d 0 ", h); put(group_sum(x) - node[B.m[6][x]]); }
  }
  puts("end");
}
// A bit given as -1 is left as a random element.
static void random_case(int mb, int mb0, int mb1, int f0, int f1) {
  for (auto& row : cell) for (auto& v : row) v = random_word();
  for (auto& v : slot_value) v = random_word();
  auto set = [](F& x, int bit) { if (bit >= 0) x = fu(bit); return "?01"[bit + 1]; };
  int e = MO + M_MB - 4096;
  char s[99];
  input(X_S + M_ONE) = F1;
  sprintf(s, "random cells, mb %c, flags %c %c, children's mb %c %c", set(input(X_S + M_MB), mb), set(input(X_S + M_F), f0),
          set(input(1024 + X_S + M_F), f1), set(cell[e / 2][2 + (e & 1)], mb0), set(cell[e / 2][8 + (e & 1)], mb1));
  solve_and_print(s, false);
}
// The assignment that the prover has just used, for a rule with no free lanes.
static void honest_case(const char* name, int id) {
  memset(virt, 0, sizeof virt); memset(freelane, 0, sizeof freelane);
  for (int i = 0; i < NR; i++) {
    for (int s = 0; s < SE; s++) cell[i][s] = B.E[i * SE + s];
    for (int u = 0; u < 64; u++) cell[i][SE + u] = B.Q[i] >> u & 1 ? F1 : F0;
    if (id >= 0) virt[id][i] = cell[i][15];
  }
  rule_tables();
  solve_and_print(name, true);
}
static std::map<int, O*> samples;  // one object made by each rule that the scenario runs; -1 is a release
static void keep(Sw&, O* a, O* b) {
  for (O* o : {a, b}) if (o) {
    int id = -1;
    for (int i = 0; i < NID; i++) if (o->G1[TO + i] != F0) id = i;
    if (!samples.count(id)) memcpy(samples[id] = al<O>(1), o, sizeof(O));
  }
}
static void cases() {
  constants();
  random_case(0, 0, 1, 1, 1);
  if (DEL) return;
  random_case(0, 1, 0, 1, 1); random_case(1, 0, -1, 1, -1); random_case(1, 1, -1, 1, -1);
  random_case(0, 0, -1, 1, 0); random_case(0, 1, -1, 1, 0); random_case(0, -1, 0, 0, 1); random_case(0, -1, 1, 0, 1);
  random_case(-1, -1, -1, 1, 1); random_case(-1, -1, -1, -1, -1);
  spy = keep;
  Led L;
  L.subsidy = MAXM / 4;
  Acct a = acct(1, 1, 1), b = acct(2, 1, 1);
  Held x = minto(L, a, 5000);
  L.filler(500, 7); blk(L, {}); L.to(2 * EL);
  Held y = minto(L, a, 4000);
  blk(L, {});
  Plan P = plan(L, {{x, 0}, {y, 0}}, {{&b, x.v + y.v - 300, 0}}, {&a}, 300, 50, 0);
  P.fill(L.h + GAP - 1, 10);
  O* n[2] = {};
  for (int j = 0; j < 2; j++) if (!P.e0[j]) n[j] = synced(0, L, (j ? y : x).cm(), mkof(P.sp[j], 0), 0, 1);
  O *s = close(0, P, acts(0, L, P, n), a, 1), *p = close(0, P, 0, a, 0, 0, 0);
  merge(0, s, p);
  spy = 0;
  honest_case("honest: Merge of a release and an object of mode P", S_MERGE);
#ifdef STAMPRULE
  WST = TOP;
#endif
  one1(0, S_ID, s, 0, 1);
  honest_case("honest: a masking step, over a blinding step", -1);
  for (auto& e : samples) if (e.first >= 0) {
    char name[64];
    sprintf(name, "honest: Id over an object made by rule %d", e.first);
    try { one1(0, S_ID, e.second); } catch (Err&) { continue; }  // the ranked profile has no Id on some types
    honest_case(name, S_ID);
  }
}
int main(int ac, char** av) {
  if (ac > 2) DEL = 1ULL << atoi(av[2]);
  init();
  for (int x = 0; x < NX; x++) if (B.m[4][x] || B.m[6][x]) groups[x / HF] = x % HF / 32 + 1;
  find_definitions();
  if (ac > 1 && strcmp(av[1], "structure")) cases(); else structure();
  fflush(0);
  _exit(failures != 0);
}
