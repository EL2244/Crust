// values SET prove N SEED FILE [PROCESSES [BRIDGES]]: N cells in transactions of one to three cells. The file holds the table, the anchor's hash, then each
//   record and body. BRIDGES: a file of (pol_0, pol_1, alpha, rk, y), one for each cell, from the program that proves Au.
// values SET attacks: false witnesses, each refused by the named check, and satisfied once that check is deleted.
// values SET time N: medians for one cell.
#include "value.h"
#include <fcntl.h>
#include <functional>
#include <random>
#include <sys/wait.h>
#include <unistd.h>

static std::mt19937_64 g;
template <class T> void draw(T& x) { for (auto& b : x) b = g(); }
struct Bridge { Slot32 pol[2], alpha, rk; u64 y[PAD_WORDS]; };
struct Cell { ValueStatement x; ValueWitness w; Slot32 rk; Word next /* the link that TL expects after this cell */; };
static std::vector<Cell> cells; static Word table[ROOTS]; static Slot32 anchor; static std::vector<Bridge> bridges;
static ValueSystem* Y;

static void mask(Cell& z) {      // k and y from rk, alpha and the policies
  Omega om(z.rk); u64 p[8]; z.x.k = om.k;
  for (int j = 0; j < 2; j++) memcpy(p + 4 * j, z.w.a[j].pol.data(), 32);
  bridge_pad(z.w.alpha, z.x.y); om.apply(p, z.x.y);
}
static void publish(Cell& z) {      // nullifiers, commitments and the gate digest
  for (int j = 0; j < 2; j++) z.x.nf[j] = narrow(z.w.a[j].wide()), z.x.cm[j] = z.w.a[j].output(z.x.nf[j]);
  z.x.fg = gate_digest(gate(z.w.sg[0], z.w.amount[0]), gate(z.w.sg[1], z.w.amount[1]));
}
static void make(int n) {
  static const int sizes[] = {1, 2, 1, 3, 1}; const u64 fee = 5000;
  cells.assign(n, Cell{}); for (auto& r : table) draw(r); draw(anchor);
  for (int i = 0, t = 0; i < n; t++) {
    int c = std::min(sizes[t % 5], n - i); int64_t out = fee + (t % 3 ? 0 : int64_t(g() % 200001) - 100000);
    for (int k = 0; k < c; k++) {
      Cell& z = cells[i + k]; z.x.index = k; z.x.cells = c; z.x.out = out; draw(z.rk); draw(z.w.alpha);
      for (int j = 0; j < 2; j++) {
        Spend& a = z.w.a[j]; int e = 2 * k + j;
        draw(a.nk); draw(a.pol); draw(a.bl); draw(a.rcm); draw(a.rho); draw(a.rcm_out); draw(a.pk_out);
        a.v = 1000000 + g() % (1ULL << 40); a.amt = g() % 3 ? 0 : 3 * fee; a.root = 0;
        if (e == 3) a.v = a.amt = 0, a.root = -1;                                              // a dummy
        if (e == 4) a.mint = true, a.v = 0, a.amt = 1ULL << 30, a.w2 = 77, a.w3 = 3;      // a mint
        a.v_out = a.worth() - (e ? 0 : out);
      }
      if (k + 1 < c) z.w.a[1].v_out /= 2;      // the rest moves on to the next cell
      if (!k) for (int j = 0; j < 2; j++) { Slot32 seed; draw(seed); z.w.sg[j] = gate_salt(seed); z.w.amount[j] = (2 * j + 1) * fee; }
      if (!bridges.empty()) { auto& b = bridges.at(i + k); z.w.a[0].pol = b.pol[0]; z.w.a[1].pol = b.pol[1]; z.w.alpha = b.alpha; z.rk = b.rk; }
    }
    i += c;
  }
  // The spent leaves lie together under the first entries of the table
  int per = 4; while (2 * n > per * ROOTS) per *= 2;
  int low = __builtin_ctz(per);
  for (int e = 0; per * e < 2 * n; e++) {
    std::vector<std::vector<Word>> l(low + 1); u64 at = g() % (1 << (LEVELS - low)) << low; Word up[LEVELS]; for (auto& w : up) draw(w);
    for (int k = 0; k < per; k++) { int a = per * e + k; l[0].push_back(a < 2 * n ? cells[a / 2].w.a[a & 1].leaf() : cell_h(V_EMPTY, Word{}, Word{})); }
    for (int d = 0; d < low; d++) for (int k = 0; k < per >> (d + 1); k++) l[d + 1].push_back(cell_h(V_NODE, l[d][2 * k], l[d][2 * k + 1]));
    table[e] = climb_h(V_NODE, V_NODE, 0, l[low][0], LEVELS - low, at >> low, up + low);
    for (int k = 0; k < per && per * e + k < 2 * n; k++) {
      Spend& a = cells[(per * e + k) / 2].w.a[k & 1]; a.at = at + k; if (a.root >= 0) a.root = e;
      for (int d = 0; d < LEVELS; d++) a.path[d] = d < low ? l[d][(k >> d) ^ 1] : up[d];
    }
  }
  Slot32 name = table_name(table, anchor), salt{}; u64 u = 0;
  for (auto& z : cells) {
    bool last = z.x.index + 1 == z.x.cells;
    if (!z.x.index) u = OFFSET - z.x.out, salt = {};
    z.x.table = name; z.w.u = u; z.w.salt_in = salt;
    for (auto& a : z.w.a) u += a.worth() - a.v_out;
    if (last) z.w.a[1].v_out += u - OFFSET, u = OFFSET, salt = {}; else draw(salt);
    z.w.salt_out = salt; z.next = link(salt, u); publish(z); mask(z);
    if (!bridges.empty()) memcpy(z.x.y, bridges[&z - cells.data()].y, sizeof z.x.y);
  }
}

struct Times { double prove, derive, check; };
// Proves on whatever the witness gives, and returns the verdict of Check
static int prove(const Cell& z, u8* rec, u8* body, Times* t = 0) {
  static ValueSystem* made; static RowProver* p; if (made != Y) p = new RowProver(Y->cell), made = Y;
  static ValueRecord r, v; const RowShape& s = Y->cell.s; u8 seed[32], fresh[32], ports[CELL_PORTS][64];
  int f = open("/dev/urandom", O_RDONLY); read(f, seed, 32); read(f, fresh, 32); close(f);
  double t0 = now(); memcpy(rec, &z.x, sizeof z.x); memcpy(rec + Y->RK, z.rk.data(), 32); Y->read(rec, r);
  Assignment a; Rows w(s); LeafBody b, c; Y->cell.assign(z.x, z.w, a, ports); Y->cell.lay(w, a);
  if (!p->prove(w, ports[0], seed, fresh, r, b)) return -1;
  for (int k = 0, o = Y->stub[0]; k < 4; o += s.digest[k++]) memcpy(rec + o, r.d[k], s.digest[k]);
  Bytes o = leaf_wire(r, b, true); memcpy(body, o.data(), o.size());
  double t1 = now(); if (!z.x.sane() || !Y->read(rec, v)) return -2;
  memset(v.d, 0, sizeof v.d); for (int k = 0, q = Y->stub[0]; k < 4; q += s.digest[k++]) memcpy(v.d[k], rec + q, s.digest[k]);
  if (!Y->cell.derive(v)) return -3;
  Y->cell.expand(v); double t2 = now(); leaf_unwire(v, body, 0, c); int bad = leaf_check(v, c, 0);
  if (t) *t = {t1 - t0, t2 - t1, now() - t2};
  return bad;
}
// The ties that fail on these ports
static std::set<std::string> ties(const Cell& z, u8 (*ports)[64]) {
  std::set<std::string> o; Word p[CELL_PORTS]; memcpy(p, ports, sizeof p);
  for (int j = 0; j < 2; j++) if (narrow(p[PORT_NF + j]) != z.x.nf[j]) o.insert("TN");
  if ((!z.x.index && p[PORT_IN] != z.x.end(true)) || p[PORT_OUT] != z.next) o.insert("TL");
  if (gate_digest(p[PORT_GATE], p[PORT_GATE + 1]) != z.x.fg) o.insert("gate tie");
  return o;
}

// Puts the leaf in the tree, under the last entry of the table
static void plant(Spend& a) { a.root = ROOTS - 1; table[a.root] = climb_h(V_NODE, V_NODE, 0, a.leaf(), LEVELS, a.at, a.path); Y->cell.set_table(table); }
// Bits y with y_0 = 1 for which the table's differences sum to x, if there are any
static bool as_sum(const Word& x, Bits512& y) {
  struct Row { Bits512 v, from; }; std::vector<Row> basis(512); std::vector<bool> used(512);
  auto reduce = [&](Row& r) { for (int i = 0; i < 512; i++) if (r.v.bit(i)) { if (!used[i]) return i; for (int k = 0; k < 8; k++) r.v.w[k] ^= basis[i].v.w[k], r.from.w[k] ^= basis[i].from.w[k]; } return -1; };
  for (int e = 1; e < ROOTS; e++) { Row r; memcpy(r.v.w, &Y->cell.delta[8 * e], 64); r.from.flip(e, 1); int i = reduce(r); if (i >= 0) basis[i] = r, used[i] = true; }
  Row r; memcpy(r.v.w, x.data(), 64); for (int k = 0; k < 8; k++) r.v.w[k] ^= Y->cell.delta[k];
  r.from.flip(0, 1); bool found = reduce(r) < 0; y = r.from; return found;
}

typedef u8 Ports[CELL_PORTS][64];
struct Attack { const char *what, *check; int cell; std::function<void(Cell&)> change; std::function<void(Cell&, Assignment&, Ports&)> force; };
static std::set<std::string> faults(const Attack& t) {
  Cell z = cells[t.cell]; Assignment a; Ports ports; t.change(z); Y->cell.assign(z.x, z.w, a, ports);
  if (t.force) t.force(z, a, ports);
  auto o = Y->cell.broken(z.x, Omega(z.rk), a, ports); o.merge(ties(z, ports));
  if (!z.x.sane()) o.insert("statement");
  if (Omega(z.rk).k != z.x.k) o.insert("name of omega");
  return o;
}
static int attacks(int set) {
  make(8); Y->cell.set_table(table); int honest = 0, good = 0; Bytes b(Y->record + Y->body); const RowShape& s = Y->cell.s;
  for (int i = 0; i < 8; i++) honest += faults({"", "", i, [](Cell&) {}}).empty() && !prove(cells[i], b.data(), b.data() + Y->record);
  printf("rounds %d, calls %d, glue equations %zu, lanes %d, quotient rows %d, rows %d, r %d, t %d, calls of Check %d, stub %d bytes, body %d bytes\n", HR, VALUE_CALLS, Y->cell.rel.glue.size(), s.lanes, s.slots, s.rows, s.r, s.t, s.calls(), Y->record - Y->stub[0], Y->body);
  printf("honest cells satisfied, proved and accepted: %d of 8\n", honest);
  auto port = [](int p, auto word) { return [=](Cell& z, Assignment&, Ports& q) { memcpy(q[p], word(z).data(), 64); }; };
  const u64 top = 1ULL << 51; Cell& first = cells[0]; Bits512 index;
  // cells: 0 alone; 1, 2 together (the last action is a dummy); 3 alone; 4, 5, 6 together (action 0 of cell 6 spends a mint)
  std::vector<Attack> list = {
    {"a note outside the tree, on another note's path", "path.leaf", 0, [](Cell& z) { z.w.a[0].rcm[0] ^= 1; publish(z); },
      [&](Cell&, Assignment& a, Ports&) { Assignment h; Ports p; Y->cell.assign(first.x, first.w, h, p);
        auto take = [&](int c) { for (int k = 0; k < 8; k++) a.spare[c][k] = h.spare[c][k]; };
        for (int c = 9; c < 9 + LEVELS; c++) a.in[c] = h.in[c], take(c);      // the first path
        take(Y->cell.rows[0].call + 1); }},                                   // the product that feeds the table row
    {"value with no entry of the table", "path.needed", 0, [](Cell& z) { z.w.a[0].rcm[0] ^= 1; z.w.a[0].root = -1; publish(z); }},
    {"another entry of the table", "table.row", 0, [](Cell& z) { z.w.a[0].root++; }},
    {"a wrong sibling", "table.row", 0, [](Cell& z) { z.w.a[1].path[20][3] ^= 1; }},
    {"a note outside the tree, whose root is a sum of entries of the table", "table.unary", 0,
      [&](Cell& z) { Spend& a = z.w.a[0]; do a.rcm[0]++; while (!as_sum(climb_h(V_NODE, V_NODE, 0, a.leaf(), LEVELS, a.at, a.path), index)); publish(z); },
      [&](Cell&, Assignment& a, Ports&) { auto& w = a.spare[Y->cell.rows[0].call];
        for (int k = 0; k < 8; k++) w[k][SPARE_A] = index.w[k], w[k][SPARE_B] = ~index.w[k] << 1 | (k ? ~index.w[k - 1] >> 63 : 0), w[k][SPARE_PRODUCT] = w[k][SPARE_A] & w[k][SPARE_B]; }},
    {"a mint whose commitment holds a value", "mint.value", 6, [](Cell& z) { Spend& a = z.w.a[0]; a.v = 1ULL << 40; a.v_out += a.v; plant(a); publish(z); }},
    {"a deduction above the value", "worth", 0, [&](Cell& z) { Spend& a = z.w.a[1]; a.v_out += top - 1 - a.worth(); a.amt = a.v + 1; plant(a); publish(z); }},
    {"an output worth one more", "TL", 0, [](Cell& z) { z.w.a[1].v_out++; publish(z); }},
    {"the same, with the honest sum in the link", "balance", 0, [](Cell& z) { z.w.a[1].v_out++; publish(z); z.w.slip = 1; }},
    {"the same, with the honest link in the port", "link.out", 0, [](Cell& z) { z.w.a[1].v_out++; publish(z); }, port(PORT_OUT, [](Cell& z) { return z.next; })},
    {"a larger sum coming in", "TL", 0, [](Cell& z) { z.w.u++; z.w.a[1].v_out++; publish(z); }},
    {"the same, with the public link in the port", "link.in", 0, [](Cell& z) { z.w.u++; z.w.a[1].v_out++; publish(z); }, port(PORT_IN, [](Cell& z) { return z.x.end(true); })},
    {"a sum of 2^63 or more coming in", "link.in.range", 2, [](Cell& z) { z.w.u |= 1ULL << 63; }},
    {"another commitment", "output.commitment", 0, [](Cell& z) { z.x.cm[1][5] ^= 1; }},
    {"an output made with another nullifier", "output.commitment", 0, [](Cell& z) { z.x.cm[0] = z.w.a[0].output(z.x.nf[1]); }},
    {"the same, once rho is free", "output.rho", 0, [](Cell& z) { z.x.cm[0] = z.w.a[0].output(z.w.a[0].rho_out = z.x.nf[1]); z.w.a[1].rho_out = z.x.nf[1]; }},
    {"another nullifier", "TN", 0, [](Cell& z) { z.x.nf[0][0] ^= 1; z.x.cm[0] = z.w.a[0].output(z.x.nf[0]); }},
    {"the same, with a wide nullifier to match", "nullifier.port", 0, [](Cell& z) { z.x.nf[0] = narrow(Word{1}); z.x.cm[0] = z.w.a[0].output(z.x.nf[0]); }, port(PORT_NF, [](Cell&) { return Word{1}; })},
    {"a gate above the change", "gate.amount", 0, [](Cell& z) { z.w.amount[1] = z.w.a[0].v_out + 1; publish(z); }},
    {"a gate of 2^63", "gate.amount", 0, [](Cell& z) { z.w.amount[0] = 1ULL << 63; publish(z); }},
    {"the same, hidden behind another gate digest", "gate tie", 0, [](Cell& z) { z.x.fg = gate_digest(gate(z.w.sg[0], 1ULL << 63), gate(z.w.sg[1], z.w.amount[1])); }},
    {"the same, with that gate in the port", "gate.port", 0, [](Cell& z) { z.x.fg = gate_digest(gate(z.w.sg[0], 1ULL << 63), gate(z.w.sg[1], z.w.amount[1])); }, port(PORT_GATE, [](Cell& z) { return gate(z.w.sg[0], 1ULL << 63); })},
    {"gates in a later cell", "statement", 2, [](Cell& z) { z.w.amount[0] = 1; publish(z); }},
    {"y from another policy", "bridge", 0, [](Cell& z) { Cell o = z; o.w.a[1].pol[9] ^= 4; mask(o); memcpy(z.x.y, o.x.y, sizeof z.x.y); }},
    {"the same, with that policy in the spare bits", "bridge.policies", 0, [](Cell& z) { Cell o = z; o.w.a[1].pol[9] ^= 4; mask(o); memcpy(z.x.y, o.x.y, sizeof z.x.y); },
      [&](Cell&, Assignment& a, Ports&) { a.spare[ValueProof::at.bridge_call][5][SPARE_X] ^= 4 << 8; }},
    {"the policies exchanged", "bridge", 0, [](Cell& z) { Cell o = z; std::swap(o.w.a[0].pol, o.w.a[1].pol); mask(o); memcpy(z.x.y, o.x.y, sizeof z.x.y); }},
    {"another seed", "bridge", 0, [](Cell& z) { z.w.alpha[31] ^= 1; }},
    {"the last bit of y", "bridge", 0, [](Cell& z) { z.x.y[14] ^= 1ULL << 63; }},
    {"omega of another rk", "name of omega", 0, [](Cell& z) { Slot32 k = z.x.k; z.rk[0] ^= 1; mask(z); z.x.k = k; }},
  };
  ValueSystem* whole = Y; const std::set<std::string> outside = {"TN", "TL", "gate tie", "statement", "name of omega"}, fixed = {"table.row", "bridge"};
  for (auto& t : list) {
    auto found = faults(t); std::string name = t.check, all; for (auto& f : found) all += (all.empty() ? "" : ", ") + f;
    bool ok = found == std::set<std::string>{name == "output.rho" ? "output.commitment" : name}; const char *proof = "", *without = "";
    if (!t.force && !outside.count(name)) { Cell z = cells[t.cell]; t.change(z); bool no = prove(z, b.data(), b.data() + Y->record); ok &= no; proof = no ? "; its proof is refused" : "; ITS PROOF IS ACCEPTED"; }
    if (!outside.count(name) && !fixed.count(name)) {
      ValueCircuit::deleted = {name}; Y = new ValueSystem(set); Y->cell.set_table(table);
      auto left = faults(t);
      ok &= left.empty(); without = left.empty() ? "; passes without the check" : "; FAILS WITHOUT THE CHECK";
      ValueCircuit::deleted.clear(); delete Y; ValueProof::layout(); Y = whole;
    }
    good += ok; printf("%s: refused by %s%s%s\n", t.what, all.c_str(), proof, without);
  }
  printf("attacks as expected: %d of %zu\n", good, list.size());
  // Every byte of a record, and bytes throughout a body
  static ValueRecord r; LeafBody c; int accepted = 0, tried = 0; prove(first, b.data(), b.data() + Y->record);
  for (size_t i = 0; i < b.size(); i += i < (size_t)Y->record ? 1 : 37, tried++) {
    u8 bit = 1 << g() % 8; b[i] ^= bit; ValueStatement x; memcpy(&x, b.data(), sizeof x); memset(r.d, 0, sizeof r.d);
    for (int k = 0, q = Y->stub[0]; k < 4; q += s.digest[k++]) memcpy(r.d[k], &b[q], s.digest[k]);
    if (x.sane() && Y->read(b.data(), r) && Y->cell.derive(r)) { Y->cell.expand(r); leaf_unwire(r, &b[Y->record], 0, c); accepted += !leaf_check(r, c, 0); }
    b[i] ^= bit;
  }
  printf("flipped bits of a record or a body accepted: %d of %d\n", accepted, tried);
  return good != (int)list.size() || honest != 8 || accepted;
}

int main(int c, char** v) {
  leaf_kernels_init(); int set = atoi(v[1]); Y = new ValueSystem(set); std::string what = v[2]; size_t stub = Y->record - Y->stub[0];
  if (what == "attacks") return attacks(set);
  int n = atoi(v[3]); Bytes b(Y->record + Y->body);
  if (what == "time") {
    make(n); Y->cell.set_table(table); std::vector<double> t[3]; double mean = 0;
    for (auto& z : cells) { Times x; if (prove(z, b.data(), b.data() + Y->record, &x)) return 1; t[0].push_back(x.prove); t[1].push_back(x.derive + x.check); t[2].push_back(x.derive); mean += x.prove / n; }
    for (auto& x : t) std::sort(x.begin(), x.end());
    printf("set %d, %d rounds: proving %.0f ms (median), %.0f ms (mean); checking %.2f ms, of which %.2f ms on the record\n", set, HR, t[0][n / 2], mean, t[1][n / 2], t[2][n / 2]);
    return 0;
  }
  int np = c > 6 ? atoi(v[6]) : 1, fd = open(v[5], O_RDWR | O_CREAT | O_TRUNC, 0644), head = sizeof table + 32;
  if (c > 7) { bridges.resize(n); FILE* f = fopen(v[7], "rb"); if (fread(bridges.data(), sizeof(Bridge), n, f) != (size_t)n) return 2; }
  g.seed(atoll(v[4])); make(n); Y->cell.set_table(table); write(fd, table, sizeof table); write(fd, anchor.data(), 32);
  u8* ok = (u8*)mmap(0, n, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  for (int p = 0; p < np; p++) if (!fork()) {
    for (int i = p; i < n; i += np) ok[i] = !prove(cells[i], b.data(), b.data() + Y->record), pwrite(fd, b.data(), b.size(), head + b.size() * i);
    _exit(0);
  }
  while (wait(0) > 0);
  printf("set %d, %d rounds: %d of %d cells proved and accepted; stub %zu bytes, body %d bytes, together %zu\n", set, HR, (int)std::count(ok, ok + n, 1), n, stub, Y->body, stub + Y->body);
}
