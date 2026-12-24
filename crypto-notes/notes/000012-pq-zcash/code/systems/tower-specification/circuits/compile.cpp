// compile TEXT OUT [blocks=N] [lanes=0] [words=N]
// Lays the operations of a statement (written by the Lean program "circuits text") into blocks and glue rows.
// Writes OUT.circ (the circuit file), OUT.adv (forms and blocks for the Lean test), OUT.wit (the witness program) and OUT.vars.
// Nothing here is trusted: the Lean test checks the circuit file.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include "forms.h"
using std::map;
using std::string;

[[noreturn]] static void die(const string& why) { std::cerr << "compile: " << why << "\n"; exit(1); }
static u64 mix(u64 h, u64 x) { h = (h ^ x) * 0x9E3779B97F4A7C15ull; return h ^ h >> 29; }

// ---------------------------------------------------------------- the text
struct Op {
  u32 kind, part, local;  // local = its register in the part
  u64 c = 0;
  vector<u32> arg;
  string name;
};
struct Part {
  bool words; u32 dense;
  map<u32, std::pair<int, u64>> unit;  // variable -> unit, name within the unit
  map<u32, std::pair<int, u64>> seed;  // register -> the same, for values that start a repeated piece; their own rows stay single
  vector<u32> regs, pub, port;
  map<u32, u32> fixed;  // port -> the column that it must have
  map<u32, Form> var;
  map<u32, u32> input;  // variable -> place in the part's input
};
static u32 ID, NW, LG, C;
static vector<Op> ops;
static vector<Part> parts;
static vector<std::pair<u32, u32>> place;  // unit -> lane, position
static const u32 NONE = ~0u;

static void read_text(const char* file) {
  static const char* names[] = {"var", "bit", "cst", "xor", "sc", "dot", "gate", "not", "isz", "tst", "call", "node", "alu", "fdot", "bits",
                                "dig", "bit1", "tri", "band", "out", "zero"};
  std::ifstream in(file);
  if (!in) die("cannot read the text");
  for (string line; getline(in, line);) {
    std::istringstream s(line);
    string w;
    s >> w;
    if (w == "circuit") { s >> ID >> NW >> LG; C = 1 << LG; continue; }
    if (w == "place") { u32 u, y, p; s >> u >> y >> p; place.resize(u + 1); place[u] = {y, p}; continue; }
    if (w == "part") { parts.emplace_back(); s >> parts.back().words >> parts.back().dense; continue; }
    Part& P = parts.back();
    if (w == "fix") { u32 i; s >> i; s >> P.fixed[i]; continue; }
    if (w == "unit") { u32 i; s >> i; s >> P.unit[i].first >> P.unit[i].second; continue; }
    if (w == "seed") { u32 r; s >> r; s >> P.seed[r].first >> P.seed[r].second; continue; }
    Op o{0, u32(parts.size() - 1), u32(P.regs.size())};
    while (o.kind <= OP_ZERO && w != names[o.kind]) o.kind++;
    vector<u64> k;
    for (string x; s >> x && x != ":";) o.kind == OP_ZERO ? void(o.name = x) : k.push_back(std::stoull(x));
    for (u32 r; s >> r;) o.arg.push_back(P.regs.at(r));
    if (w == "pub") { P.pub = o.arg; continue; }
    if (w == "port") { P.port = o.arg; continue; }
    if (o.kind > OP_ZERO) die("unknown operation " + w);
    if (!k.empty()) o.c = k[0];
    if (o.kind == OP_CALL) o.c = k[0] | k[1] << 32 | 1ull << 56 | k[2] << 63, o.arg.resize(13, NONE);
    if (o.kind == OP_NODE) o.c = 64 | k[0] << 32 | 0x19ull << 56;
    if (o.kind == OP_TRI) o.c = 64 | k[0] << 32 | 7ull << 56;
    if (o.kind != OP_ZERO) P.regs.push_back(ops.size());
    ops.push_back(o);
  }
}
static bool is_call(u32 k) { return k == OP_CALL || k == OP_NODE || k == OP_TRI; }
static bool is_adder(u32 k) { return k == OP_ALU || k == OP_TST || k == OP_BAND; }
static bool reads_variable(u32 k) { return k == OP_VAR || k == OP_BIT || k == OP_BIT1 || k == OP_DIG; }

// ---------------------------------------------------------------- orbits
// Units repeat in C lanes. Operations that correspond in all lanes form an orbit; all others are single.
struct Orbit { u64 key = 0; int lane = -1; };  // lane -1: single
static vector<Orbit> orbit;

static bool seeded(const Op& o) { return o.kind != OP_ZERO && parts[o.part].seed.count(o.local); }

static void find_orbits() {
  size_t n = ops.size();
  vector<int> unit(n);
  vector<char> single(n, LG == 0), loose(n);  // loose: constants do not count
  orbit.resize(n);
  for (size_t r = 0; r < n; r++) loose[r] = parts[ops[r].part].words;  // in a verifier, equal constants recur at places that do not correspond
  for (bool again = true; again;) {
    map<std::pair<int, u64>, u32> seen;
    std::unordered_map<u64, u32> lanes;
    for (size_t r = 0; r < n; r++) {
      const Op& o = ops[r];
      int u = -1;
      u64 h = mix(1, o.kind);
      if (seeded(o)) {
        auto& s = parts[o.part].seed[o.local];
        u = s.first, h = mix(mix(2, s.second), place[u].second);
      } else if (reads_variable(o.kind)) {
        auto it = parts[o.part].unit.find(o.c);
        if (it != parts[o.part].unit.end()) u = it->second.first, h = mix(mix(h, it->second.second), place[u].second);
      } else {
        for (u32 a : o.arg) if (a != NONE) u = std::max(u, unit[a]);
        if (o.kind != OP_SC || !loose[r]) h = mix(h, o.c);
        for (u32 a : o.arg) h = mix(h, a == NONE ? 0 : unit[a] == u ? orbit[a].key : ops[a].kind == OP_CST && !loose[r] ? ops[a].c : 0);
      }
      if (single[r]) u = -1;
      unit[r] = u;
      orbit[r] = {};
      if (u < 0) continue;
      h = mix(h, seen[{u, h}]++);
      orbit[r] = {h, int(place[u].first)};
      lanes[h] |= 1u << orbit[r].lane;
    }
    // An operation without partners looks for them again without its constants. Then it becomes single, unless its arguments are changing.
    again = false;
    vector<char> moved(n);  // 1 made single now, 2 waits
    for (size_t r = 0; r < n; r++) {
      if (unit[r] < 0 || lanes[orbit[r].key] == (1ull << C) - 1) continue;
      bool changed = false, other = false, waits = false;
      for (u32 a : ops[r].arg)
        if (a != NONE && unit[a] >= 0) changed |= moved[a] == 1, waits |= moved[a] == 2, other |= !moved[a];
      moved[r] = waits || (changed && other) || (!changed && !loose[r]) ? 2 : 1;
      if (!waits && !changed) loose[r] = true;
      single[r] = moved[r] == 1;
      again = true;
    }
  }
}

// ---------------------------------------------------------------- blocks
// Single blocks are numbered from 0. Groups of C blocks, one for each lane, are numbered from LANES until the number of single blocks is known.
const u32 LANES = 1 << 20;
enum { HAS_CALL = 1, HAS_ADDER = 2, CUR_TAKEN = 4 };
static map<u32, int> use_of;  // block -> flags
static vector<u32> block_of;
static u32 singles = 1, groups = 0;  // block 0 holds the public words and no call
static bool in_lanes(u32 column) { return !(column & SYMBOL) && column >> 8 >= LANES; }

static void place_blocks() {
  block_of.assign(ops.size(), 0);
  map<u64, u32> group;
  for (size_t r = 0; r < ops.size(); r++) {
    if (!is_call(ops[r].kind)) continue;
    if (orbit[r].lane >= 0 && !group.count(orbit[r].key)) group[orbit[r].key] = groups++;
    u32 b = block_of[r] = orbit[r].lane < 0 ? singles++ : LANES + C * group[orbit[r].key] + orbit[r].lane;
    use_of[b] = HAS_CALL | (ops[r].kind != OP_CALL || ops[r].c >> 63 ? CUR_TAKEN : 0);
  }
  singles = (singles + C - 1) / C * C;
  u32 next_group = 0, next_single = 0;
  group.clear();
  for (size_t r = 0; r < ops.size(); r++)
    if (is_adder(ops[r].kind) && orbit[r].lane >= 0) {
      if (!group.count(orbit[r].key)) group[orbit[r].key] = next_group++;
      use_of[block_of[r] = LANES + C * group[orbit[r].key] + orbit[r].lane] |= HAS_ADDER;
    }
  groups = std::max(groups, next_group);
  u32 spare = LANES + C * next_group;
  for (size_t r = 0; r < ops.size(); r++)
    if (is_adder(ops[r].kind) && orbit[r].lane < 0) {
      if (next_single == singles && spare == LANES + C * groups) singles += C;
      use_of[block_of[r] = next_single < singles ? next_single++ : spare++] |= HAS_ADDER;
    }
}

// ---------------------------------------------------------------- symbols, equations and rows
struct Symbol {
  u32 value;          // where the witness program keeps its value
  Orbit orbit;
  bool word = false;  // must be one column with coefficient 1
  bool control = false;  // is solved from the control word of a call, and from nothing else
  bool defined = false;
  Form def;
};
struct Equation {  // f = 0
  Form f;
  Orbit orbit;
  u32 last = NONE;       // a symbol that is solved from it only at the end
  bool control = false;  // it fixes a control word
};
struct Made { WideRow row; Orbit orbit; bool wide; };      // a row with products; not wide: only coordinate 0 is used
static vector<Symbol> symbols;
static vector<Equation> equations;
static vector<Made> made;
static vector<vector<Form>> out;    // forms of the outputs of each operation
static vector<vector<Form>> fresh;  // the forms that the advice names
static vector<u32> value_of;        // first value of each operation
static u32 values = 1;              // value 0 is 0
static vector<vector<u32>> port_symbol;
static vector<wc_host> hosts;  // word = column until the end
static std::set<u32> taken;

static Orbit sub(const Orbit& o, u64 k) { return {mix(o.key, k), o.lane}; }
static Form new_symbol(u32 value, Orbit o, bool word = false) {
  symbols.push_back({value, o, word});
  return name(SYMBOL | u32(symbols.size() - 1));
}
static Symbol& symbol(u32 n) { return symbols[n ^ SYMBOL]; }
static Form resolve(const Form& a) {
  Form kept, rest;
  for (auto& t : a) {
    if (!(t.first & SYMBOL) || !symbol(t.first).defined) { kept.push_back(t); continue; }
    Form d = resolve(symbol(t.first).def);
    rest = add(rest, d, t.second);
    symbol(t.first).def = std::move(d);
  }
  return rest.empty() ? kept : add(kept, rest);
}

static void run_on_symbols() {
  const u64 E1 = 0x1eull << 56, E2 = 0x66ull << 56;
  static const Form none;
  out.resize(ops.size()), fresh.resize(ops.size()), value_of.resize(ops.size());
  for (size_t r = 0; r < ops.size(); r++) {
    const Op& o = ops[r];
    Part& P = parts[o.part];
    const Orbit me = seeded(o) ? Orbit{} : orbit[r];
    u32 B = 256 * block_of[r], count = 0, v = value_of[r] = values;
    auto A = [&](size_t j) -> const Form& { return j < o.arg.size() && o.arg[j] != NONE ? out[o.arg[j]][0] : none; };
    auto equal = [&](const Form& a, const Form& b, u32 last = NONE) { equations.push_back({add(a, b), sub(me, count++), last}); };
    auto wire = [&](u32 column, int from, int n) { for (int i = 0; i < n; i++) equal(name(column + i), A(from + i)); };
    auto product = [&](vector<std::pair<Form, Form>> p, const Form& c, u32 last = NONE) {
      WideRow w{{}, {c}};
      for (auto& x : p) if (!x.first.empty() && !x.second.empty()) w.products.push_back({{x.first}, {x.second}});
      if (w.products.empty()) equal(c, {}, last); else made.push_back({w, sub(me, count++), false});
    };
    auto wide = [&](const WideRow& w) {
      for (int j = 0; j < 3; j++) if (coordinate(w, j).products.empty()) equal(w.c[j], {});
      made.push_back({w, sub(me, count++), true});
    };
    auto make = [&](u32 k, bool word = false) { fresh[r].resize(k + 1); return fresh[r][k] = new_symbol(v + k, sub(me, 1000 + k), word); };
    auto variable = [&](u32 k) {
      u32 i = o.c + k;
      if (!P.var.count(i)) P.var[i] = new_symbol(v + k, sub(me, 2000 + k), P.words);
      return P.var[i];
    };
    auto columns = [&](u32 c) { for (int i = 0; i < 4; i++) out[r].push_back(name(c + i)); };
    vector<Form>& f = out[r];
    switch (o.kind) {
      case OP_VAR: f = {variable(0)}; break;
      case OP_BIT: f = {variable(0)}; product({{f[0], f[0]}}, f[0]); break;
      case OP_BIT1: {
        f = {variable(0)};
        symbol(f[0][0].first).word = false, symbol(f[0][0].first).control = true;
        product({{scale(E1, f[0]), add(scale(E1, f[0]), constant(E1))}}, {});
        break;
      }
      case OP_CST: f = {constant(o.c)}; break;
      case OP_XOR: f = {{}}; for (size_t j = 0; j < o.arg.size(); j++) f[0] = add(f[0], A(j)); break;
      case OP_SC: f = {scale(o.c, A(0))}; break;
      case OP_NOT: f = {add(constant(1), A(0))}; break;
      case OP_DOT: {
        vector<std::pair<Form, Form>> p;
        bool copy = true;  // no product: the same value in a word of its own
        for (size_t j = 0; j + 1 < o.arg.size(); j += 2) p.push_back({A(j), A(j + 1)}), copy &= A(j).empty() || A(j + 1).empty();
        if (p.size() > 8) die("more than eight products");
        f = {make(0, copy)};
        product(p, o.arg.size() & 1 ? add(f[0], A(o.arg.size() - 1)) : f[0], f[0][0].first);
        break;
      }
      case OP_GATE: f = {make(0)}; product({{A(1), A(0)}}, f[0]); break;
      case OP_ISZ: f = {make(0)}; product({{A(0), make(1)}}, add(constant(1), f[0])); product({{A(0), f[0]}}, {}); break;
      case OP_TST:
        f = {make(0)};
        wire(B + W_X, 0, 1), equal(name(B + W_Y), constant(1ull << o.c)), equal(name(B + W_AND), scale(1ull << o.c, f[0]));
        break;
      case OP_BAND: f = {name(B + W_AND)}; wire(B + W_X, 0, 2); break;
      case OP_ALU: {
        Form co = add(name(B + W_CO), A(2), 2);
        f = {{{B + W_X, 1}, {B + W_Y, 1}, {B + W_C, 1}}, co, name(B + W_AND)};
        product({{co, co}}, co), wire(B + W_X, 0, 2);
        break;
      }
      case OP_CALL: case OP_TRI:
        columns(B + W_OUT);
        if (o.kind == OP_TRI || o.c >> 63) columns(B + W_CUR);
        equal(name(B + W_LF), o.kind == OP_TRI ? add(add(constant(o.c), A(13), E1), A(14), E2) : constant(o.c));
        equations.back().control = true;
        wire(B + W_T, 0, 1), wire(B + W_CV, 1, 4), wire(B + W_M, 5, 8);
        break;
      case OP_NODE:
        columns(B + W_OUT);
        equal(name(B + W_LF), add(constant(o.c), A(5), 0x78ull << 56));
        wire(B + W_T, 0, 1), wire(B + W_CV, 1, 4), wire(B + W_CUR, 6, 4);
        for (u32 i = 0; i < 4; i++) equal({{B + W_M + i, 1}, {B + W_M + 4 + i, 1}, {B + W_CUR + i, 1}}, A(10 + i));
        break;
      case OP_FDOT: {
        size_t n = o.arg.size() / 6 * 6;
        if (n > 48) die("more than eight products");
        WideRow w;
        for (size_t j = 0; j < n; j += 6) w.products.push_back({{A(j), A(j + 1), A(j + 2)}, {A(j + 3), A(j + 4), A(j + 5)}});
        for (int j = 0; j < 3; j++) f.push_back(make(j)), w.c[j] = add(f[j], A(n + j));
        wide(w);
        break;
      }
      case OP_BITS: {
        Form sum = A(0);
        for (int j = 0; j < 64; j++) f.push_back(make(j)), sum = add(sum, f[j], 1ull << j), product({{f[j], f[j]}}, f[j]);
        equal(sum, {});
        break;
      }
      case OP_DIG: {
        Form p = variable(0), q = variable(1), u = variable(2), a = make(5), s = make(6);
        symbol(a[0].first).control = symbol(s[0].first).control = true;
        f = {p, q, u, add(add(u, s), add(p, a)), add(q, s), a, s};
        wide({{{{p, q, u}, {p, q, u}}}, {p, u, add(q, u)}});
        product({{q, scale(E1, u)}}, scale(E1, s));
        product({{add(p, constant(5)), scale(E1, s)}}, add(scale(E1, add(p, a)), s, E2));
        break;
      }
      case OP_OUT: f = {out[o.arg[0]].at(o.c)}; value_of[r] = value_of[o.arg[0]] + o.c; break;
      case OP_ZERO: equal(A(0), {}); break;
    }
    values += o.kind == OP_OUT || o.kind == OP_ZERO ? 0 : is_call(o.kind) ? 8 : o.kind == OP_ISZ ? 2 : f.size();
  }
  // public words, and ports: each port of the first part is a word that the next parts read in order
  for (size_t i = 0; i < parts[0].pub.size(); i++) equations.push_back({add(name(COL_ITEM + i), out[parts[0].pub[i]][0])});
  port_symbol.resize(parts.size());
  size_t next = 0;
  for (u32 r : parts[0].port) port_symbol[0].push_back(new_symbol(value_of[r], {}, true)[0].first);
  for (auto [i, column] : parts[0].fixed) {
    Symbol& s = symbol(port_symbol[0].at(i));
    s.def = name(column), s.defined = true, taken.insert(column), hosts.push_back({column, s.value});
  }
  for (size_t k = parts.size(); k-- > 0;) {
    if (k) { next = 0; for (size_t j = 1; j < k; j++) next += parts[j].port.size(); }
    for (size_t i = 0; i < parts[k].port.size(); i++) {
      u32 s = port_symbol[0].at(k ? next + i : i);
      if (k) port_symbol[k].push_back(s);
      equations.push_back({add(resolve(name(s)), out[parts[k].port[i]][0])});
    }
  }
}

// Free words: those after the adder, the inputs of an idle adder or call, and the current word of a call that does not use it.
static bool is_free(u32 b, u32 w) {
  int u = use_of[b];
  if (taken.count(b << 8 | w) || w >= W_T + NW) return false;
  if (w >= W_AUX) return true;
  if (w >= W_C || (w >= W_OUT && w < W_X) || w == W_LF) return false;
  if (w >= W_X) return !(u & HAS_ADDER);
  if (b == 0) return w < W_M || w >= W_CV;
  if (!(u & HAS_CALL)) return true;
  return w >= W_CUR && !(u & CUR_TAKEN);
}

static long free_words(u32 blocks) {
  long n = 0;
  for (u32 k = 0; k < blocks; k++) for (u32 j = W_T; j < W_T + NW; j++) n += is_free(k < singles ? k : LANES + k - singles, j);
  return n;
}

// ---------------------------------------------------------------- elimination
// Solving an equation for a symbol saves a word and a row, and changes the length of the forms that name the symbol.
struct Use { Form* f; int lane; bool product; };  // where a symbol is named
static vector<vector<Use>> uses;
static u64 coefficient(const Form& f, u32 n) {
  auto it = std::lower_bound(f.begin(), f.end(), Term{n, 0});
  return it != f.end() && it->first == n ? it->second : 0;
}
// Rows repeat only if they name no other lane. So a symbol of a lane stays in its lane, and a single one that several lanes multiply stays single.
static int lane_of(u32 n) { return n & SYMBOL ? symbol(n).orbit.lane : in_lanes(n) ? int((n >> 8) % C) : -1; }
static bool keeps_lanes(const Equation& e, u32 n) {
  int y = lane_of(n);
  if (y < 0) {
    u32 readers = 0;
    for (auto& u : uses[n ^ SYMBOL]) if (u.product && u.lane >= 0) readers |= 1u << u.lane;
    if (!(readers & (readers - 1))) return true;
  }
  return std::all_of(e.f.begin(), e.f.end(), [&](const Term& t) { return lane_of(t.first) < 0 || lane_of(t.first) == y; });
}
const long NEVER = 1L << 50;
static long cost_of(const Equation& e, u32 n, bool at_end) {
  const Symbol& s = symbol(n);
  if (s.control) return e.control ? -NEVER : NEVER;
  if ((n == e.last && !at_end) || !keeps_lanes(e, n)) return NEVER;
  if (s.word && (e.f.size() != 2 || e.f[0].second != e.f[1].second || e.f[0].first == COL_ONE)) return NEVER;
  long c = 0;  // a term of a single row counts C times as much as one that repeats
  u64 inverse = wc_inv(coefficient(e.f, n));
  for (auto& u : uses[n ^ SYMBOL])
    if (u64 k = coefficient(*u.f, n)) c += (u.lane < 0 ? C : 1) * (long(add(*u.f, e.f, wc_mul(k, inverse)).size()) - long(u.f->size()));
  return c;
}
static void solve(Equation& e, u32 n) {
  Form f = scale(wc_inv(coefficient(e.f, n)), e.f);
  Symbol& s = symbol(n);
  s.def = add(f, name(n)), s.defined = true;
  for (auto& t : s.def) if (t.first & SYMBOL) symbol(t.first).word |= s.word;
  for (auto& u : uses[n ^ SYMBOL])
    if (u64 k = coefficient(*u.f, n)) {
      for (auto& t : s.def) if (t.first & SYMBOL && !coefficient(*u.f, t.first)) uses[t.first ^ SYMBOL].push_back(u);
      *u.f = add(*u.f, f, k);
    }
  uses[n ^ SYMBOL] = {};
}
template <class F> static void each_form(Made& m, F f) {
  for (auto& p : m.row.products) for (int j = 0; j < 3; j++) f(p.first[j]), f(p.second[j]);
  for (int j = 0; j < 3; j++) f(m.row.c[j]);
}
// Takes the steps that add no term, short equations first, and then ever dearer ones until the symbols that are left fit in room words.
static void eliminate(long room) {
  uses.resize(symbols.size());
  auto note = [](Form& f, const Orbit& o, bool product) { for (auto& t : f) if (t.first & SYMBOL) uses[t.first ^ SYMBOL].push_back({&f, o.lane, product}); };
  for (auto& e : equations) note(e.f, e.orbit, false);
  for (auto& m : made) each_form(m, [&](Form& f) { note(f, m.orbit, true); });
  map<u64, vector<u32>> same;  // the equations of an orbit, by lane
  for (u32 i = 0; i < equations.size(); i++)
    if (int y = equations[i].orbit.lane; y >= 0) same[equations[i].orbit.key].resize(C), same[equations[i].orbit.key][y] = i;
  auto pass = [&](size_t length, long limit, bool at_end) {
    bool changed = false;
    for (u32 i = 0; i < equations.size(); i++) {
      Equation& e = equations[i];
      if (e.f.empty() || !(e.f.back().first & SYMBOL) || e.f.size() > length + (e.f[0].first == COL_ONE)) continue;
      long best = NEVER;
      vector<std::pair<u32, u32>> plan;  // (equation, symbol)
      for (auto& t : e.f) {
        if (!(t.first & SYMBOL)) continue;
        const Orbit& o = symbol(t.first).orbit;
        vector<std::pair<u32, u32>> p;
        if (o.lane < 0) p = {{i, t.first}};
        else if (e.orbit.lane == 0 && o.lane == 0)  // the same step in every lane
          for (u32 j : same[e.orbit.key])
            for (auto& x : equations[j].f)
              if (x.first & SYMBOL && symbol(x.first).orbit.key == o.key && symbol(x.first).orbit.lane == equations[j].orbit.lane) p.push_back({j, x.first});
        if (p.size() != (o.lane < 0 ? 1 : C)) continue;
        long c = 0;
        for (auto& [j, s] : p) c += cost_of(equations[j], s, at_end);
        if (c < best || (c == best && c < NEVER && !symbol(t.first).word)) best = c, plan = p;
      }
      if (best > limit * long(plan.size()) || plan.empty()) continue;
      for (auto& [j, s] : plan) solve(equations[j], s);
      changed = true;
    }
    return changed;
  };
  for (size_t length = 1; length <= 6; length++) while (pass(length, 0, false)) {}
  while (pass(1000, 0, false)) {}
  while (pass(2, 0, true)) {}
  auto left = [] { return std::count_if(symbols.begin(), symbols.end(), [](auto& s) { return !s.defined; }); };
  for (long c = 1; c < 4096 && left() > room; c += (c + 1) / 2) while (pass(1000, c, false)) {}
}

// A port that must be 0 is put on a column that some equation sets to 0.
static void zero_ports() {
  u32 zero = NONE;
  for (auto& e : equations) if (e.f.size() == 1 && !(e.f[0].first & SYMBOL) && e.f[0].second == 1 && !in_lanes(e.f[0].first)) zero = e.f[0].first;
  for (auto& e : equations) {
    e.f = resolve(e.f);
    if (zero != NONE && e.f.size() == 1 && e.f[0].first & SYMBOL && symbol(e.f[0].first).orbit.lane < 0)
      symbol(e.f[0].first).def = name(zero), symbol(e.f[0].first).defined = true;
  }
}

// ---------------------------------------------------------------- words for the symbols that are left
// Only blocks that the rows of an orbit name in all lanes must stay single. The others move into groups, where their free words can hold orbits.
static void move_single_blocks() {
  map<std::pair<u64, u32>, u32> lanes;  // orbit, block or symbol -> lanes that name it
  auto note = [&](const Orbit& o, Form& f) {
    f = resolve(f);
    if (o.lane >= 0) for (auto& t : f) if (!in_lanes(t.first)) lanes[{o.key, t.first & SYMBOL ? t.first : t.first >> 8}] |= 1u << o.lane;
  };
  for (auto& e : equations) note(e.orbit, e.f);
  for (auto& m : made) each_form(m, [&](Form& f) { note(m.orbit, f); });
  std::set<u32> stay = {0}, shared;
  for (auto& [k, y] : lanes) if (y == (1ull << C) - 1) (k.second & SYMBOL ? shared : stay).insert(k.second);
  auto room = [](u32 b) { long n = 0; for (u32 w = W_T; w < W_T + NW; w++) n += is_free(b, w); return n; };
  long need = shared.size();  // the shared symbols need words in single blocks
  for (u32 b : stay) need -= room(b);
  for (u32 b = 0; b < singles && (need > 0 || stay.size() % C); b++) if (stay.insert(b).second) need -= room(b);
  vector<u32> to(singles);
  for (u32 b = 0, s = 0, g = LANES + C * groups; b < singles; b++) to[b] = stay.count(b) ? s++ : g++;
  auto move = [&](Form& f) {
    for (auto& t : f) if (!(t.first & SYMBOL) && !in_lanes(t.first)) t.first = to[t.first >> 8] << 8 | (t.first & 255);
    std::sort(f.begin(), f.end());
  };
  for (auto& s : symbols) move(s.def);
  for (auto& e : equations) move(e.f);
  for (auto& m : made) each_form(m, move);
  for (u32& b : block_of) if (b < singles) b = to[b];
  map<u32, int> old;
  old.swap(use_of);
  for (auto& [b, u] : old) use_of[b < singles ? to[b] : b] |= u;
  groups += (singles - stay.size()) / C, singles = stay.size();
}

static void host(u32 s, u32 column) {
  taken.insert(column);
  symbol(s).def = name(column), symbol(s).defined = true;
  hosts.push_back({column, symbol(s).value});
}
static void place_words(u32 blocks) {
  // Which single symbols do the rows of an orbit name? Those in all lanes need a single block; others may form an orbit of their own.
  map<u64, vector<vector<u32>>> named;
  auto note = [&](const Orbit& o, Form& f) {
    f = resolve(f);
    if (o.lane < 0) return;
    auto& v = named[o.key];
    v.resize(C);
    for (auto& t : f) if (t.first & SYMBOL && symbol(t.first).orbit.lane < 0) v[o.lane].push_back(t.first);
  };
  for (auto& e : equations) note(e.orbit, e.f);
  for (auto& m : made) each_form(m, [&](Form& f) { note(m.orbit, f); });
  std::set<u32> shared;
  for (auto& [key, v] : named)
    for (size_t i = 0; i < v[0].size(); i++)
      if (std::all_of(v.begin(), v.end(), [&](auto& l) { return std::count(l.begin(), l.end(), v[0][i]); })) shared.insert(v[0][i]);
  for (auto& [key, v] : named) {
    for (auto& l : v) l.erase(std::remove_if(l.begin(), l.end(), [&](u32 s) { return shared.count(s); }), l.end());
    if (!std::all_of(v.begin(), v.end(), [&](auto& l) { return l.size() == v[0].size(); })) continue;
    for (size_t i = 0; i < v[0].size(); i++) {
      std::set<u32> s;
      for (auto& l : v) if (symbol(l[i]).orbit.lane < 0) s.insert(l[i]);
      if (s.size() == C) for (u32 y = 0; y < C; y++) symbol(v[y][i]).orbit = {mix(77, v[0][i]), int(y)};
    }
  }
  map<u64, vector<u32>> sets;
  vector<u64> order;
  vector<u32> rest;
  for (u32 s = SYMBOL; s < SYMBOL + symbols.size(); s++) {
    if (symbol(s).defined || shared.count(s)) continue;
    if (symbol(s).orbit.lane < 0) { rest.push_back(s); continue; }
    auto& v = sets[symbol(s).orbit.key];
    if (v.empty()) order.push_back(symbol(s).orbit.key);
    v.push_back(s);
  }
  u32 b = 0, w = W_T - 1, g = 0, x = W_T - 1, limit = blocks ? blocks : 1 << 13, unshared = 0, split = 0;
  auto room = [&] { return singles + C * (groups + 1) <= limit; };
  auto next_single = [&] {  // the next free word of a single block
    for (;;) {
      if (++w == W_T + NW) w = W_T, b++;
      if (b == singles) { if (!room()) return false; singles += C; }
      if (is_free(b, w)) return true;
    }
  };
  auto next_group = [&] {  // the next word that is free in all blocks of a group
    for (;;) {
      if (++x == W_T + NW) x = W_T, g++;
      if (g == groups) { if (!room()) return false; groups++; }
      bool ok = true;
      for (u32 y = 0; y < C; y++) ok &= is_free(LANES + C * g + y, x);
      if (ok) return true;
    }
  };
  for (u32 s : shared) if (b < singles && next_single()) host(s, b << 8 | w); else rest.push_back(s), unshared++;
  for (u64 k : order) {
    if (sets[k].size() == C && g < groups && next_group()) for (u32 s : sets[k]) host(s, (LANES + C * g + symbol(s).orbit.lane) << 8 | x);
    else rest.insert(rest.end(), sets[k].begin(), sets[k].end()), split++;
  }
  size_t i = 0;
  for (u32 k = 0; i < rest.size(); k++) {
    if (k == singles + C * groups) { if (!room()) die(std::to_string(rest.size() - i) + " words do not fit"); groups++; }
    u32 blk = k < singles ? k : LANES + k - singles;
    for (u32 j = W_T; j < W_T + NW && i < rest.size(); j++) if (is_free(blk, j)) host(rest[i++], blk << 8 | j);
  }
  while (blocks && room()) groups++;
  if (unshared || split) printf("words out of place: %u shared, %u orbits\n", unshared, split);
}

// ---------------------------------------------------------------- rows of the file
static u32 final_column(u32 c) { return in_lanes(c) ? c - 256 * (LANES - singles) : c; }
static Form final_form(const Form& f) {
  Form o = resolve(f);
  for (auto& t : o) t.first = final_column(t.first);
  return o;
}
// Moves a row whose blocks lie in one lane to lane 0, and returns that lane; -1 if there is no such lane.
static int to_lane_zero(Made& m) {
  int lane = -1;
  bool one = true;
  each_form(m, [&](Form& f) { for (auto& t : f) if (in_lanes(t.first)) { int y = (t.first >> 8) % C; one &= lane < 0 || lane == y; lane = y; } });
  if (!one || lane < 0) return -1;
  each_form(m, [&](Form& f) { for (auto& t : f) if (in_lanes(t.first)) t.first -= 256 * lane; });
  return lane;
}
static u32 first_block(const WideRow& r) {
  u32 b = NONE;
  Made m{r};
  each_form(m, [&](Form& f) { for (auto& t : f) if (t.first != COL_ONE) b = std::min(b, t.first >> 8 | (in_lanes(t.first) ? 0 : 1u << 30)); });
  return b;
}
struct Rows { vector<WideRow> mul, lin, dot; };

// Three rows over K share a wide row: linear rows, rows with the same left or right factors, and short rows side by side among eight products.
static Rows pack(const std::set<Row>& narrow, const std::set<WideRow>& wide) {
  Rows o;
  auto put = [&](const WideRow& r) { (r.products.empty() ? o.lin : r.products.size() == 1 ? o.mul : o.dot).push_back(r); };
  for (auto& r : wide) put(r);
  vector<Row> left;
  for (int side = 0; side < 2; side++) {
    map<vector<Form>, vector<Row>> by;
    for (auto& r : side ? left : vector<Row>(narrow.begin(), narrow.end())) {
      vector<Form> key;
      for (auto& p : r.products) key.push_back(side ? p.second : p.first);
      by[key].push_back(r);
    }
    left.clear();
    for (auto& [key, v] : by) {
      if (key.empty()) std::stable_sort(v.begin(), v.end(), [](const Row& a, const Row& b) { return first_block({{}, {a.c}}) < first_block({{}, {b.c}}); });
      for (size_t i = 0; i < v.size(); i += 3) {
        if (i + 1 == v.size() && !key.empty()) { left.push_back(v[i]); continue; }
        WideRow w;
        w.products.resize(key.size());
        for (size_t j = 0; j < 3 && i + j < v.size(); j++) {
          w.c[j] = v[i + j].c;
          for (size_t p = 0; p < key.size(); p++) {
            auto& q = w.products[p];
            (side ? q.second : q.first)[0] = key[p];
            (side ? q.first : q.second)[j] = side ? v[i + j].products[p].first : v[i + j].products[p].second;
          }
        }
        put(w);
      }
    }
  }
  std::stable_sort(left.begin(), left.end(), [](const Row& a, const Row& b) { return a.products.size() > b.products.size(); });
  for (size_t i = 0, end = left.size(); i < end;) {  // the longest row left, with the shortest ones that fit
    WideRow w;
    auto side_by_side = [&](const Row& r, int j) {
      w.c[j] = r.c;
      for (auto& p : r.products) w.products.push_back({{p.first}, {}}), w.products.back().second[j] = p.second;
    };
    side_by_side(left[i++], 0);
    for (int j = 1; j < 3 && i < end && w.products.size() + left[end - 1].products.size() <= 8; j++) side_by_side(left[--end], j);
    put(w);
  }
  for (auto* v : {&o.mul, &o.lin, &o.dot}) std::stable_sort(v->begin(), v->end(), [](auto& a, auto& b) { return first_block(a) < first_block(b); });
  return o;
}

static Rows repeated, plain;
static void make_rows() {
  // every row over K once; rows that a wide row already holds are dropped
  map<WideRow, u32> lanes[2];
  std::set<Row> narrow[2], held;
  std::set<WideRow> wide[2];
  vector<Made> all;
  for (auto& e : equations) all.push_back({{{}, {resolve(e.f)}}, {}, false});
  for (auto m : made) {
    each_form(m, [](Form& f) { f = resolve(f); });
    auto& p = m.row.products;
    p.erase(std::remove_if(p.begin(), p.end(), [](auto& x) { return empty(x.first) || empty(x.second); }), p.end());
    int live = 0;
    for (int j = 0; j < 3; j++) live += !coordinate(m.row, j).products.empty();
    if (m.wide && live > 1) { all.push_back(m); for (int j = 0; j < 3; j++) held.insert(coordinate(m.row, j)); continue; }
    for (int j = 0; j < 3; j++) {
      Row r = coordinate(m.row, j);
      Made x{{{}, {r.c}}, {}, false};
      for (auto& q : r.products) x.row.products.push_back({{q.first}, {q.second}});
      all.push_back(x);
    }
  }
  for (auto m : all) if (int y = to_lane_zero(m); y >= 0) lanes[m.wide][m.row] |= 1u << y;
  for (auto& m : all) {
    if (!m.wide && (coordinate(m.row, 0).trivial() || held.count(coordinate(m.row, 0)))) continue;
    Made z = m;
    bool rep = LG && to_lane_zero(z) >= 0 && lanes[m.wide][z.row] == (1ull << C) - 1;
    const WideRow& r = rep ? z.row : m.row;
    if (m.wide) wide[rep].insert(r); else narrow[rep].insert(coordinate(r, 0));
  }
  plain = pack(narrow[0], wide[0]), repeated = pack(narrow[1], wide[1]);
}

// Row R of a matrix goes to instance (q / per) C + R mod C, slot q mod per, where q = R / C. Neighbouring plain rows are put into one instance.
static void order_plain(vector<WideRow>& v, size_t before, u32 per) {
  vector<WideRow> o((before % per ? per - before % per : 0) * C);
  size_t base = o.size();
  o.resize(base + (v.size() + per * C - 1) / (per * C) * per * C);
  for (size_t i = 0; i < v.size(); i++) { size_t k = i % (per * C); o[base + i - k + k % per * C + k / per] = v[i]; }
  v = o;
}

static void write(const string& file, const vector<u64>& v) { std::ofstream(file, std::ios::binary).write((const char*)v.data(), 8 * v.size()); }

static void write_circuit(const string& file, u32 blocks) {
  vector<u64> v = {ID, 0, blocks, NW, LG, LG ? singles : 0, 1, blocks};
  long entries[2] = {}, coefficients[2] = {};
  order_plain(plain.mul, repeated.mul.size(), 4), order_plain(plain.lin, repeated.lin.size(), 8), order_plain(plain.dot, repeated.dot.size(), 4);
  for (int t = 0; t < 2; t++)
    for (int s = 0; s < 32; s++) {  // 0-2: a b = c; 3: linear; 8, 16-23, 24-31: c = sum of a_i b_i
      const Rows& R = t ? plain : repeated;
      static const vector<WideRow> none;
      vector<u64> ends, e;
      for (auto& r : s < 3 ? R.mul : s == 3 ? R.lin : s == 8 || s >= 16 ? R.dot : none) {
        size_t p = s < 16 ? 0 : s % 8;
        static const Wide zero;
        const Wide& w = s == 2 || s == 3 || s == 8 ? r.c : p >= r.products.size() ? zero : s == 0 || (s >= 16 && s < 24) ? r.products[p].first : r.products[p].second;
        map<u32, std::array<u64, 3>> m;
        for (int j = 0; j < 3; j++) for (auto& x : w[j]) m[final_column(x.first)][j] = x.second, coefficients[t]++;
        for (auto& [c, k] : m) e.insert(e.end(), {c, k[0], k[1], k[2]});
        ends.push_back(e.size() / 4);
      }
      v.push_back(ends.size()), v.push_back(e.size() / 4);
      v.insert(v.end(), ends.begin(), ends.end()), v.insert(v.end(), e.begin(), e.end());
      entries[t] += e.size() / 4;
    }
  write(file, v);
  auto instances = [](size_t rep, size_t single, u32 per) { return (rep * C + single) / per; };
  printf("rows repeated %zu %zu %zu, plain %zu %zu %zu (product, linear, sum of eight); instances %zu %zu %zu\n", repeated.mul.size(), repeated.lin.size(),
         repeated.dot.size(), plain.mul.size(), plain.lin.size(), plain.dot.size(), instances(repeated.mul.size(), plain.mul.size(), 4),
         instances(repeated.lin.size(), plain.lin.size(), 8), instances(repeated.dot.size(), plain.dot.size(), 4));
  printf("entries repeated %ld, plain %ld; nonzero coefficients %ld, %ld; bytes %zu\n", entries[0], entries[1], coefficients[0], coefficients[1], 8 * v.size());
}

static void write_advice(const string& file) {
  vector<u64> v;
  auto form = [&](const Form& f) { Form g = final_form(f); v.push_back(g.size()); for (auto& t : g) v.insert(v.end(), {t.first, t.second}); };
  for (size_t k = 0; k < parts.size(); k++) {
    v.push_back(port_symbol[k].size());
    for (u32 s : port_symbol[k]) v.push_back(final_form(name(s)).at(0).first);
    v.push_back(parts[k].var.size());
    for (auto& [i, f] : parts[k].var) v.push_back(i), form(f);
    size_t at = v.size();
    v.push_back(0);
    for (u32 r : parts[k].regs) {
      if (fresh[r].empty() && !is_call(ops[r].kind) && !is_adder(ops[r].kind)) continue;
      v[at]++;
      v.insert(v.end(), {ops[r].local, final_column(block_of[r] << 8) >> 8, fresh[r].size()});
      for (auto& f : fresh[r]) form(f);
    }
  }
  write(file, v);
}

static void write_witness_program(const string& stem, u32 blocks) {
  vector<wc_op> op;
  vector<u32> arg;
  vector<u64> inputs;
  string names;
  map<string, u32> offset;
  std::ofstream list(stem + ".vars");  // the variables of the parts whose input is not dense, in the order of the input
  for (auto& P : parts) {
    u32 n = 0;
    for (auto& [i, f] : P.var) { P.input[i] = P.dense ? i : n++; if (!P.dense) list << i << "\n"; }
    inputs.push_back(P.dense ? P.dense : n);
  }
  auto emit = [&](u32 kind, vector<u32> a, u32 out, u32 block, const string& name, u64 c) {
    if (!offset.count(name)) offset[name] = names.size(), names += name + '\0';
    op.push_back({kind, u32(a.size()), u32(arg.size()), out, block, offset[name], c});
    for (u32 r : a) arg.push_back(r == NONE ? 0 : value_of[r]);
  };
  for (size_t r = 0; r < ops.size(); r++) {
    const Op& o = ops[r];
    if (o.kind == OP_OUT) continue;
    u64 c = reads_variable(o.kind) ? u64(o.part) << 32 | parts[o.part].input[o.c] : o.c;
    emit(o.kind, o.arg, value_of[r], final_column(block_of[r] << 8) >> 8, o.kind == OP_ZERO ? o.name : "bit", c);
  }
  for (size_t i = 0; i < parts[0].pub.size(); i++) emit(OP_PUB, {parts[0].pub[i]}, 0, 0, "", COL_ITEM + i);
  size_t next = 0;
  for (size_t k = 1; k < parts.size(); k++)
    for (u32 r : parts[k].port) emit(OP_SAME, {parts[0].port[next++], r}, 0, 0, "port", 0);
  for (auto& h : hosts) { u32 c = final_column(h.word); h.word = (c >> 8) * NW + (c & 255) - W_T; }
  vector<uint8_t> used(blocks);
  for (auto& [b, u] : use_of) if (u) used.at(final_column(b << 8) >> 8) = u & 3;
  u64 head[9] = {ID, blocks, NW, parts.size(), op.size(), arg.size(), values, hosts.size(), names.size()};
  std::ofstream f(stem + ".wit", std::ios::binary);
  auto put = [&](const void* p, size_t n) { f.write((const char*)p, n); };
  put(head, 72), put(inputs.data(), 8 * inputs.size()), put(op.data(), sizeof(wc_op) * op.size()), put(arg.data(), 4 * arg.size());
  put(hosts.data(), sizeof(wc_host) * hosts.size()), put(used.data(), blocks), put(names.data(), names.size());
}

int main(int argc, char** argv) {
  if (argc < 3) die("compile TEXT OUT [blocks=N] [lanes=0] [words=N]");
  map<string, string> opt;
  for (int i = 3; i < argc; i++) if (char* e = strchr(argv[i], '=')) opt[string(argv[i], e)] = e + 1;
  auto number = [&](const char* k, long d) { return opt.count(k) ? std::stol(opt[k]) : d; };
  read_text(argv[1]);
  NW = number("words", NW), LG = number("lanes", LG), C = 1 << LG;
  find_orbits();
  place_blocks();
  run_on_symbols();
  u32 wanted = number("blocks", 0);
  eliminate(wanted ? free_words(wanted) * 31 / 32 : 1L << 30);
  zero_ports();
  if (LG) move_single_blocks();
  place_words(wanted);
  u32 blocks = singles + C * groups, calls = 0, adders = 0;
  for (auto& o : ops) calls += is_call(o.kind), adders += is_adder(o.kind);
  printf("id %u: %u blocks (%u single) of %u words, %u calls, %u adders, %zu free words used, %ld spare\n", ID, blocks, singles, NW, calls, adders, hosts.size(), free_words(blocks));
  make_rows();
  string stem = argv[2];
  write_circuit(stem + ".circ", blocks);
  write_advice(stem + ".adv");
  write_witness_program(stem, blocks);
}
