// From the circuit file's description to lane rows, nodes and constants, with the tests (N1)-(N3)
#include <functional>
#include <map>
#include "lane.h"
#include "ring.h"

namespace lane {
static std::vector<int> binary(int n, int unit, std::vector<int> more = {}) {
  std::vector<int> w;
  for (int p = 0; p < n; p++) w.push_back(unit * (1 << p));
  w.insert(w.end(), more.begin(), more.end());
  return w;
}
Spec one_message_spec(const u32* a) {
  Spec s;
  s.w_r = binary(12, 1, {-4096}), s.w_t = binary(10, 8192), s.w_h = binary(12, -2048), s.w_e = binary(12, 1, {1024, -5120});
  s.matrix.assign(a, a + 256 * 56);
  return s;
}
Spec many_message_spec(const u32* a) {
  Spec s;
  s.rows = 6, s.cols = 10, s.degree = 2, s.cap = 77356995;
  s.w_r = binary(7, 1, {65, -192}), s.w_t = binary(14, 512), s.w_h = binary(17, -64), s.w_e = binary(8, 1, {32, -287});
  s.matrix.assign(a, a + 256 * 60);
  return s;
}

namespace {
typedef std::vector<Leaf> Terms;  // the bits of one lane row, with sum tau b = 0 in each digit
typedef std::function<long(int j, int x)> Coefficient;

// Adds coefficient c to digit o of the bit at 'at'
void add(Terms& row, const Address& at, int o, int dep, const Coefficient& c, bool quotient = false) {
  Leaf* l = nullptr;
  for (auto it = row.rbegin(); it != row.rend() && !l; ++it)
    if (it->at == at) l = &*it;
  if (!l) {
    row.emplace_back();
    l = &row.back();
    l->at = at, l->dep = dep, l->quotient = quotient, l->tau.assign(variants(dep), Digits{});
  }
  for (int d = 0; d < 128; d++) l->tau[variant(l->dep, d)][o] = c(d >> 4, d & 15);
}
Address bit(int j0, int x0, int pos) { Address a; a.kind = Address::BIT, a.j0 = j0, a.x0 = x0, a.pos = pos; return a; }
// An integer with weights w, times c modulo q, each bit's coefficient centered
void add_mod(Terms& row, int o, int j0, int x0, const Array& a, int entry, const std::vector<int>& w, int dep, const std::function<u32(int, int)>& c) {
  for (int p = 0; p < a.planes; p++)
    add(row, bit(j0, x0, a.bit(entry, p)), o, dep, [&](int j, int x) { return centered(mulq(c(j, x), modq(w[p]))); });
}
// Minus a 23-bit integer
void subtract(Terms& row, int o, int j0, int x0, const Array& a, int entry) {
  for (int p = 0; p < a.planes; p++) add(row, bit(j0, x0, a.bit(entry, p)), o, ON_NOTHING, [&](int, int) { return -(1L << p); });
}
void add_plain(Terms& row, Address at, int n, int sign, int dep = ON_NOTHING) {
  for (int p = 0; p < n; p++, at.pos++) add(row, at, 0, dep, [&](int j, int x) { return dep && j + x == 0 ? 0 : sign * (1L << p); });
}
void add_square(Terms& row, const Array& a, int entry, const std::vector<int>& w) {
  for (int p = 0; p < a.planes; p++)
    for (int p2 = p + 1; p2 < a.planes; p2++) {
      Address at = bit(-1, -1, a.bit(entry, p));
      at.kind = Address::XOR, at.pos2 = a.bit(entry, p2);
      add(row, at, 0, ON_NOTHING, [&](int, int) { return -long(w[p]) * w[p2]; });
    }
}
// Least and greatest value of digit o over all bits
void range(const Leaf& l, int sign, int d, int o, long& lo, long& hi) {
  long t = sign * long(l.digits(d)[o]);
  if (l.at.kind == Address::ONE) lo += t, hi += t;
  else (t < 0 ? lo : hi) += t;
}
long floor_q(long a) { return a >= 0 ? a / Q : -((-a + Q - 1) / Q); }
long ceil_q(long a) { return -floor_q(-a); }

// Gives the rows of a stage their quotients: the fewest bits, from 6, that hold them
int add_quotients(std::vector<Terms>& stage, int pos, int force) {
  long low = 0, high = 0;
  for (auto& row : stage)
    for (int d = 0; d < 128; d++)
      for (int o = 0; o < 4; o++) {
        long lo = 0, hi = 0;
        for (auto& l : row) range(l, 1, d, o, lo, hi);
        low = std::min(low, ceil_q(lo)), high = std::max(high, floor_q(hi));
      }
  int n = 6;
  while (low < -(1L << (n - 1)) || high >= 1L << (n - 1)) n++;
  if (force) n = force;
  for (size_t r = 0; r < stage.size(); r++)
    for (int o = 0; o < 4; o++)
      for (int p = 0; p < n; p++)
        add(stage[r], bit(-1, -1, pos + 16 * p + 4 * r + o), o, ON_NOTHING, [&](int, int) { return (p + 1 < n ? -1L : 1L) * Q * (1L << p); }, true);
  return n;
}
Leaf negated(Leaf l) { for (auto& t : l.tau) for (auto& v : t) v = -v; return l; }

struct Builder {
  std::vector<Terms> nodes;
  std::vector<std::vector<int>> left, right;
  int put(const Terms& t, size_t from, int sign) {
    Terms n;
    for (size_t i = from; i < std::min(t.size(), from + LEAVES); i++) n.push_back(sign > 0 ? t[i] : negated(t[i]));
    nodes.push_back(n);
    return nodes.size() - 1;
  }
  // Cuts the rows of a stage into nodes. Bits whose exponents agree up to sign in several rows go to nodes that those rows share.
  bool cut(const std::vector<Terms>& stage) {
    int n = stage.size();
    typedef std::vector<int> Signs;  // +1, -1 or 0 for each row
    std::map<Signs, Terms> by_signs;
    std::vector<std::vector<bool>> seen(n);
    for (int r = 0; r < n; r++) seen[r].assign(stage[r].size(), false);
    for (int r = 0; r < n; r++)
      for (size_t i = 0; i < stage[r].size(); i++) {
        if (seen[r][i]) continue;
        const Leaf &l = stage[r][i], minus = negated(l);
        Signs s(n, 0);
        s[r] = 1;
        for (int r2 = r + 1; r2 < n; r2++)
          for (size_t k = 0; k < stage[r2].size(); k++)
            if (!seen[r2][k] && stage[r2][k].at == l.at && (stage[r2][k].tau == l.tau || stage[r2][k].tau == minus.tau))
              s[r2] = stage[r2][k].tau == l.tau ? 1 : -1, seen[r2][k] = true;
        by_signs[s].push_back(l);
      }
    std::vector<std::pair<Signs, Terms>> shared;
    std::vector<int> own(n, 0);
    for (auto& c : by_signs)
      if (std::count(c.first.begin(), c.first.end(), 0) < n - 1) shared.push_back(c);
      else own[std::find(c.first.begin(), c.first.end(), 1) - c.first.begin()] = c.second.size();
    // every choice of how many nodes a class shares (0 to 3) and on which side it starts
    int best = -1, fewest = 1000;
    for (int choice = 0; choice < 1 << (3 * shared.size()); choice++) {
      int total = 0;
      bool fits = true;
      for (size_t c = 0; c < shared.size(); c++) total += choice >> (3 * c) & 3;
      for (int r = 0; r < n; r++) {
        int side[2] = {0, 0}, rest = own[r];
        for (size_t c = 0; c < shared.size(); c++) {
          int k = choice >> (3 * c) & 3, flip = choice >> (3 * c + 2) & 1, s = shared[c].first[r];
          if (s) side[(s < 0) ^ flip] += k, rest += std::max(0, (int)shared[c].second.size() - LEAVES * k);
        }
        int p = (rest + LEAVES - 1) / LEAVES;
        fits &= side[0] <= SIDE && side[1] <= SIDE && side[0] + side[1] + p <= 2 * SIDE;
        total += p;
      }
      if (fits && total < fewest) fewest = total, best = choice;
    }
    if (best < 0) return false;
    size_t first = left.size();
    left.resize(first + n), right.resize(first + n);
    std::vector<Terms> rest(n);
    for (auto& c : by_signs)
      for (int r = 0; r < n; r++)
        if (c.first[r] && std::count(c.first.begin(), c.first.end(), 0) == n - 1) rest[r] = c.second;
    for (size_t c = 0; c < shared.size(); c++) {
      int k = best >> (3 * c) & 3, flip = best >> (3 * c + 2) & 1;
      const Terms& t = shared[c].second;
      for (int i = 0; i < k; i++) {
        int node = put(t, LEAVES * i, flip ? -1 : 1);
        for (int r = 0; r < n; r++)
          if (int s = shared[c].first[r]) ((s < 0) ^ flip ? right : left)[first + r].push_back(node);
      }
      for (size_t i = LEAVES * k; i < t.size(); i++)
        for (int r = 0; r < n; r++)
          if (int s = shared[c].first[r]) rest[r].push_back(s > 0 ? t[i] : negated(t[i]));
    }
    for (int r = 0; r < n; r++) {
      std::stable_sort(rest[r].begin(), rest[r].end(), [](const Leaf& a, const Leaf& b) { return a.dep > b.dep; });
      for (size_t i = 0; i < rest[r].size(); i += LEAVES) {
        bool on_left = left[first + r].size() < SIDE;
        (on_left ? left : right)[first + r].push_back(put(rest[r], i, on_left ? 1 : -1));
      }
    }
    return true;
  }
};

// x^tau for tau = sum 2^(32 o) tau_o, by tables of byte windows
struct Powers {
  std::vector<F> t;  // sign, digit, byte, value
  Powers() : t(2 * 16 * 256) {
    for (int s = 0; s < 2; s++) {
      F g = s ? inv(F(2)) : F(2);
      for (int w = 0; w < 16; w++) {
        F* p = &t[(16 * s + w) * 256];
        p[0] = 1;
        for (int i = 1; i < 256; i++) p[i] = p[i - 1] * g;
        g = p[255] * g;
      }
    }
  }
  F operator()(const Digits& tau) const {
    F r = 1;
    for (int o = 0; o < 4; o++)
      for (u32 a = std::abs(tau[o]), b = 0; a; a >>= 8, b++) r *= t[(16 * (tau[o] < 0) + 4 * o + b) * 256 + (a & 255)];
    return r;
  }
};
}  // namespace

std::string Lane::load(const Spec& s) {
  spec = s;
  int dg = s.degree, at = 0;
  bool shape = s.psi < Q && powq(s.psi, 256) == Q - 1 && (int)s.matrix.size() == 256 * s.rows * s.cols &&
               ((dg == 1 && s.rows == 8 && s.cols <= 8) || (dg == 2 && s.rows + s.cols == 16 && s.cols >= 8 && s.rows % 2 == 0));
  for (auto* w : {&s.w_r, &s.w_t, &s.w_h, &s.w_e}) shape &= !w->empty() && w->size() <= 23;
  if (!shape) return "shape";
  if (s.cap)
    for (auto* w : {&s.w_r, &s.w_e}) {
      long sum = 0;
      for (int v : *w) sum += v;
      if (sum) return "weights of the cap";
    }
  auto place = [&](int planes) { Array a{at, planes}; at += 16 * planes; return a; };
  t1 = place(s.w_t.size()), r = place(s.w_r.size()), e = place(s.w_e.size());
  for (auto& a : u) a = place(23);
  stages = std::make_shared<Stages>(spec);
  const Stages& st = *stages;
  std::vector<int> w23 = binary(23, 1);
  int hpos = 1 << 14;  // moved behind the committed bits below
  h = Array{hpos, (int)s.w_h.size()};
  std::vector<Terms> stage[6];
  for (int i = 0; i < 5; i++) stage[i].resize(i == 2 && dg == 2 ? s.rows / 2 : 4);
  for (int g = 0; g < 4; g++)
    for (int o = 0; o < 4; o++) {
      int z = 4 * g + o, c = dg == 2 ? z / 8 : 0, y = dg == 2 ? z % 8 : z;  // in stages 2 and 4, half c and index y
      for (int a = 0; a < 16; a++) {
        add_mod(stage[0][g], o, -1, -1, r, a, s.w_r, ON_NOTHING, [&](int, int) { return st.c1(z, a); });
        add_mod(stage[4][g], o, -1, a, u[3], 0, w23, ON_X, [&](int, int x) { return st.c5(z, a, st.low(x)); });
      }
      for (int b = 0; b < st.width; b++) {
        add_mod(stage[1][g], o, -1, -1, u[0], dg * b + c, w23, ON_X, [&](int, int x) { return st.c2(x, y, b); });
        add_mod(stage[3][g], o, -1, -1, u[2], st.value(c, b), w23, ON_NOTHING, [&](int, int) { return st.c4(b, y); });
      }
      subtract(stage[0][g], o, -1, z, u[0], 0);
      subtract(stage[1][g], o, -1, -1, u[1], st.value(c, y));
      subtract(stage[3][g], o, -1, -1, u[3], dg * y + c);
      u32 out = Q - st.c5_out(z);
      int dep = s.rows < 8 ? ON_J : ON_NOTHING;
      add_mod(stage[4][g], o, -1, -1, t1, z, s.w_t, dep, [&](int j, int) { return j < s.rows ? out : 0; });
      add_mod(stage[4][g], o, -1, -1, h, z, s.w_h, dep, [&](int j, int) { return j < s.rows ? out : 0; });
      add_mod(stage[4][g], o, -1, -1, e, z, s.w_e, ON_NOTHING, [&](int, int) { return out; });
      if (g >= (int)stage[2].size()) continue;
      // stage 3 at (j, x) = (low bits of s, a): polynomial i, and the half or the top bit of s
      int i = dg == 2 ? z / 2 : z % 8, top = dg == 2 ? z % 2 : z / 8;
      for (int j0 = 0; j0 < s.cols; j0++)
        for (int c2 = 0; c2 < dg; c2++)
          add_mod(stage[2][g], o, j0 < 8 ? j0 : s.rows + j0 - 8, -1, u[j0 < 8 ? 1 : 2], 8 * (dg == 2 ? c2 : top), w23, ON_BOTH,
                  [&](int j, int x) { return dg == 2 ? st.c3(i, top, j0, c2, x, j) : st.c3(i, 0, j0, 0, x, 8 * top + j); });
      subtract(stage[2][g], o, i, -1, u[2], 8 * top);
    }
  rows.clear();
  for (int i = 0; i < 5; i++) {
    quotient_bits[i] = add_quotients(stage[i], at, s.force_quotient);
    for (size_t g = 0; g < stage[i].size(); g++) rows.push_back(Row{{}, at + 4 * (int)g, quotient_bits[i]});
    at += 16 * quotient_bits[i];
  }
  if (s.cap) {
    sums_pos = at, at += SUM1_BITS + SUM2_BITS + REST_BITS;
    Address s1 = bit(-1, -1, sums_pos), s2 = bit(-1, -1, s1.pos + SUM1_BITS), rest = bit(-1, -1, s2.pos + SUM2_BITS), before = rest;
    before.kind = Address::PREVIOUS;
    stage[5].resize(3);
    for (int en = 0; en < 16; en++) add_square(stage[5][0], r, en, s.w_r), add_square(stage[5][en < SPLIT_E ? 1 : 2], e, en, s.w_e);
    add_plain(stage[5][0], s1, SUM1_BITS, -1), add_plain(stage[5][1], s2, SUM2_BITS, -1);
    add_plain(stage[5][2], s1, SUM1_BITS + SUM2_BITS + REST_BITS, 1);
    for (auto& l : stage[5][2])  // the three integers lie end to end: restart their weights
      if (l.at.kind == Address::BIT) l.tau[0][0] = 1 << (l.at.pos - (l.at.pos >= rest.pos ? rest.pos : l.at.pos >= s2.pos ? s2.pos : s1.pos));
    add_plain(stage[5][2], before, REST_BITS, -1, ON_BOTH);
    add(stage[5][2], Address(), 0, ON_BOTH, [&](int j, int x) { return j + x ? 0 : -long(s.cap); });
    for (int g = 0; g < 3; g++) rows.push_back(Row{});
  }
  bits = at, at = (at + 63) / 64 * 64;
  stride = at + 16 * h.planes;
  Builder b;
  for (auto& t : stage) {
    for (auto& row : t)
      for (auto& l : row)
        if (l.at.pos >= hpos) l.at.pos += at - hpos;
    if (!t.empty() && !b.cut(t)) return "a lane row needs more than ten nodes";
  }
  h.pos = at;
  nodes = b.nodes.size();
  if (nodes > 124 || rows.size() > 30) return "too many nodes";
  // nodes in the order of what their constants depend on
  auto dep = [&](int n) { int d = 0; for (auto& l : b.nodes[n]) d |= l.dep; return d; };
  std::vector<int> order(nodes), number(nodes);
  for (int n = 0; n < nodes; n++) order[n] = n;
  std::stable_sort(order.begin(), order.end(), [&](int x, int y) { return dep(x) > dep(y); });
  leaves.assign(NODES * LEAVES, Leaf());
  for (int n = 0; n < nodes; n++) {
    number[order[n]] = n, group_dep[n / 8] |= dep(order[n]);
    std::copy(b.nodes[order[n]].begin(), b.nodes[order[n]].end(), leaves.begin() + LEAVES * n);
  }
  for (size_t i = 0; i < rows.size(); i++)
    for (size_t a = 0; a < SIDE; a++) {
      rows[i].node[a] = a < b.left[i].size() ? number[b.left[i][a]] : nodes;
      rows[i].node[SIDE + a] = a < b.right[i].size() ? number[b.right[i][a]] : nodes;
    }
  for (auto& why : {check_quotients(), check_sums(), check_order()})
    if (!why.empty()) return why;
  Powers pow;
  for (auto& l : leaves) {
    l.c.clear();
    for (auto& t : l.tau) l.c.push_back(pow(t) + 1);
  }
  return "";
}

// Least and greatest value of a digit of a lane row, with or without its quotient
static void row_range(const Lane& l, const Row& row, int d, int o, bool with_quotient, long& lo, long& hi) {
  lo = hi = 0;
  for (int a = 0; a < 2 * SIDE; a++)
    for (int i = LEAVES * row.node[a]; i < LEAVES * (row.node[a] + 1); i++)
      if (with_quotient || !l.leaves[i].quotient) range(l.leaves[i], a < SIDE ? 1 : -1, d, o, lo, hi);
}
std::string Lane::check_quotients() const {
  for (auto& row : rows)
    for (int d = 0; d < 128 && row.quotient_pos >= 0; d++)
      for (int o = 0; o < 4; o++) {
        long lo, hi, half = 1L << (row.quotient_bits - 1);
        row_range(*this, row, d, o, false, lo, hi);
        if (ceil_q(lo) < -half || floor_q(hi) >= half) return "N1";
      }
  return "";
}
std::string Lane::check_sums() const {
  for (auto& row : rows)
    for (int d = 0; d < 128; d++)
      for (int o = 0; o < 4; o++) {
        long lo, hi;
        row_range(*this, row, d, o, true, lo, hi);
        if (-lo >= (1L << 32) - 1 || hi >= (1L << 32) - 1) return "N2";
      }
  return "";
}
std::string Lane::check_order() {
  const u64 primes[] = {3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721};
  u128 all = ~u128(0), product = 1;
  for (u64 p : primes) {
    product *= p;
    if (power(F(2), all / p) == F(1)) return "N3";
  }
  return product == all && power(F(2), all) == F(1) ? "" : "N3";
}
}  // namespace lane
