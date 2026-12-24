// loader.h: prepares a program for the wrapping layer (Appendix C, "Programs" and Lemma C4). It finds the bits that
// constraints force, the calls and values that the verifier computes from the exports, the copies of output lanes,
// the extra lanes z, and the stage and place of each product.
#pragma once
#include <algorithm>
#include <array>
#include <bitset>
#include <map>
#include <stdexcept>
#include <string>
#include "machine.h"

namespace wrap {
struct Refuse : std::runtime_error {
  using std::runtime_error::runtime_error;
};
struct Export { // the bits of a lane that the prover sends
  u32 lane;
  u64 mask;
};
struct Options {
  int group = 16, grain = 32; // bits are left out of the table in pieces of grain bits, for group calls at once
  int slice = -1;             // test of Lemma C4(b): every tag names a slice below this one; -1 for no test
  bool first_stage = false;   // products are handled one layer lower, down to layer 1
  int unit_bits = -1;         // for the unit option, with 2^unit_bits units
};
enum { IN = 0, W1 = 25, W2 = 50, Z0 = 75, WIDTH = 320 }; // lanes of row(c); left factors at one call

struct Ref { // map(lane << 64 half), for a lane of the program whose bits are known
  u32 lane, map, half;
};
struct Term { // the same for lane j of row(call), or of its output; group numbers the triples (j, map, half)
  u32 call, j, map, half, group;
  bool out;
};
struct Form { // a view or a linear constraint: constant + known lanes + lanes of the table
  K c = 0;
  vector<Ref> known;
  vector<Term> terms;
};
struct Stage { // left factor e sits at call e / WIDTH; it meets right[i] in the sum owner[i], first[e] <= i < first[e+1]
  vector<u32> left, first, right, owner;
  vector<u32> left_at, right_at, owner_at; // their places among the weights
  u32 calls() const { return (left.size() + WIDTH - 1) / WIDTH; }
};

struct Layout {
  Program g;
  vector<Export> exports;
  Options opt;
  int N = 0, l = 0, Z = 0, lanes = 0;  // calls, bits of a call's index, extra lanes, lanes of a row
  vector<u32> slot;                    // the program's number of call c, or NOL
  int unit = 0;                        // calls in a unit: call c is number c mod unit of unit c / unit
  vector<u64> read;                    // bits of Out that are tied, by number in the unit and lane
  struct Tie {                         // what lanes 2 pair and 2 pair + 1 of Out equal
    u32 call, pair;
    Form form;
  };
  vector<Tie> ties;
  vector<u64> dropped;                 // bits of row(c) that are not committed, N rounded up to groups, by lanes
  vector<std::pair<u32, u32>> extra;   // (place in the table, lane of the program) for hints and copies
  vector<u8> pub;                      // wires that the verifier computes
  vector<u8> depth;
  vector<u32> zero;                    // constraints on wires
  vector<Form> rows;                   // linear constraints on lanes
  vector<u32> early, sums[8];          // sums that feed no product; the others, by the layer that pulls them
  vector<u32> views;                   // wires that read lanes
  vector<Form> view_form;
  vector<u8> feeds;
  Stage stage[7];
  // The same sums as one stream for each list, over the places of the weights. A sum is: its place, the numbers of
  // plain terms, of terms with a known coefficient and of known products, and then those terms. Coefficients are
  // numbered in (constants, known values).
  vector<u32> place_of, coefficients, code[9];
  vector<std::array<u32, 3>> groups[2]; // (j, map, half) for rows and for outputs
  int weight_bits = 0;                  // constraints number at most 2^weight_bits
  // dropped bits: constant ones by (lane, value), with their calls; the others by (call, lane)
  std::map<std::pair<u32, u64>, vector<u32>> constant_bits;
  vector<std::pair<u32, u32>> public_bits;
  struct Op { // one step of the verifier's own evaluation
    enum { TIE, CALL, WIRE, FORCE, INVERT } t;
    u32 a, b;
    u64 mask;
  };
  struct Solve {
    u32 lane, bit;
    K mask;
  };
  vector<Op> ops;
  vector<Solve> solves;
  vector<u32> inverted; // hints that are inverses, which are computed together
  vector<u32> public_zero; // constraints that the verifier checks itself
  vector<Form> public_rows;
  Machine base;            // values of the constant lanes and wires

  size_t constraints() const { return zero.size() + rows.size(); }
  size_t padded() const { return dropped.size() / lanes; }
  int export_bits() const {
    int n = 0;
    for (auto &e : exports) n += __builtin_popcountll(e.mask);
    return n;
  }
  K value(const Machine &m, const Form &f) const {
    K c = f.c;
    for (auto &r : f.known) c ^= apply_map(g, r.map, K(m.lane[r.lane] & known[r.lane]) << 64 * r.half);
    return c;
  }
  // The verifier's part of the program: from x and the exported lanes to all public values. False if a check fails.
  bool evaluate(Machine &m, const u64 *x, const u64 *sent) const {
    for (size_t i = 0; i < exports.size(); i++) {
      u64 &a = m.lane[exports[i].lane];
      a = (a & ~exports[i].mask) | (sent[i] & exports[i].mask);
    }
    for (auto &o : ops) step(m, o, x);
    for (u32 a : public_zero)
      if (m.wire[a]) return false;
    for (auto &f : public_rows)
      if (value(m, f)) return false;
    return true;
  }

  Layout(const Program &p, vector<Export> ex, Options o) : g(p), exports(ex), opt(o), base(g) {
    validate();
    known.assign(lane_count(g), 0), pub.assign(g.w.size(), 0), own.assign(g.ncall, 0), forcing.assign(g.az.size(), NOL);
    tried.assign(g.az.size(), 0);
    need.resize(g.mp.size() / 64);
    for (size_t i = 0; i < g.mp.size(); i++) need[i / 64] |= u64(g.mp[i] != 0) << i % 64;
    for (int i = 0; i < 128; i++)
      if (g.mp[i] != K(1) << i) throw Refuse("map 0 is not the identity");
    propagate(false);
    for (auto &s : ops) step(base, s, nullptr);
    ops.clear();
    constant = known;
    fixed = pub;
    for (auto &e : exports) {
      if (e.mask & known[e.lane]) throw Refuse("an exported bit is constant");
      known[e.lane] |= e.mask;
    }
    propagate(true);
    for (auto &e : exports)
      if (is_out(e.lane) && own[e.lane / 50]) throw Refuse("the verifier computes an exported lane");
    for (size_t i = 0; i < g.az.size(); i++)
      if (u32 a = g.az[i]; !pub[a])
        zero.push_back(a);
      else if (!fixed[a])
        public_zero.push_back(a);
      else if (base.wire[a])
        throw Refuse("a constant constraint is false");
    schedule();
    compile();
    order_calls();
    place();
    if (opt.slice >= 0)
      for (u32 s = 0; s < g.ncall; s++) { // the verifier's own calls too
        u32 t = 50 * s + 40;
        u64 m = u64(255) << 56 | u64(3) << 38, v = base.lane[t];
        bool ok = (constant[t] & m) == m && v >> 56 == 0x9f && int(v >> 38 & 3) < opt.slice;
        for (int i = 1; i < 5; i++) ok &= !~constant[t + 2 * i] && !base.lane[t + 2 * i];
        if (!ok) throw Refuse("a tag does not name a lower slice");
      }
  }

  // The outputs of the calls that the verifier makes from the exports; the layer hashes them before its first challenge.
  vector<u64> generated(const Machine &m) const {
    vector<u64> o;
    for (auto &s : ops)
      for (int i = 0; i < 25 && s.t == Op::CALL; i++) o.push_back(m.lane[50 * s.a + 2 * i + 1]);
    return o;
  }
  // Everything that the proof depends on, as words for the format digest.
  vector<u64> serialize() const {
    vector<u64> o = {u64(N), u64(l), u64(Z), u64(opt.group), u64(opt.grain), u64(opt.slice + 1), opt.first_stage,
                     g.ncall, g.nhint, g.npub, g.symbol_map, u64(opt.unit_bits + 1), g.w.size(), g.fx.size(), exports.size()};
    auto put = [&](auto &v) {
      size_t n = v.size() * sizeof v[0], at = o.size() + 1;
      o.push_back(n), o.resize(at + (n + 7) / 8), memcpy(&o[at], v.data(), n);
    };
    for (auto &w : g.w)
      o.insert(o.end(), {w.t | u64(w.op) << 8 | u64(w.map) << 32, w.k | u64(w.src) << 32, w.ln[0] | u64(w.ln[1]) << 32,
                         w.ln[2] | u64(w.ln[3]) << 32, w.x0 | u64(w.nx) << 32, w.l0 | u64(w.nl) << 32,
                         w.p0 | u64(w.np) << 32});
    put(g.X), put(g.az), put(g.L), put(g.P), put(g.kc), put(g.mp);
    for (auto &f : g.fx) {
      for (u32 a : f.ln) o.push_back(a);
      o.insert(o.end(), {u64(f.c), u64(f.c >> 64)});
    }
    for (auto &e : exports) o.insert(o.end(), {e.lane, e.mask});
    put(slot), put(dropped), put(extra), put(zero), put(read);
    for (auto &s : stage) put(s.left), put(s.first), put(s.right), put(s.owner);
    return o;
  }

  vector<u64> known, constant, need; // masks: by lane, by lane, and the bits that a half of a map reads
  vector<u8> fixed;                  // constant wires
  vector<u32> forcing;               // for a constraint that forces bits, the view through which it does
private:
  vector<u8> own; // calls that the verifier makes
  vector<u32> call_of;
  static bool is_out(u32 p) { return p & 1; }
  bool is_hint(u32 p) const { return p / 50 >= g.ncall; }

  void validate() const {
    u32 nl = lane_count(g), nw = g.w.size();
    bool ok = g.mp.size() >= 128 && g.mp.size() % 128 == 0 && g.kc.size() && !g.kc[0];
    auto lane = [&](u32 p) { ok &= p == NOL || p < nl && !(is_hint(p) && is_out(p)); };
    vector<u8> hinted(nl);
    for (u32 i = 0; i < nw && ok; i++) {
      auto &w = g.w[i];
      ok &= w.t < 4 && w.map < g.mp.size() / 128;
      if (w.t == 0)
        for (u32 p : w.ln) lane(p), ok &= p == NOL || !is_hint(p) || hinted[p];
      if (w.t == 3) {
        ok &= w.src < i && w.op < 3 && w.k < g.mp.size() / 128 && w.ln[0] < nl && w.ln[2] < nl && w.ln[1] == NOL && w.ln[3] == NOL;
        ok = ok && w.ln[0] % 50 % 4 == 0 && w.ln[2] == w.ln[0] + 2 && is_hint(w.ln[0]) && is_hint(w.ln[2]) && !hinted[w.ln[0]]++ && !hinted[w.ln[2]]++;
      }
      for (u32 j = 0; w.t == 3 && w.op == 2 && j < 8 && ok; j++) ok = w.x0 + 8ull <= g.X.size() && g.X[w.x0 + j] < i && g.symbol_map < g.mp.size() / 128;
      if (w.t == 2) ok &= w.k < g.npub;
      if (w.t != 1) continue;
      ok &= w.k < g.kc.size() && u64(w.x0) + w.nx <= g.X.size() && u64(w.l0) + w.nl <= g.L.size() &&
            u64(w.p0) + w.np <= g.P.size();
      for (u32 j = 0; j < w.nx && ok; j++) ok &= g.X[w.x0 + j] < i;
      for (u32 j = 0; j < w.nl && ok; j++) ok &= g.L[w.l0 + j].w < i && g.L[w.l0 + j].c < g.kc.size();
      for (u32 j = 0; j < w.np && ok; j++) ok &= g.P[w.p0 + j].u < i && g.P[w.p0 + j].v < i;
    }
    for (u32 a : g.az) ok &= a < nw;
    for (auto &f : g.fx)
      for (u32 p : f.ln) lane(p);
    vector<u8> exported(nl);
    for (auto &e : exports) ok = ok && e.lane < nl && !is_hint(e.lane) && !exported[e.lane]++;
    if (!ok) throw Refuse("malformed program");
  }
  static std::array<u32, 3> half_of(const Fx &f, int h) { return {f.ln[2 * h], f.ln[2 * h + 1], f.ln[4 + h]}; }
  void step(Machine &m, const Op &o, const u64 *x) const {
    if (o.t == Op::CALL) m.call(o.a);
    if (o.t == Op::WIRE) m.eval(o.a, x);
    if (o.t == Op::INVERT) {
      vector<K> t;
      for (u32 i = o.a; i < o.b; i++) t.push_back(m.wire[g.w[inverted[i]].src]);
      inv_many(t.data(), t.size());
      for (u32 i = o.a; i < o.b; i++) {
        auto &w = g.w[inverted[i]];
        m.wire[inverted[i]] = t[i - o.a], m.lane[w.ln[0]] = u64(t[i - o.a]), m.lane[w.ln[2]] = u64(t[i - o.a] >> 64);
      }
    }
    if (o.t == Op::TIE) m.lane[o.b] ^= u64(m.row(g.fx[o.a / 2]) >> 64 * (o.a & 1)) & o.mask;
    if (o.t == Op::FORCE) { // with the forced bits at 0, the constraint's value is what they must cancel
      for (u32 i = o.b; i < o.mask; i++) m.lane[solves[i].lane] &= ~(u64(1) << solves[i].bit);
      u32 a = g.az[o.a];
      m.eval(forcing[o.a], x), m.eval(a, x);
      for (u32 i = o.b; i < o.mask; i++) {
        K t = m.wire[a] & solves[i].mask;
        m.lane[solves[i].lane] |= u64(__builtin_parityll(u64(t) ^ u64(t >> 64))) << solves[i].bit;
      }
    }
  }
  u64 unknown(const Wire &w, int i) const { return w.ln[i] == NOL ? 0 : need[2 * w.map + i / 2] & ~known[w.ln[i]]; }
  void propagate(bool with_x) {
    for (bool more = true; more;) {
      more = false;
      for (u32 i = 0; i < 2 * g.fx.size(); i++) {
        auto h = half_of(g.fx[i / 2], i & 1);
        for (int a = 0; a < 3; a++) {
          u64 m = h[a] == NOL ? 0 : ~known[h[a]];
          for (int b = 0; b < 3; b++)
            if (b != a && h[b] != NOL) m &= h[b] == h[a] ? 0 : known[h[b]];
          if (m) ops.push_back({Op::TIE, i, h[a], m}), known[h[a]] |= m, more = true;
        }
      }
      for (u32 s = 0; s < g.ncall; s++) {
        u64 m = own[s] ? 0 : ~u64(0);
        for (int i = 0; i < 25; i++) m &= known[50 * s + 2 * i];
        if (~m) continue;
        ops.push_back({Op::CALL, s}), own[s] = more = true;
        for (int i = 0; i < 25; i++) known[50 * s + 2 * i + 1] = m;
      }
      u32 from = inverted.size();
      for (u32 i = 0; i < g.w.size(); i++) {
        auto &w = g.w[i];
        if (pub[i]) continue;
        bool p = w.t == 2 ? with_x : w.t != 3 || pub[w.src];
        for (u32 j = 0; w.t == 3 && w.op == 2 && j < 8; j++) p &= pub[g.X[w.x0 + j]];
        if (w.t == 0)
          for (int j = 0; j < 4; j++) p &= !unknown(w, j);
        if (w.t == 1) {
          for (u32 j = 0; j < w.nx; j++) p &= pub[g.X[w.x0 + j]];
          for (u32 j = 0; j < w.nl; j++) p &= pub[g.L[w.l0 + j].w];
          for (u32 j = 0; j < w.np; j++) p &= pub[g.P[w.p0 + j].u] & pub[g.P[w.p0 + j].v];
        }
        if (!p) continue;
        if (w.t == 3 && w.op == 1 && !w.k && !w.map) {
          inverted.push_back(i);
          continue;
        }
        ops.push_back({Op::WIRE, i}), pub[i] = more = true;
        if (w.t == 3) known[w.ln[0]] = known[w.ln[2]] = ~u64(0);
      }
      if (from < inverted.size()) ops.push_back({Op::INVERT, from, u32(inverted.size())}), more = true;
      for (u32 i = from; i < inverted.size(); i++) pub[inverted[i]] = 1, known[g.w[inverted[i]].ln[0]] = known[g.w[inverted[i]].ln[2]] = ~u64(0);
      for (u32 i = 0; i < g.az.size(); i++)
        if (!pub[g.az[i]]) more |= force(i);
    }
  }
  // A constraint "view + public value = 0" forces those unknown bits of inputs that it determines by themselves.
  bool force(u32 i) {
    u32 v = g.az[i];
    if (auto &s = g.w[v]; s.t == 1) {
      int n = 0;
      for (u32 j = 0; j < s.nx; j++)
        if (!pub[g.X[s.x0 + j]]) v = g.X[s.x0 + j], n++;
      for (u32 j = 0; j < s.nl; j++) n += 2 * !pub[g.L[s.l0 + j].w];
      for (u32 j = 0; j < s.np; j++) n += 2 * !(pub[g.P[s.p0 + j].u] & pub[g.P[s.p0 + j].v]);
      if (n != 1) return false;
    }
    auto &w = g.w[v];
    if (w.t) return false;
    typedef std::bitset<256> Set;
    vector<std::pair<Set, K>> equation(128); // the unknown bits that a sum of the view's output bits reads, and that sum
    Set inputs, all;
    for (int j = 0; j < 4; j++)
      for (u64 m = unknown(w, j); m; m &= m - 1) {
        int b = __builtin_ctzll(m), first = 0;
        while (w.ln[first] != w.ln[j]) first++;
        K image = apply_map(g, w.map, K(1) << (64 * (j / 2) + b));
        for (int o = 0; o < 128; o++)
          if (image >> o & 1) equation[o].first.flip(64 * first + b);
        all[64 * first + b] = 1, inputs[64 * first + b] = !is_out(w.ln[j]) && !is_hint(w.ln[j]);
      }
    if (inputs.none() || tried[i] == all.count()) return false;
    tried[i] = all.count();
    for (int o = 0; o < 128; o++) equation[o].second = K(1) << o;
    for (int o = 0; o < 128; o++)
      if (size_t p = equation[o].first._Find_first(); p < 256)
        for (int e = 0; e < 128; e++)
          if (e != o && equation[e].first[p]) equation[e].first ^= equation[o].first, equation[e].second ^= equation[o].second;
    size_t from = solves.size();
    for (auto &[bits, mask] : equation)
      if (size_t p = bits._Find_first(); bits.count() == 1 && inputs[p])
        solves.push_back({w.ln[p / 64], u32(p % 64), mask}), known[w.ln[p / 64]] |= u64(1) << p % 64;
    if (from == solves.size()) return false;
    forcing[i] = v, ops.push_back({Op::FORCE, i, u32(from), solves.size()});
    return true;
  }
  vector<u32> tried;

  // Calls with the same known pieces sit together, so that whole groups can drop them.
  void order_calls() {
    auto key = [&](u32 s) {
      u64 k = 0;
      for (int h = 0; h < 50; h++) k = k << 1 | !u32(~known[50 * s + (h & ~1)] >> 32 * (h & 1));
      return k;
    };
    for (u32 s = 0; s < g.ncall; s++)
      if (!own[s]) slot.push_back(s);
    std::stable_sort(slot.begin(), slot.end(), [&](u32 a, u32 b) {
      return std::make_pair(__builtin_popcountll(key(a)), key(a)) < std::make_pair(__builtin_popcountll(key(b)), key(b));
    });
    N = slot.size(), l = std::max(ceil_log2(N), 5);
    if (opt.unit_bits >= 0) { // calls that read the same bits of Out share a number, one in each unit
      vector<u64> bits(known.size());
      for (u32 i : views)
        for (int j = 0; j < 4; j++)
          if (unknown(g.w[i], j)) bits[g.w[i].ln[j]] |= need[2 * g.w[i].map + j / 2];
      for (auto &f : g.fx)
        for (u32 p : f.ln)
          if (p != NOL) bits[p] = ~u64(0);
      for (auto &e : exports) bits[e.lane] |= e.mask;
      auto reads = [&](u32 s) {
        vector<u64> k;
        for (int i = 25; i--;) k.push_back(bits[50 * s + 2 * (i + 5 * (i < 20) - 20 * (i >= 20 && i < 25)) + 1]);
        return k;
      };
      std::stable_sort(slot.begin(), slot.end(), [&](u32 a, u32 b) { return reads(a) > reads(b); });
      l = opt.unit_bits, unit = (N + (1 << l) - 1) >> l, read.assign(25 * unit, 0);
      vector<u32> t(unit << l, NOL);
      for (int s = 0; s < N; s++) {
        t[s % (1 << l) * unit + (s >> l)] = slot[s];
        for (int i = 0; i < 25; i++) read[25 * (s >> l) + i] |= bits[50 * slot[s] + 2 * i + 1];
      }
      slot = t;
    } else
      for (auto &s : stage)
        if (s.calls() > 1u << l) throw Refuse("too many left factors in a stage");
    call_of.assign(g.ncall, NOL);
    for (size_t c = 0; c < slot.size(); c++)
      if (slot[c] != NOL) call_of[slot[c]] = c;
  }
  template <class F> void operands(const Wire &w, F f) const { // f(wire, is a factor of a product of unknowns)
    for (u32 j = 0; j < w.nx; j++) f(g.X[w.x0 + j], false);
    for (u32 j = 0; j < w.nl; j++) f(g.L[w.l0 + j].w, false);
    for (u32 j = 0; j < w.np; j++) {
      auto p = g.P[w.p0 + j];
      f(p.u, !pub[p.v]), f(p.v, !pub[p.u]);
    }
  }
  void schedule() {
    size_t n = g.w.size();
    vector<u8> used(n);
    feeds.assign(n, 0), depth.assign(n, 0);
    for (u32 a : zero) used[a] = 1;
    for (u32 i = n; i--;)
      if (used[i] && g.w[i].t == 1)
        operands(g.w[i], [&](u32 x, bool f) {
          if (!pub[x]) used[x] = 1, feeds[x] |= f | feeds[i];
        });
    struct Product {
      u32 u, v, owner;
    };
    vector<Product> at[7];
    int shift = !opt.first_stage;
    for (u32 i = 0; i < n; i++) {
      if (!used[i]) continue;
      auto &w = g.w[i];
      if (w.t != 1) {
        views.push_back(i);
        continue;
      }
      operands(w, [&](u32 x, bool f) {
        if (!pub[x]) depth[i] = std::max<int>(depth[i], depth[x] + f);
      });
      if (depth[i] + shift > 6) throw Refuse("products are nested too deep");
      for (u32 j = 0; j < w.np; j++)
        if (auto p = g.P[w.p0 + j]; !pub[p.u] && !pub[p.v])
          at[1 + shift + std::max(depth[p.u], depth[p.v])].push_back({p.u, p.v, i});
      (feeds[i] ? sums[depth[i] + shift] : early).push_back(i);
    }
    std::reverse(early.begin(), early.end());
    for (auto &s : sums) std::reverse(s.begin(), s.end());
    for (int d = 1; d <= 6; d++) { // a cover of the products by left factors: the end of higher degree, then pruned
      vector<u32> degree(n), load(n);
      for (auto &p : at[d]) degree[p.u]++, degree[p.v]++;
      for (auto &p : at[d]) {
        if (std::make_pair(degree[p.v], p.u) > std::make_pair(degree[p.u], p.v)) std::swap(p.u, p.v);
        load[p.u]++;
      }
      for (auto &p : at[d])
        if (load[p.u] == 1 && load[p.v] && p.u != p.v) load[p.u]--, load[p.v]++, std::swap(p.u, p.v);
      std::stable_sort(at[d].begin(), at[d].end(), [](auto &a, auto &b) { return a.u < b.u; });
      Stage &s = stage[d];
      for (auto &p : at[d]) {
        if (s.left.empty() || s.left.back() != p.u) s.left.push_back(p.u), s.first.push_back(s.right.size());
        s.right.push_back(p.v), s.owner.push_back(p.owner);
      }
      s.first.push_back(s.right.size());
    }
  }
  void compile() {
    u32 n = 0;
    place_of.assign(g.w.size(), NOL);
    for (u32 i : early) place_of[i] = n++;
    for (int d = 7; d >= 0; d--)
      for (u32 i : sums[d]) place_of[i] = n++;
    for (u32 i : views) place_of[i] = n++;
    vector<u32> number(g.w.size(), NOL);
    g.kc.push_back(1);
    u32 one = g.kc.size() - 1;
    auto known = [&](u32 x) {
      if (number[x] == NOL) number[x] = g.kc.size() + coefficients.size(), coefficients.push_back(x);
      return number[x];
    };
    for (int d = 0; d < 9; d++)
      for (u32 i : d < 8 ? sums[d] : early) {
        auto &w = g.w[i];
        vector<u32> plain, scaled, fixed;
        auto term = [&](u32 x, u32 c) {
          if (pub[x])
            fixed.insert(fixed.end(), {known(x), c});
          else if (c == one)
            plain.push_back(place_of[x]);
          else
            scaled.insert(scaled.end(), {place_of[x], c});
        };
        if (g.kc[w.k]) fixed = {w.k, one};
        for (u32 j = 0; j < w.nx; j++) term(g.X[w.x0 + j], one);
        for (u32 j = 0; j < w.nl; j++) term(g.L[w.l0 + j].w, g.L[w.l0 + j].c);
        for (u32 j = 0; j < w.np; j++)
          if (auto p = g.P[w.p0 + j]; pub[p.u] | pub[p.v]) pub[p.u] ? term(p.v, known(p.u)) : term(p.u, known(p.v));
        auto &c = code[d];
        c.insert(c.end(), {place_of[i], u32(plain.size()), u32(scaled.size() / 2), u32(fixed.size() / 2)});
        for (auto v : {&plain, &scaled, &fixed}) c.insert(c.end(), v->begin(), v->end());
      }
    for (auto &s : stage) {
      for (u32 x : s.left) s.left_at.push_back(place_of[x]);
      for (u32 x : s.right) s.right_at.push_back(place_of[x]);
      for (u32 x : s.owner) s.owner_at.push_back(place_of[x]);
    }
  }
  void place() {
    // lanes that need a place among the z: hints, and outputs that feed a product and equal no input lane
    std::map<u32, std::pair<u32, u64>> alias;
    for (auto &f : g.fx)
      for (int h = 0; h < 2; h++) {
        u32 in = NOL, out = NOL, n = 0;
        for (u32 p : half_of(f, h))
          if (p != NOL) n++, (is_out(p) ? out : in) = p;
        if (n == 2 && in != NOL && out != NOL && !is_hint(in) && !own[in / 50] && ~known[out]) alias.insert({out, {in, u64(f.c >> 64 * h)}});
      }
    vector<u32> want, copies;
    vector<u8> seen(known.size());
    for (u32 i : views)
      for (int j = 0; j < 4; j++)
        if (u32 p = g.w[i].ln[j]; unknown(g.w[i], j) && !seen[p]) {
          if (is_hint(p)) seen[p] = seen[mate(p)] = 1, want.push_back(std::min(p, mate(p))), want.push_back(std::max(p, mate(p)));
          if (is_out(p) && feeds[i] && !alias.count(p) && !unit) seen[p] = 1, copies.push_back(p);
        }
    auto tied = [&](u32 p) { return read[25 * (call_of[p / 50] % unit) + p % 50 / 2]; };
    for (u32 s : slot)
      for (u32 p = 50 * s + 1; unit && s != NOL && p < 50 * s + 50; p += 2)
        if (tied(p) & ~known[p] && !alias.count(p)) copies.push_back(p);
    std::sort(copies.begin(), copies.end());
    want.insert(want.end(), copies.begin(), copies.end());
    size_t G = opt.group, padded = (slot.size() + G - 1) / G * G, pairs = (want.size() + 1) / 2;
    Z = 2 * ((pairs + padded - 1) / padded), lanes = Z0 + Z;
    dropped.assign(padded * lanes, 0), slot.resize(padded, NOL);
    std::map<u32, u32> where;
    for (size_t i = 0; i < want.size(); i++) {
      size_t c = i / 2 % padded, j = Z0 + 2 * (i / 2 / padded) + i % 2;
      extra.push_back({c * lanes + j, want[i]}), where[want[i]] = c * lanes + j;
    }
    for (size_t c = 0; c < padded; c += G)
      for (int j = 0; j < lanes; j++) {
        u64 m = j < W1 || j >= Z0 || slot[c] == NOL ? ~u64(0) : 0;
        if (j >= Z0 && 2 * ((j - Z0) / 2 * padded + c) + (j - Z0) % 2 < want.size()) m = 0;
        for (size_t i = c; i < c + G && slot[i] != NOL && j < W1; i++) m &= known[50 * slot[i] + 2 * j];
        if (opt.grain == 32) m = (~u32(m) ? 0 : 0xffffffffull) | (~u32(m >> 32) ? 0 : 0xffffffffull << 32);
        for (size_t i = c; i < c + G; i++) dropped[i * lanes + j] = m;
      }
    for (u32 p : copies)
      if (unit) dropped[where[p]] = ~tied(p);
    for (u32 c = 0; c < padded; c++)
      for (u32 j = 0; j < 25 && slot[c] != NOL; j++) {
        u32 p = 50 * slot[c] + 2 * j;
        if (u64 m = dropped[c * lanes + j]; m & ~constant[p])
          public_bits.push_back({c, j});
        else if (m & base.lane[p])
          constant_bits[{j, m & base.lane[p]}].push_back(c);
      }
    std::map<std::array<u32, 3>, u32> index[2];
    auto term = [&](Form &f, u32 c, u32 j, bool out, u32 map, u32 half) {
      auto it = index[out].insert({{j, map, half}, u32(groups[out].size())});
      if (it.second) groups[out].push_back({j, map, half});
      f.terms.push_back({c, j, map, half, it.first->second, out});
    };
    // literal: the form is what ties known bits to the table, so it reads the table wherever the table holds them
    auto add = [&](Form &f, u32 p, u32 map, u32 half, bool literal, bool feeds_product) {
      if (p == NOL) return;
      u64 m = need[2 * map + half];
      if (unit && is_out(p)) literal &= where.count(p) || alias.count(p), feeds_product = true; // only its tie reads a lane of Out
      bool away = is_hint(p) ? !where.count(p) : own[p / 50] || !is_out(p) && !(m & ~dropped[call_of[p / 50] * lanes + p % 50 / 2]);
      if (away || !literal && !(m & ~known[p])) {
        if (m & ~constant[p])
          f.known.push_back({p, map, half});
        else
          f.c ^= apply_map(g, map, K(base.lane[p] & m) << 64 * half);
      } else if (is_hint(p) || is_out(p) && feeds_product && where.count(p))
        term(f, where[p] / lanes, where[p] % lanes, false, map, half);
      else if (is_out(p) && feeds_product) {
        auto [in, c] = alias.at(p);
        f.c ^= apply_map(g, map, K(c & m) << 64 * half), term(f, call_of[in / 50], in % 50 / 2, false, map, half);
      } else
        term(f, call_of[p / 50], p % 50 / 2, is_out(p), map, half);
    };
    auto finish = [&](Form &f) {
      if (f.terms.size())
        rows.push_back(f);
      else if (f.known.size())
        public_rows.push_back(f);
      else if (f.c)
        throw Refuse("a constant constraint is false");
    };
    for (u32 i : views) {
      view_form.emplace_back();
      for (int j = 0; j < 4; j++) add(view_form.back(), g.w[i].ln[j], g.w[i].map, j / 2, false, feeds[i]);
    }
    Form pending; // halves that are left are paired again, two to a constraint
    int half = 0;
    auto tie = [&](std::array<u32, 3> h, u64 c) {
      Form f;
      for (u32 p : h) add(f, p, 0, half, true, false);
      f.c ^= K(c) << 64 * half;
      if (f.terms.empty()) return finish(f);
      pending.c ^= f.c;
      pending.known.insert(pending.known.end(), f.known.begin(), f.known.end());
      pending.terms.insert(pending.terms.end(), f.terms.begin(), f.terms.end());
      if (!(half ^= 1)) finish(pending), pending = Form();
    };
    for (auto &f : g.fx)
      for (int h = 0; h < 2; h++) {
        auto t = half_of(f, h);
        bool replaced = false; // by the tie of its lane of Out
        for (u32 p : t)
          if (unit && alias.count(p) && alias[p].second == u64(f.c >> 64 * h))
            replaced |= std::count(t.begin(), t.end(), NOL) == 1 && std::count(t.begin(), t.end(), alias[p].first);
        if (!replaced) tie(t, u64(f.c >> 64 * h));
      }
    for (u32 c = 0; c < padded && unit; c++)
      for (u32 i = 0; i < 25 && slot[c] != NOL; i++)
        if (u32 p = 50 * slot[c] + 2 * i + 1; tied(p)) {
          ties.push_back({c, i / 2, {}});
          add(ties.back().form, p, mask_map(tied(p), i & 1), i & 1, false, true);
        }
    for (u32 p : unit ? vector<u32>() : copies) {
      term(pending, where[p] / lanes, where[p] % lanes, false, 0, half);
      tie({p, NOL, NOL}, 0);
    }
    finish(pending);
    auto equals_known = [&](vector<Ref> refs) {
      Form f;
      for (auto &r : refs) {
        size_t n = f.terms.size();
        Form t;
        add(t, r.lane, r.map, r.half, true, false);
        if (t.terms.empty()) continue;
        f.c ^= t.c, f.terms.push_back(t.terms[0]), add(f, r.lane, r.map, r.half, false, false);
        if (f.terms.size() != n + 1) abort();
      }
      finish(f);
    };
    for (u32 v : forcing)
      if (v != NOL) {
        vector<Ref> r;
        for (u32 j = 0; j < 4; j++)
          if (g.w[v].ln[j] != NOL && !unknown(g.w[v], j)) r.push_back({g.w[v].ln[j], g.w[v].map, j / 2});
        equals_known(r);
      }
    for (auto &e : exports) equals_known({{e.lane, mask_map(e.mask, 0), 0}});
    weight_bits = ceil_log2(constraints());
    if (weight_bits > 32 || l + 7 > 32 || l + ceil_log2(38 * unit) + 1 > 32) throw Refuse("program too large");
  }
  u32 mate(u32 p) const { return p % 50 % 4 ? p - 2 : p + 2; }
  std::map<std::pair<u64, int>, u32> masks;
  u32 mask_map(u64 m, int half) {
    if (!~m) return 0;
    if (u32 &at = masks[{m, half}]; !at) {
      at = g.mp.size() / 128;
      for (int i = 0; i < 128; i++) g.mp.push_back(K(m) << 64 * half & K(1) << i);
      need.push_back(half ? 0 : m), need.push_back(half ? m : 0);
    }
    return masks[{m, half}];
  }
};
} // namespace wrap
