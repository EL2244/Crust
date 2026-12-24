// emit.cpp: see emit.h.
// The verifier's weights pass through six layers and five stages, one product each. To keep the depth down, the
// program meets in the middle: it pulls weights down from the top, pushes the final linear form up from the bottom,
// and takes the inner product of the two. For Wrap itself, which a batch absorbs at any depth, it only pulls down.
#include "emit.h"
#include <memory>
#include <set>
#include "builder.h"

namespace wrap {
namespace {
// A tensor product of factors of two, four or eight entries, cut into two halves whose entries are made on demand.
struct Tensor {
  vector<Exprs> factor;
  int bits_low = 0, split, limit; // entries of the halves have depth at most limit
  std::map<u32, Expr> half[2], whole;
  Tensor(vector<Exprs> f, int split, int limit) : factor(f), split(split), limit(limit) {
    for (int i = 0; i < split; i++) bits_low += ceil_log2(f[i].size());
  }
  std::map<std::array<u32, 3>, Expr> memo;
  Expr range(int a, int b, u32 i, int d) { // factors a .. b - 1 at index i, at depth at most d
    if (a == b) return Expr(1);
    auto it = memo.find({u32(a), u32(b), i});
    if (it == memo.end()) {
      Expr e = factor[a][i % factor[a].size()];
      if (b > a + 1) {
        int m = (a + b + 1) / 2, bits = 0;
        for (int j = a; j < m; j++) bits += ceil_log2(factor[j].size());
        e = range(a, m, i & ((1 << bits) - 1), d ? d - 1 : 3) * range(m, b, i >> bits, d ? d - 1 : 3);
      }
      it = memo.insert({{u32(a), u32(b), i}, share(e)}).first;
    }
    return it->second = Builder::now->bounded(it->second, d);
  }
  Expr low(u32 i, int d) { return range(0, split, i & ((1 << bits_low) - 1), d); }
  Expr high(u32 i, int d) { return range(split, factor.size(), i >> bits_low, d); }
  Expr operator()(u32 i) {
    auto it = whole.find(i);
    if (it == whole.end()) it = whole.insert({i, low(i, limit) * high(i, limit)}).first, share(it->second);
    return it->second;
  }
};
// factors (1, x) or (1 + x, x); the two challenges of a paired round make one factor (1, x, y, x y)
vector<Exprs> factors(const Exprs &x, bool eq, bool paired) {
  vector<Exprs> f;
  for (size_t i = 0; i < x.size(); i++)
    if (paired && i + 1 < x.size()) {
      Expr a = x[i], b = x[++i], c = a * b;
      share(c);
      f.push_back({K(1), a, b, c});
    } else
      f.push_back({eq ? x[i] ^ K(1) : Expr(1), x[i]});
  return f;
}

struct Emitter {
  const Format &f;
  const Layout &L;
  const Shape &s;
  int D;
  std::string skip;
  Builder B;
  vector<Export> exports;
  int slot = 0, state = -1, steps = 0;
  vector<u32> message;
  static int own_calls(const Format &f) {
    return std::count_if(f.L.ops.begin(), f.L.ops.end(), [](auto &o) { return o.t == Layout::Op::CALL; });
  }
  static int head_lanes(const Format &f) { return (f.L.g.npub + f.L.exports.size() + 25 * own_calls(f) + 3) / 4 * 4; }
  static int count_calls(const Format &f) {
    auto &s = f.s;
    int l = f.L.l, two = s.inner ? 2 : 1, up = two - 1, nl = s.samples;
    int n = own_calls(f) + calls_for(head_lanes(f) + 4 * s.tops) + (2 * nl + 9) / 10 + calls_for(2 * nl) + LAG;
    n += (l + 6 + f.L.weight_bits + 9) / 10 + l + 5 * ((l + up) / two) + 6 * (10 / two + 1);
    n += (s.inner ? (f.half_bits + 1) / 2 + 4 : 5) + (f.row_bits + up) / two + 4 / two;
    n += calls_for(2 * s.k1) + 2 + (s.eta * (nl + 16) + 9) / 10 + calls_for((s.eta * (16 * s.k1 - 1) + 1) / 2);
    return n + s.q * (leaf_calls(f.rows / 2) + s.height / s.arity());
  }
  Emitter(const Format &f, int D, const char *skip) : f(f), L(f.L), s(f.s), D(D), skip(skip), B(count_calls(f)) {}
  void check(Expr e, const char *name) {
    if (skip != name) B.zero(e, name);
  }
  void open_call(int c) {
    for (int i = 0; i < 25; i++) B.open_lane[B.out(c, i)] = 1;
  }
  void export_state() {
    for (int i = 0; i < 4 && s.inner; i++) exports.push_back({B.out(state, i), ~u64(0)}), B.open_lane[B.out(state, i)] = 1;
  }
  void step(int bytes, int g, int lag = 0, bool open = false) { // as Transcript::step
    int k = calls_for((bytes + 7) / 8) + lag;
    message.clear();
    vector<int> fill;
    for (int j = 0; j < k; j++) {
      int c = slot++;
      for (int i = 0; i < 4; i++) B.tie(B.in(c, i), NOL, state < 0 ? NOL : B.out(state, i), state < 0 ? f.digest[i] : 0);
      for (int i = 4; i < 25; i++)
        if (bytes > 0 && i < TAG)
          B.read(B.in(c, i), std::min(bytes, 8)), bytes -= 8, message.push_back(B.in(c, i));
        else if (i == TAG && j == k - 1 && g >= 0) {
          B.read(B.in(c, i), 4, tag(s.slice(), STEP, steps++, 0), open ? 2 : 4);
          if (open) exports.push_back({B.in(c, i), 0xffff});
        } else
          B.tie(B.in(c, i), NOL, NOL, i == TAG ? tag(s.slice(), STEP, steps++, 0) : 0);
      B.op(2, c, 0, 0, 0), state = c;
      if (open) open_call(c);
    }
    if (g > 0) check(B.view(B.out(state, TAG), NOL, B.map([&](int i) { return i < g ? K(1) << i : 0; })), "ground bits");
  }
  Expr sent(int i) { return B.view(message[2 * i], message[2 * i + 1]); }
  Expr coin(int i = 0) { return B.view(B.out(state, 4 + 2 * i), B.out(state, 5 + 2 * i)); }
  Exprs squeeze(int kind, int n) {
    Exprs o;
    for (int j = 0; 10 * j < n; j++) {
      int c = slot++;
      for (int i = 0; i < 25; i++) B.tie(B.in(c, i), NOL, i < 4 ? B.out(state, i) : NOL, i == TAG ? tag(s.slice(), kind, 0, j) : 0);
      B.op(2, c, 0, 0, 0);
      if (s.inner) open_call(c);
      for (int i = 0; i < 10 && int(o.size()) < n; i++) o.push_back(B.view(B.out(c, 2 * i), B.out(c, 2 * i + 1)));
    }
    return o;
  }
  Expr round(int n, int mark) { return step(16 * n, ground_bits(mark)), coin(); }

  void halve(int rounds, Expr &v, Exprs &x, Exprs &xi) {
    for (int b = 0; b < rounds; b++)
      if (s.inner && b + 1 < rounds) {
        Expr a = round(8, 10), c = inverse(a), px[3] = {c, K(1), a}, py[3] = {frob(c, 2), K(1), frob(a, 2)};
        for (int i = 0; i < 9; i++)
          if (i != 4) v ^= sent(i == 8 ? 4 : i) * (px[i % 3] * py[i / 3]);
        x.insert(x.end(), {a, py[2]}), xi.insert(xi.end(), {c, py[0]}), share(v), b++;
      } else {
        Expr a = round(2, 2), c = inverse(a);
        share(v ^= sent(0) * c ^ sent(1) * a), x.push_back(a), xi.push_back(c);
      }
  }
  void sumcheck(int rounds, Expr &v, Exprs &r) {
    for (int b = 0; b < rounds; b++) {
      v = B.bounded(v, D - 3);
      if (s.inner && b + 1 < rounds) {
        Expr x = round(8, 10), y = frob(x, 2), px[3] = {K(1), x, frob(x, 1)}, py[3] = {K(1), y, frob(y, 1)}, t;
        for (int i = 0; i < 9; i++) t ^= (i == 4 ? v ^ sent(5) ^ sent(7) ^ sent(4) : sent(i == 8 ? 4 : i)) * (px[i % 3] * py[i / 3]);
        v = t, r.insert(r.end(), {x, y}), b++;
      } else {
        Expr x = round(2, 2);
        v = sent(0) ^ x * (v ^ sent(1)) ^ frob(x, 1) * sent(1), r.push_back(x);
      }
    }
  }
  // The values of the inner program that its verifier computes. A known lane is a constant, a sum of lanes of this
  // program, and bits that a constraint forces.
  struct Known {
    vector<u32> lanes;
    Expr forced;
  };
  vector<Known> lane_value;
  Exprs value;
  std::map<u32, u32> own; // calls that the verifier makes, and their numbers here
  Expr read_lane(u32 p, u32 map, u32 half, u64 mask = ~u64(0)) { // map of (lane p and mask) 2^(64 half)
    auto image = [&](K a) { return apply_map(L.g, map, K(u64(a) & mask) << 64 * half); };
    Expr e = image(L.base.lane[p] & L.constant[p]);
    mask &= ~L.constant[p];
    if (!(mask & L.need[2 * map + half])) return e;
    u32 m = B.map([&](int i) { return i < 64 ? image(K(1) << i) : 0; });
    for (u32 q : lane_value[p].lanes) e ^= B.view(q, NOL, m);
    return e ^ linear(lane_value[p].forced, 1000 + m, image);
  }
  template <class F> Expr linear(Expr a, int name, F f) { // term by term where the terms are views
    Expr e = f(a.k);
    bool views = a.prod.empty();
    for (auto &t : a.lin) views &= t.second == 1 && B.g.w[t.first].t % 3 == 0;
    a.k = 0;
    if (!views) return e ^ B.mapped(a, name, f);
    for (auto &t : a.lin) {
      Expr w;
      w.lin = {t}, e ^= B.mapped(w, name, f);
    }
    return e;
  }
  Expr &known(u32 x) {
    if (L.fixed[x]) value[x] = L.base.wire[x];
    return value[x];
  }
  Expr evaluate(u32 i, bool fold = true) {
    auto &g = L.g;
    auto &w = g.w[i];
    Expr e;
    for (int j = 0; j < 4 && w.t % 3 == 0; j++)
      if (w.ln[j] != NOL) e ^= read_lane(w.ln[j], w.map, j / 2);
    if (w.t != 1) return e;
    e = g.kc[w.k];
    for (u32 j = 0; j < w.nx; j++) e ^= known(g.X[w.x0 + j]);
    for (u32 j = 0; j < w.nl; j++) e ^= known(g.L[w.l0 + j].w) * Expr(g.kc[g.L[w.l0 + j].c]);
    for (u32 j = 0; j < w.np; j++) e ^= known(g.P[w.p0 + j].u) * known(g.P[w.p0 + j].v);
    return fold ? share(e) : e;
  }
  Expr bit_of(u32 p, int i) { return linear(read_lane(p, 0, 0, u64(1) << i), 600 + i, [i](K a) { return a >> i & 1; }); }
  Expr form_value(const Form &h) {
    Expr e = h.c;
    for (auto &r : h.known) e ^= read_lane(r.lane, r.map, r.half, L.known[r.lane]);
    return share(e);
  }
  // Phase 1 is placed before the first steps, which hash its outputs; the exported lanes are read from the record twice.
  void public_calls(const vector<u32> &exported) {
    lane_value.resize(L.known.size()), value.resize(L.g.w.size());
    for (size_t i = 0; i < exported.size(); i++) lane_value[L.exports[i].lane].lanes = {exported[i]};
    for (auto &o : L.ops) {
      if (o.t == Layout::Op::TIE) {
        auto &x = L.g.fx[o.a / 2];
        if (lane_value[o.b].lanes.size() || ~(o.mask | L.constant[o.b])) throw Refuse("a lane is tied in pieces");
        u64 c = x.c >> 64 * (o.a & 1);
        for (u32 p : {x.ln[2 * (o.a & 1)], x.ln[2 * (o.a & 1) + 1], x.ln[4 + (o.a & 1)]})
          if (p != NOL && p != o.b) {
            c ^= L.base.lane[p] & L.constant[p], tied_from[o.b].push_back(p);
            lane_value[o.b].lanes.insert(lane_value[o.b].lanes.end(), lane_value[p].lanes.begin(), lane_value[p].lanes.end());
          }
        lane_value[o.b].forced = K(c & o.mask);
      }
      if (o.t != Layout::Op::CALL) continue;
      int c = own[o.a] = slot++;
      for (u32 i = 0, p = 50 * o.a; i < 25; i++, p += 2) {
        auto l = lane_value[p].lanes;
        if (l.size() > 2) throw Refuse("a lane has too many sources");
        l.resize(2, NOL);
        B.tie(B.in(c, i), l[0], l[1], (L.base.lane[p] & L.constant[p]) ^ u64(lane_value[p].forced.k));
        lane_value[p + 1] = {{B.out(c, i)}};
      }
      B.op(2, c, 0, 0, 0);
    }
  }
  std::map<u32, vector<u32>> tied_from;
  void public_wires(const vector<u32> &x_lane) {
    auto &g = L.g;
    // A public hint is again a hint here, and no hash covers it. So a constraint h + a or h a + 1 must fix it.
    vector<u8> fixed(g.w.size());
    for (u32 z : L.public_zero)
      if (auto &w = g.w[z]; w.t == 1 && !w.nl && w.nx == 2 * !w.np && w.np < 2 && g.kc[w.k] == w.np)
        for (int i = 0; i < 2; i++) {
          u32 pair[2] = {w.np ? g.P[w.p0].u : g.X[w.x0], w.np ? g.P[w.p0].v : g.X[w.x0 + 1]};
          auto &h = g.w[pair[i]];
          fixed[pair[i]] |= h.t == 3 && h.op == w.np && h.src == pair[!i] && !h.map;
        }
    auto hint = [&](u32 i) {
      auto &w = g.w[i];
      if (w.op == 2 || w.k) throw Refuse("a kind of hint that is not written");
      if (!fixed[i]) throw Refuse("no public constraint fixes a public hint");
      Expr h = B.hint(B.freeze(share(known(w.src) ^= Expr())), w.op);
      lane_value[w.ln[0]].lanes = {B.g.w[h.lin[0].first].ln[0]}, lane_value[w.ln[2]].lanes = {B.g.w[h.lin[0].first].ln[2]};
      value[i] = h;
    };
    for (auto &o : L.ops) {
      if (o.t == Layout::Op::TIE)
        for (u32 p : tied_from[o.b]) {
          Expr e = lane_value[p].forced;
          if (e.k = 0, own.count(o.b / 50) && !e.zero()) throw Refuse("a call depends on forced bits");
          lane_value[o.b].forced ^= e;
        }
      if (o.t == Layout::Op::INVERT)
        for (u32 i = o.a; i < o.b; i++) hint(L.inverted[i]);
      if (o.t == Layout::Op::WIRE && g.w[o.a].t == 3) hint(o.a);
      if (o.t == Layout::Op::WIRE && g.w[o.a].t < 3) value[o.a] = g.w[o.a].t == 2 ? B.view(x_lane[g.w[o.a].k]) : evaluate(o.a);
      if (o.t != Layout::Op::FORCE) continue;
      u32 a = g.az[o.a], v = L.forcing[o.a];
      value[v] = evaluate(v);
      Expr rest = a == v ? value[v] : evaluate(a, false);
      std::map<u32, vector<Layout::Solve>> by_lane;
      for (u32 i = o.b; i < o.mask; i++) by_lane[L.solves[i].lane].push_back(L.solves[i]);
      for (auto &[p, s] : by_lane) {
        if (own.count(p / 50)) throw Refuse("a call depends on forced bits");
        auto solve = [&](K x) {
          K r = 0;
          for (auto &t : s) r |= K(__builtin_parityll(u64(x & t.mask) ^ u64((x & t.mask) >> 64))) << t.bit;
          return r;
        };
        lane_value[p].forced ^= linear(rest, 1000 + B.map([&](int i) { return solve(K(1) << i); }), solve);
      }
    }
    for (u32 a : L.public_zero) check(value[a], "public constraint");
    for (auto &h : L.public_rows) check(form_value(h), "public constraint");
  }

  struct Layer {
    Exprs r, x, xi, rho, tail;
    std::unique_ptr<Tensor> after, alpha, beta;
    Expr present;
  } layer[8]; // layer[7].r is the first tau

  void run() {
    auto &T = tower();
    auto &g = L.g;
    int l = L.l, nl = s.samples, k1 = s.k1, k = 16 * k1, m = ceil_log2(k), packs = f.rows / 4, head = head_lanes(f);
    bool paired = s.inner;
    int loose = D - 5, meet = s.inner ? 3 : 0; // spare depth; the number of layers that are met from below
    auto keep = [](Expr &e) { share(e); };
    B.g.npub = g.npub;
    // the transcript, up to the end of the front end
    vector<u32> exported, x_lane;
    for (u32 i = g.npub; i < g.npub + L.exports.size(); i++) {
      exported.push_back(B.in(own_calls(f) + i / MESSAGE, 4 + i % MESSAGE));
      B.op(0, exported.back(), 8 * i, NOL, 8);
    }
    public_calls(exported);
    step(8 * (head + 4 * s.tops), s.g1);
    vector<u32> first = message;
    for (u32 i = 0, n = g.npub + exported.size(); i < u32(head); i++)
      if (i < g.npub) {
        Wire w = {2};
        w.k = i, check(B.put(w, 0, true) ^ B.view(first[i]), "public word"), B.open_lane[first[i]] = 1, B.views.clear();
        x_lane.push_back(first[i]);
      } else if (i < n) {
        u64 m = L.exports[i - g.npub].mask;
        if (~m) check(B.view(first[i], NOL, B.map([&](int j) { return K(~m) & K(1) << j; })), "filler");
      } else
        check(B.view(first[i], NOL, NOL, NOL, 0) ^ (i < n + 25 * own.size() ? B.view(B.out((i - n) / 25, (i - n) % 25)) : Expr()), "generated");
    public_wires(x_lane);
    export_state();
    Exprs coins = squeeze(SAMPLES, 2 * nl), y;
    step(16 * nl, -1);
    for (int j = 0; j < nl; j++) y.push_back(sent(j));
    export_state(), step(0, ground_bits(32), LAG - 1, s.inner);
    Exprs top = squeeze(WEIGHTS, l + 6 + L.weight_bits);
    layer[7].r.assign(&top[0], &top[l]);
    Expr v;
    for (int d = 6; d >= 1; d--) {
      auto &Y = layer[d];
      auto &tau = layer[d + 1].r;
      Exprs guard;
      for (auto &t : tau) guard.push_back(B.mapped(t, 200, [](K a) { return a ^ sqr(a); }));
      if (skip != "tau") inverse(B.bounded(product(guard), D - 1));
      for (int b = 0; b < l; b++)
        if (paired && d < 6 && b + 1 < l) {
          Expr x = round(8, 10), z = frob(x, 2), px[3] = {K(1), x, frob(x, 1)}, py[3] = {K(1), z, frob(z, 1)}, both = tau[b] * tau[b + 1];
          share(both);
          for (int i = 1; i < 9; i++) v ^= sent(i - 1) * (px[i % 3] * py[i / 3] ^ (i % 3 && i / 3 ? both : tau[b + !(i % 3)]));
          Y.r.insert(Y.r.end(), {x, z}), share(v), b++;
        } else {
          Expr x = round(d == 6 ? 3 : 2, d == 6 ? 3 : 2);
          v ^= sent(0) * (x ^ tau[b]) ^ sent(1) * (frob(x, 1) ^ tau[b]);
          if (d == 6) v ^= sent(2) * (x * frob(x, 1) ^ tau[b]);
          share(v), Y.r.push_back(x);
        }
      halve(10, v, Y.x, Y.xi);
      int tail = (gates_of(d).left.size() + 20) / 16;
      round(tail, paired ? 128 : 1);
      for (int i = 0; i < tail; i++) Y.tail.push_back(sent(i)), Y.rho.push_back(paired ? frob(coin(), i) : coin(i)), v ^= Y.rho[i] * Y.tail[i];
      share(v);
    }
    // the tensors
    for (int d = 7; d >= 1; d--) {
      auto &Y = layer[d];
      bool pairs = paired && d < 6;
      auto e = eq_factors(Y.r, pairs);
      Y.after.reset(new Tensor(e, (e.size() + 1) / 2, 2));
      for (int c = 0; c < L.N; c++) Y.present ^= (*Y.after)(c);
      Y.present = B.commit(Y.present);
      if (d == 7) continue;
      for (int side = 0; side < 2; side++) {
        auto h = factors(side ? Y.xi : Y.x, false, paired);
        Exprs t = side ? Y.tail : Y.rho;
        t.resize(8), h.push_back(t);
        (side ? Y.beta : Y.alpha).reset(new Tensor(h, paired ? 3 : 6, 9));
      }
    }
    // the bottom: the linear form y0 on the bits of a row
    Exprs y0(64 * L.lanes), S, z, zi;
    Expr b;
    Exprs shift(32); // Wrap's rounds S; there nothing is pushed up, and y0 holds only the constants
    for (int h = 16; h && !s.inner; h /= 2) shift[h] = round(1, 1), v ^= frob(sent(0), h) ^ shift[h] * sent(0);
    if (s.inner) {
      halve(f.half_bits, v, z, zi), b = round(32, 31);
      for (int u = 0; u < 32; u++) S.push_back(sent(u));
      auto h = factors(zi, false, true);
      h[0] = {K(1), zi[1]}, h.insert(h.begin(), Exprs{K(1), zi[0]});
      Tensor t(h, 1, 0);
      Exprs two(S);
      for (int u = 0; u < 32; u++) two.push_back(B.bounded(S[u] * zi[0], loose));
      for (int i = 0; i < 64 * L.lanes; i++) share(y0[i] = two[i % 64] * t.high(i / 32, loose));
    }
    {
      std::map<u32, vector<u32>> calls; // the dropped bits: for each bit of a row, the calls where it is a constant 1
      for (auto &e : L.constant_bits)
        for (u64 bits = e.first.second; bits; bits &= bits - 1) {
          auto &c = calls[64 * e.first.first + __builtin_ctzll(bits)];
          c.insert(c.end(), e.second.begin(), e.second.end());
        }
      std::map<vector<u32>, Expr> sums;
      for (auto &[bit, c] : calls) {
        std::sort(c.begin(), c.end());
        Expr &e = sums[c];
        if (e.zero()) {
          for (u32 i : c) e ^= (*layer[1].after)(i);
          e = B.bounded(e, 1 + loose);
        }
        share(y0[bit] ^= e);
      }
      for (auto [c, j] : L.public_bits) {
        Expr e = B.bounded((*layer[1].after)(c), loose);
        for (u64 bits = L.dropped[c * L.lanes + j]; bits; bits &= bits - 1) {
          int i = __builtin_ctzll(bits);
          share(y0[64 * j + i] ^= e * bit_of(50 * L.slot[c] + 2 * j, i));
        }
      }
    }
    // the program's values, from the top
    Exprs om(g.w.size()), nu;
    {
      auto h = factors(Exprs(&top[0] + l + 6, &top[0] + top.size()), false, false);
      Tensor t(h, h.size() / 2, 1);
      for (size_t i = 0; i < L.constraints(); i++) nu.push_back(t(i));
    }
    // the terms of a sum: term(wire, coefficient) for the unknown operands outside products of unknowns; returns the rest
    auto expand = [&](u32 i, auto term) {
      auto &w = g.w[i];
      Expr c = g.kc[w.k];
      auto one = [&](u32 x, Expr a) { L.pub[x] ? void(c ^= a * known(x)) : term(x, a); };
      for (u32 j = 0; j < w.nx; j++) one(g.X[w.x0 + j], K(1));
      for (u32 j = 0; j < w.nl; j++) one(g.L[w.l0 + j].w, g.kc[g.L[w.l0 + j].c]);
      for (u32 j = 0; j < w.np; j++)
        if (auto p = g.P[w.p0 + j]; L.pub[p.u])
          one(p.v, known(p.u));
        else if (L.pub[p.v])
          term(p.u, known(p.v));
      return c;
    };
    vector<u8> down(g.w.size()); // sums whose weight is pulled from the top
    auto pull = [&](const vector<u32> &sums) {
      for (u32 i : sums) {
        Expr o = share(om[i]);
        down[i] = 1, v ^= o * expand(i, [&](u32 x, Expr a) { om[x] ^= o * a; });
      }
      share(v);
    };
    for (size_t i = 0; i < L.zero.size(); i++) om[L.zero[i]] ^= nu[i];
    pull(L.early);
    auto forms = [&](auto h) {
      for (size_t i = 0; i < L.rows.size(); i++) h(L.rows[i], nu[L.zero.size() + i]);
      for (size_t i = 0; i < L.views.size(); i++) h(L.view_form[i], share(om[L.views[i]]));
    };
    Exprs U(64 * 185), below(64 * 185), op(64 * 135), lin(64 * 185), gathered(L.groups[1].size());
    {
      auto h = factors(Exprs(&top[l + 1], &top[l + 6]), false, false);
      Tensor t(h, 2, 9);
      for (int i = 0; i < 3200; i++) share(U[i] = (i % 128 ? U[i / 128 * 128] : B.bounded(top[l] * t(i / 128), 2)) * Expr(K(1) << i % 128));
      for (int i = 0; i < 2; i++) linear_generic(&U[1600 * i], &U[4800 + 1600 * i], true, true, keep);
      std::map<u32, Expr> over[2];
      vector<std::set<u32>> calls(gathered.size()); // a sum over one or two calls needs no hint of its own
      forms([&](const Form &a, const Expr &) {
        for (auto &p : a.terms)
          if (p.out) calls[p.group].insert(p.call);
      });
      forms([&](const Form &a, const Expr &o) {
        for (auto &p : a.terms)
          if (bool one = p.out && calls[p.group].size() <= 2; p.out) {
            Expr &e = over[one][p.call];
            if (e.zero() && !s.inner) e = ratio(6, p.call, true);
            if (e.zero()) share(e = quotient(B.bounded((*layer[6].after)(p.call), one ? 0 : 3), (*layer[7].after)(p.call)));
            gathered[p.group] ^= o * e;
            if (!p.j) v ^= o * Expr(apply_map(g, p.map, K(RC[23]) << 64 * p.half));
          }
      });
      for (size_t i = 0; i < gathered.size(); i++) {
        auto [j, map, half] = L.groups[1][i];
        Expr e = B.bounded(gathered[i], std::min(loose, 2));
        for (int bit = 0; bit < 64; bit++) U[3200 + 64 * j + bit] ^= e * Expr(apply_map(g, map, K(1) << (64 * half + bit)));
      }
      for (auto &e : U) share(e);
    }
    struct Deferred {
      Expr weight;
      u32 right, owner;
    };
    struct Tail {
      Expr high, low;
      u32 left;
    };
    vector<Tail> tails;      // the weights that left factors get from the tails of the lower stages
    vector<Deferred> middle; // products in which both directions meet
    vector<vector<Deferred>> inside(g.w.size()); // products of the sums that are met from below
    for (int d = 6; d >= 2; d--) {
      auto &Y = layer[d];
      auto &St = L.stage[d];
      if (d > meet) pull(L.sums[d]);
      int n = gates_of(d).left.size(), budget = loose + (d == 3 || d == 4 ? 2 : 1), wide = loose + std::min(7 - d, 3);
      if (!meet) budget = 7 - d, wide = 8 - d;
      std::map<u32, Expr> ratio, scale[2];
      for (size_t e = 0; e < St.left.size(); e++) {
        u32 c = e / WIDTH, i = 64 * n + e % WIDTH, key = e / 64;
        if (!ratio.count(c)) ratio[c] = B.bounded(quotient((*Y.after)(c), (*layer[d + 1].after)(c)), 0);
        if (!scale[0].count(key)) {
          share(scale[0][key] = B.bounded((*Y.after)(c), wide - 1) * Y.alpha->high(i, wide - 1));
          share(scale[1][key] = ratio[c] * Y.beta->high(i, budget - 1));
        }
        if (meet && d <= 4 && L.depth[St.left[e]] < 2)
          tails.push_back({scale[0][key], Y.alpha->low(i, wide), St.left[e]});
        else
          om[St.left[e]] ^= scale[0][key] * Y.alpha->low(i, wide);
        Expr w = scale[1][key] * Y.beta->low(i, budget);
        share(w);
        for (u32 p = St.first[e]; p < St.first[e + 1]; p++)
          if (u32 o = St.owner[p]; meet && down[o] && d <= 4 && L.depth[St.right[p]] < 2 && !B.open[B.freeze(om[o])] &&
                                   std::max(B.depth_of(w), B.depth_of(om[o])) >= D - 2)
            middle.push_back({w, St.right[p], St.owner[p]});
          else if (down[St.owner[p]])
            om[St.right[p]] ^= w * om[St.owner[p]];
          else
            inside[St.owner[p]].push_back({w, St.right[p]});
      }
    }
    // ... and from the bottom
    Exprs adjoint(g.w.size()), spread(L.groups[0].size()), gather(spread.size());
    {
      if (!meet) pull(L.sums[1]);
      for (size_t i = 0; i < spread.size() && meet; i++) {
        auto [j, map, half] = L.groups[0][i];
        for (int bit = 0; bit < 64; bit++) spread[i] ^= y0[64 * j + bit] * Expr(apply_map(g, map, K(1) << (64 * half + bit)));
        share(spread[i]);
      }
      // the form's value at the bottom; or, given a weight, its part of the claim, gathered by lane and map
      auto form = [&](const Form &h, const Expr *weight) {
        Expr e = form_value(h);
        for (auto &t : h.terms)
          if (!t.out) {
            if (weight)
              gather[t.group] ^= ratio(1, t.call, loose) * *weight;
            else
              e ^= ratio(1, t.call, loose) * spread[t.group];
          }
        if (weight) v ^= *weight * e;
        return share(e);
      };
      for (size_t i = 0; i < L.rows.size(); i++) form(L.rows[i], &nu[L.zero.size() + i]);
      for (size_t i = 0; i < L.views.size(); i++) {
        Expr &o = om[L.views[i]];
        if (meet && L.feeds[L.views[i]]) adjoint[L.views[i]] = form(L.view_form[i], nullptr);
        if (!o.zero() && (!meet || B.depth_of(o) <= D - 2)) form(L.view_form[i], &o), o = Expr();
      }
      v ^= inner(gather.data(), spread.data(), gather.size());
      vector<u32> rest;
      for (int d = 1; d <= meet; d++) rest.insert(rest.end(), L.sums[d].begin(), L.sums[d].end());
      std::sort(rest.begin(), rest.end());
      for (u32 i : rest) {
        Expr e;
        e ^= expand(i, [&](u32 x, Expr c) { e ^= c * adjoint[x]; });
        for (auto &p : inside[i]) e ^= p.weight * adjoint[p.right];
        adjoint[i] = share(e);
      }
      for (size_t i = 0, j; i < middle.size(); i = j) {
        Expr e;
        for (j = i; j < middle.size() && middle[j].weight.lin == middle[i].weight.lin; j++) e ^= om[middle[j].owner] * adjoint[middle[j].right];
        v ^= middle[i].weight * e;
      }
      for (size_t i = 0, j; i < tails.size(); i = j) {
        Expr e;
        for (j = i; j < tails.size() && tails[j].high.lin == tails[i].high.lin; j++) e ^= tails[j].low * adjoint[tails[j].left];
        v ^= tails[i].high * e;
      }
      rest.insert(rest.end(), L.views.begin(), L.views.end());
      for (size_t i = 0; i < rest.size(); i++) {
        v ^= om[rest[i]] * adjoint[rest[i]];
        if (i % 1024 == 0) share(v);
      }
    }
    // the gates: three layers from the top, three from the bottom
    auto with_bits = [&](Expr *a, u64 bits, const Expr &e) {
      for (; bits; bits &= bits - 1) share(a[__builtin_ctzll(bits)] ^= e);
    };
    auto sum_bits = [&](const Expr *a, u64 bits) {
      Expr e;
      for (; bits; bits &= bits - 1) e ^= a[__builtin_ctzll(bits)];
      return e;
    };
    for (int d = 6; d > meet; d--) {
      auto &G = gates_of(d);
      auto &Y = layer[d];
      for (int i = 0; i < 3 - (d == 6); i++) v ^= layer[d + 1].present * sum_bits(&U[1600 * i], RC[forward_round(i, d)]);
      for (auto &e : op) e = Expr();
      int a_half = 7 - d + loose, b_half = (d == 4 ? 2 : 1) + loose;
      if (!meet) a_half = 8 - d, b_half = 7 - d;
      for (u32 a = 0; a < G.left.size(); a++)
        for (u32 i = 64 * a; i < 64 * a + 64; i++) {
          op[64 * G.left[a] + i % 64] ^= Y.alpha->high(i, a_half) * Y.alpha->low(i, a_half);
          bool out = meet && d == 6 && a >= 30 && a < 45;
          Expr beta = out ? Expr() : Y.beta->high(i, b_half) * Y.beta->low(i, b_half);
          share(beta);
          for (auto &t : G.right[a]) {
            Expr &u = U[64 * t.gate + i % 64];
            op[64 * t.operand + i % 64] ^= out ? u * Y.beta->high(i, loose) * Y.beta->low(i, 1 + loose) : beta * u;
          }
        }
      pull_layer(d, op.data(), U.data(), below.data(), keep);
      for (int t = 0; d & 1 && t < 2; t++) v ^= Y.present * sum_bits(&op[4800 + 1600 * t], RC[backward_round(t, d)]);
      U.swap(below);
    }
    Exprs up(y0.begin(), y0.begin() + 4800);
    up.resize(64 * 185);
    for (int d = 1; d <= meet; d++) {
      auto &G = gates_of(d);
      auto &Y = layer[d];
      // round constants enter as part of the form: those of the backward segments before the linear terms are read
      push_layer(d, up.data(), op.data(), lin.data(), keep);
      for (int t = 0; d & 1 && t < 2; t++) {
        with_bits(&op[4800 + 1600 * t], RC[backward_round(t, d)], Y.present);
        with_bits(&lin[4800 + 3520 * t], RC[backward_round(t, d)], Y.present);
      }
      int half = std::max(d - 1 + loose, 0);
      for (u32 a = 0; a < G.left.size(); a++) {
        Expr t;
        for (u32 i = 64 * a; i < 64 * a + 64; i++) {
          t ^= Y.alpha->low(i, 3) * op[64 * G.left[a] + i % 64];
          Expr beta = Y.beta->high(i, half) * Y.beta->low(i, half);
          share(beta);
          for (auto &r : G.right[a]) lin[64 * r.gate + i % 64] ^= beta * op[64 * r.operand + i % 64];
        }
        v ^= t * Y.alpha->high(64 * a, 4);
      }
      for (int i = 0; i < 3; i++) with_bits(&lin[1600 * i], RC[forward_round(i, d)], layer[d + 1].present);
      for (int i = 0; i < 64 * G.gates; i++) up[i] = share(lin[i]);
    }
    if (meet)
      check(v ^ inner(U.data(), up.data(), 64 * 185), "front end");
    else { // U becomes the weights of the end claim
      U.resize(4800), U.resize(64 * L.lanes);
      for (size_t i = 0; i < gather.size(); i++) {
        auto [j, map, half] = L.groups[0][i];
        for (int bit = 0; bit < 64; bit++) U[64 * j + bit] ^= share(gather[i]) * Expr(apply_map(g, map, K(1) << (64 * half + bit)));
      }
      for (auto &e : U) share(e);
      v ^= inner(U.data(), y0.data(), U.size());
    }
    // from bits to symbols
    Exprs power; // b^t
    if (s.inner) {
      Expr cube = B.commit(b * frob(b, 1));
      Tensor t({{K(1), b, frob(b, 1), cube}, {K(1), frob(b, 2), frob(b, 3), frob(cube, 2)}, {K(1), frob(b, 4)}}, 2, 9);
      v = Expr();
      for (int i = 0; i < 32; i++) {
        Expr e;
        for (int u = 0; u < 32; u++) e ^= frob(S[u], i) * Expr(T.cantor[u]);
        power.push_back(t(i)), v ^= power[i] * e;
      }
    }
    Exprs pr, tr, h;
    sumcheck(f.row_bits, v, pr), sumcheck(4, v, tr);
    step(16 * k1, ground_bits(2 * k1 + 6));
    for (int i = 0; i < k1; i++) h.push_back(sent(i));
    auto psi_factors = eq_factors(pr, paired);
    Tensor psi(psi_factors, psi_factors.size() / 2, 1), tau(eq_factors(tr, paired), 1, 1);
    if (!s.inner) { // term t of the weights is a 2^-t-th power
      int groups = L.padded() / 16;
      Tensor high(factors(Exprs(layer[1].r.begin() + 4, layer[1].r.end()), true, false), (l - 4) / 2, 9);
      K dual[32];
      memcpy(dual, T.dual, 512);
      for (int t = 0; t < 32; t++) {
        Exprs q, p, G(f.halves), ht;
        for (int i = 0; i < 4; i++) q.push_back(K(1) ^ frob(tr[i], t) ^ layer[1].r[i]);
        for (int i = 1; i < 32; i *= 2)
          if (t & i) q.push_back(frob(shift[i], t - t % i));
        for (auto &x : pr) p.push_back(frob(x, t));
        for (auto &x : h) ht.push_back(frob(x, t));
        Tensor rows(factors(p, true, false), p.size() / 2, 9);
        Expr scale = product(q), columns, sum;
        for (int i = 0; i < groups && f.regular; i++) columns ^= high(i) * ht[i];
        share(columns = columns * scale);
        for (int i = 0; i < f.regular; i++) G[f.slots[i * groups].half] ^= rows(i) * columns;
        Exprs scaled;
        for (int i = 0; i < groups; i++) scaled.push_back(high(i) * scale), share(scaled[i]);
        std::map<vector<std::pair<u32, u32>>, Expr> runs; // slots of one half-lane in one row; the same runs recur
        for (size_t i = f.regular * groups, j; i < f.slots.size(); i = j) {
          vector<std::pair<u32, u32>> run;
          for (j = i; j < f.slots.size() && f.slots[j].half == f.slots[i].half && f.slots[j].row == f.slots[i].row; j++)
            run.push_back({f.slots[j].hi, f.slots[j].group});
          Expr &e = runs[run];
          for (size_t a = 0; a < run.size() && !e.wire(); a++) e ^= ht[run[a].first] * scaled[run[a].second];
          G[f.slots[i].half] ^= rows(f.slots[i].row) * share(e);
        }
        for (int j = 0; j < f.halves; j++) {
          Expr e;
          for (int u = 0; u < 32 && !G[j].zero(); u++) e ^= U[32 * j + u] * Expr(dual[u]);
          sum ^= e * G[j];
        }
        v ^= frob(sum, -t);
        for (K &a : dual) a = sqr(a);
      }
      check(v, "h");
    } else {
      int groups = L.padded() / 16;
      auto zf = factors(z, false, true), rf = factors(Exprs(layer[1].r.begin() + 4, layer[1].r.end()), false, true);
      for (auto p : {&zf, &rf})
        for (auto &e : *p)
          if (e.size() == 4) e[3] = pair_product(e[1], e[2]);
      std::map<std::pair<u32, u32>, Expr> mixed; // psi_row h_hi
      for (size_t i = f.regular * groups; i < f.slots.size(); i++) share(mixed[{f.slots[i].group, f.slots[i].half}] = psi(f.slots[i].row) * h[f.slots[i].hi]);
      for (int t = 0; t < 32; t++) {
        vector<Exprs> a, c;
        for (auto &e : zf) {
          a.emplace_back();
          for (auto &x : e) a.back().push_back(frob(x, t));
        }
        for (auto &e : rf)
          if (Expr x = frob(e[1], t); e.size() == 2)
            c.push_back({x ^ K(1), x});
          else {
            Expr w = frob(e[2], t), p = frob(e[3], t);
            c.push_back({K(1) ^ x ^ w ^ p, x ^ p, w ^ p, p});
          }
        Tensor omega(a, a.size() / 2, 9), high(c, c.size() / 2, 9);
        Exprs q;
        for (int i = 0; i < 4; i++) q.push_back(K(1) ^ tr[i] ^ frob(layer[1].r[i], t));
        Expr scale = product(q) * power[t], rows, columns;
        share(scale);
        for (int i = 0; i < f.regular; i++) rows ^= omega(f.slots[i * groups].half) * psi(i);
        for (int i = 0; i < groups && f.regular; i++) columns ^= high(i) * h[i];
        v ^= rows * columns * scale;
        std::map<u32, Expr> by_group;
        for (auto &[key, e] : mixed) by_group[key.first] ^= omega(key.second) * e;
        for (auto &[i, e] : by_group) v ^= e * (high(i) * scale);
        share(v);
      }
      check(v, "h");
    }
    // the fold
    Expr raw = coin();
    auto zeta_power = [&](int i) { // s_i(zeta)
      auto si = [i](K a) {
        for (int j = 0; j < i; j++) a ^= sqr(a);
        return a;
      };
      return B.mapped(raw, 300 + i, [&](K a) { return si(fold_point(a) ^ fold_point(0)); }) ^ si(fold_point(0));
    };
    Expr zeta = zeta_power(0), at_zeta;
    {
      Exprs p;
      for (int i = 0; i < m - 4; i++) p.push_back(zeta_power(i));
      Tensor t(factors(p, false, false), (m - 4) / 2, 9);
      for (int i = 0; i < k1; i++) at_zeta ^= t(i) * h[i];
    }
    step(256, s.g2), export_state();
    Exprs yp;
    for (int i = 0; i < 16; i++) yp.push_back(sent(i)), at_zeta ^= tau(i) * yp[i];
    check(at_zeta, "y'");
    Exprs gamma = squeeze(GAMMA, s.eta * (nl + 16)), quotients;
    auto transform = [&](Exprs &a, bool back) {
      a.resize(32);
      for (int u = 0; u < 5; u++)
        for (int j = back ? u : 4 - u, i = 0; i < 32; i++)
          if (!(i >> j & 1)) {
            if (back) share(a[i + (1 << j)] ^= share(a[i]));
            share(a[i] ^= share(a[i + (1 << j)]) * Expr(T.point(i >> j)));
            if (!back) share(a[i + (1 << j)] ^= a[i]);
          }
    };
    for (int e = 0; e < s.eta; e++) {
      Exprs a(&gamma[e * (nl + 16) + nl], &gamma[0] + (e + 1) * (nl + 16)), c = yp;
      transform(a, false), transform(c, false);
      for (int i = 0; i < 32; i++) a[i] = a[i] * c[i];
      transform(a, true), quotients.insert(quotients.end(), a.begin() + 16, a.end());
    }
    step(4 * s.eta * (k - 1), s.gq);
    int last = state, H = s.position_bits();
    u32 symbol[2], pack = B.map([&](int i) { return T.pack[i]; });
    for (int u = 0; u < 2; u++) symbol[u] = B.map([&](int i) { return i / 32 == u ? T.cantor[i % 32] : 0; });
    Exprs row, xi, powers(size_t(packs) * nl);
    for (int i = 0; i < s.eta * (k - 1); i++) row.push_back(B.view(message[i / 2], NOL, symbol[i % 2]));
    for (int i = 0; i < s.q && s.inner; i += 2) {
      u64 mask = (u64(1) << H) - 1;
      exports.push_back({B.out(last, 4 + i / 2), i + 1 < s.q ? mask | mask << 32 : mask}), B.open_lane[B.out(last, 4 + i / 2)] = 1;
    }
    for (int j = 0; j < nl; j++) {
      xi.push_back(B.mapped(coins[2 * j], 400 + s.class_bits(j), [&](K a) { return s.sample(j, a) ^ s.sample(j, 0); }) ^ s.sample(j, 0));
      share(xi[j]), powers[j] = K(1);
      Exprs squares;
      for (int i = 0; 1 << i < packs; i++) squares.push_back(frob(coins[2 * j + 1], i));
      Tensor t(factors(squares, false, false), squares.size() / 2, 9);
      for (int e = 1; e < packs; e++) powers[e * nl + j] = t(e);
    }
    // the columns
    for (int i = 0; i < s.q; i++) {
      u32 lane = B.out(last, 4 + i / 2), shift = 32 * (i & 1);
      auto from_position = [&](auto image) { // image(b) for bit b of the position
        return B.view(lane, NOL, B.map([&](int j) { return j >= int(shift) && j < int(shift) + H ? image(j - shift) : K(0); }));
      };
      auto bit = [&](int j) { return from_position([&](int a) { return K(a == j); }); };
      auto tagged = [&](int c, int kind, int height) {
        u64 t = tag(s.slice(), kind, height, 0);
        B.op(5, B.in(c, TAG), lane, (shift + height) | (H - height) << 8, t);
        u32 both = B.map([&](int j) {
          int a = j - 64 - shift;
          return j < 64 ? K(1) << j : a >= height && a < H ? K(1) << (a - height) : 0;
        });
        check(B.view(B.in(c, TAG), lane, both) ^ K(t), "tag");
      };
      vector<u32> column;
      int at = -1, start = slot;
      for (int j = 0; j < leaf_calls(f.rows / 2); j++, at = slot++) {
        for (int u = 0; u < 25; u++)
          if (j && u < 4)
            B.tie(B.in(slot, u), NOL, B.out(at, u), 0);
          else if (u < TAG && int(column.size()) < f.rows / 2)
            B.read(B.in(slot, u), 8), column.push_back(B.in(slot, u));
          else if (u != TAG)
            B.tie(B.in(slot, u), NOL, NOL, 0);
        if (j)
          B.tie(B.in(slot, TAG), B.in(start, TAG), NOL, u64(j) << 40);
        else
          tagged(slot, LEAF, 0);
        B.op(2, slot, 0, 0, 0);
      }
      for (int height = 0, a = s.arity(); height < s.height; height += a, at = slot++) {
        for (int u = 0; u < 25; u++)
          if (u < 4)
            B.op(1, B.in(slot, u), NOL, B.out(at, u), 0);
          else if (u < 4 << a)
            B.read(B.in(slot, u), 8);
          else if (u != TAG)
            B.tie(B.in(slot, u), NOL, NOL, 0);
        for (int j = 0; j < a; j++)
          for (int c = 0; c < 1 << a; c++)
            if (!(c >> j & 1)) B.op(3, B.in(slot, 4 * c), lane, B.in(slot, 4 * (c | 1 << j)), shift + height + j);
        tagged(slot, NODE, height + a), B.op(2, slot, 0, 0, 0);
        Exprs bits;
        for (int j = 0; j < a; j++) bits.push_back(bit(height + j));
        Tensor select(factors(bits, true, false), 1, 9);
        for (int e = 0; e < 4; e += 2) {
          Expr t = B.view(B.out(at, e), B.out(at, e + 1));
          for (int c = 0; c < 1 << a; c++) t ^= select(c) * B.view(B.in(slot, 4 * c + e), B.in(slot, 4 * c + e + 1));
          check(t, "path");
        }
      }
      {
        Exprs bits;
        for (int j = s.height; j < H; j++) bits.push_back(bit(j));
        Tensor select(factors(bits, true, false), bits.size() / 2, 9);
        Expr all = K(1), t[2] = {B.view(B.out(at, 0), B.out(at, 1)), B.view(B.out(at, 2), B.out(at, 3))};
        for (int c = 0; c < s.tops; c++) {
          all ^= select(c);
          for (int e = 0; e < 2; e++) t[e] ^= select(c) * B.view(first[head + 4 * c + 2 * e], first[head + 4 * c + 2 * e + 1]);
        }
        check(all, "position in range"), check(t[0], "root"), check(t[1], "root");
      }
      Exprs p, u, V, poles;
      for (int j = 0; j < m; j++) p.push_back(from_position([&](int a) { return a < j ? 0 : T.cantor[a - j]; }));
      Tensor X(factors(p, false, false), m / 2, 9);
      for (int j = 0; j < nl && s.inner; j++) u.push_back(inverse(xi[j] ^ p[0]));
      for (int e = 0; e < packs; e++) V.push_back(B.view(column[2 * e], column[2 * e + 1], pack));
      Expr sum, pole = inverse(p[4] ^ zeta);
      for (int a = 0; a < f.rows; a += 1 << psi.bits_low) {
        Expr t;
        for (int j = a; j < f.rows && j < a + (1 << psi.bits_low); j++) t ^= psi.low(j, 1) * B.view(column[j / 2], NOL, symbol[j % 2]);
        sum ^= t * psi.high(a, 1);
      }
      for (int j = 0; j < 16; j++) sum ^= X(j) * yp[j];
      share(sum);
      for (int e = 0; e < s.eta; e++) {
        Exprs a;
        Expr theta, scale;
        for (int j = 0; j < nl && s.inner; j++) a.push_back(u[j] * gamma[e * (nl + 16) + j]), theta ^= share(a[j]) * y[j];
        for (int j = 0; j < packs && s.inner; j++) theta ^= inner(a.data(), &powers[j * nl], nl) * V[j];
        for (int j = 0; j < nl && !s.inner; j += 8) { // eight fractions over one denominator
          Exprs top, bottom;
          for (int c = j; c < j + 8 && c < nl; c++) {
            if (!e) {
              Expr t = y[c];
              for (int r = 0; r < packs; r++) t ^= powers[r * nl + c] * V[r];
              u.push_back(share(t));
            }
            top.push_back(gamma[e * (nl + 16) + c] * u[c]), bottom.push_back(xi[c] ^ p[0]);
          }
          for (size_t r = 1; r < 8; r *= 2)
            for (size_t c = 0; c + r < top.size(); c += 2 * r)
              top[c] = top[c] * share(bottom[c + r]) ^ top[c + r] * share(bottom[c]), bottom[c] = bottom[c] * bottom[c + r];
          if (!e) poles.push_back(inverse(bottom[0]));
          theta ^= top[0] * poles[j / 8];
        }
        for (int j = 0; j < 16; j++) scale ^= X(j) * gamma[e * (nl + 16) + nl + j], theta ^= X(j) * quotients[16 * e + j];
        for (int j = 0; j < k - 1; j++) theta ^= X(j) * row[e * (k - 1) + j];
        theta ^= scale * pole * sum;
        check(B.mapped(theta, 500, [&](K c) { return K(T.coordinate(c)); }), "test row");
      }
    }
    if (slot != int(B.g.ncall)) abort();
    B.g.rec = B.at, B.g.D = *std::max_element(B.depth.begin(), B.depth.end());
  }
  // eq(r, c) / eq(tau, c) for layer d, from quotients for two or four pieces of the index
  std::map<std::array<u32, 3>, Expr> pieces;
  std::map<std::pair<int, u32>, Expr> ratios;
  Expr ratio(int d, u32 call, bool four) {
    Expr &o = ratios[{d, call}];
    if (!o.zero()) return o;
    Tensor &a = *layer[d].after, &c = *layer[d + 1].after;
    int n = a.factor.size();
    vector<int> cut = four ? vector<int>{0, n / 4, n / 2, 3 * n / 4, n} : vector<int>{0, n / 2, n};
    Exprs p;
    for (u32 i = 0; i + 1 < cut.size(); i++) {
      int bits = 0;
      for (int j = cut[i]; j < cut[i + 1]; j++) bits += ceil_log2(a.factor[j].size());
      u32 at = call & ((1 << bits) - 1);
      Expr &e = pieces[{u32(d), i, at}];
      if (e.zero()) e = quotient(a.range(cut[i], cut[i + 1], at, 3), c.range(cut[i], cut[i + 1], at, 3));
      p.push_back(e), call >>= bits;
    }
    return o = product(p);
  }
  std::map<u32, Expr> pairs;
  Expr pair_product(Expr a, const Expr &b) {
    Expr &c = pairs[B.freeze(a)];
    return c.zero() ? c = B.commit(a * b) : c;
  }
  vector<Exprs> eq_factors(const Exprs &x, bool paired) { // entries linear in x, y and a committed x y
    vector<Exprs> o;
    for (size_t i = 0; i < x.size(); i++)
      if (paired && i + 1 < x.size()) {
        Expr a = x[i], b = x[++i], c = pair_product(a, b);
        o.push_back({K(1) ^ a ^ b ^ c, a ^ c, b ^ c, c});
      } else
        o.push_back({x[i] ^ K(1), x[i]});
    return o;
  }
};
} // namespace
Emitted emit(const Format &f, int depth, const char *skip) {
  Emitter e(f, depth, skip);
  e.run();
  return {e.B.g, e.exports, e.B.names, int(e.B.paid)};
}
} // namespace wrap
