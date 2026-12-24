// The schedule of a slot program: in which order the prover undoes its sums and products.
#pragma once
#include <stdlib.h>
#include <algorithm>
#include <queue>
#include "../../flat-proof/program.h"
typedef uint32_t u32;
using std::vector;

enum { VIEW, SUM, PUBLIC, HINT }; // kinds of wire
enum { MAX_STAGES = 32 };

struct Stage {
  vector<u32> expand; // sums to expand, last wire first
  vector<u32> factor; // the factors u of the products to open
  vector<u32> first;  // products of factor e are first[e] .. first[e + 1]
  vector<u32> other;  // the other factor of each product
  vector<u32> sum;    // the sum that names each product
};

struct Schedule {
  int stages = 0;
  vector<u32> wires; // every wire that a constraint depends on, in order
  Stage stage[MAX_STAGES + 1];
};

template <class T> static void each_operand(const Prog &G, const Wire &w, T f) {
  if (w.t != SUM) return;
  for (u32 j = 0; j < w.nx; j++) f(G.X[w.x0 + j]);
  for (u32 j = 0; j < w.nl; j++) f(G.L[w.l0 + j].w);
  for (u32 j = 0; j < w.np; j++) f(G.P[w.p0 + j].u), f(G.P[w.p0 + j].v);
}

// What the prover needs to fill in a hint
template <class T> static void each_hint_source(const Prog &G, const Wire &w, T f) {
  if (w.t != HINT) return;
  f(w.src);
  if (w.op == 2)
    for (u32 j = 0; j < 8; j++) f(G.X[w.x0 + j]);
}

static int bits_for(size_t n) {
  int k = 0;
  while ((size_t)1 << k < n) k++;
  return k;
}

struct Product {
  u32 u, v, sum;
  int least, most; // the stages at which it may be opened
  u32 factor;      // the choice: under which factor, and at which stage
  int stage;
};

// Words that the verifier's circuit commits to for a sum of n products, which it cuts into rows of nearly 2^k terms
static int rows_for(long n) {
  int rows = n > 0;
  for (; n > 3 && ((1L << bits_for(n)) - n > std::max(1L, n / 8) || n > 1024); rows++)
    n -= std::min(1024L, 1L << (bits_for(n) - 1));
  return rows;
}

// Chooses a factor and a stage for each product. A factor costs the verifier two words at each stage that uses it,
// and a wire costs rows_for(products in which it is the other factor). First cover greedily, then move single
// products while that saves words.
static void choose_factors(vector<Product> &t, size_t wires, int stages) {
  auto id = [&](u32 w, int l) { return (size_t)w * (stages + 1) + l; };
  vector<vector<u32>> in(wires);
  vector<int> degree(id(wires, 0)), used(degree.size()), terms(wires);
  auto options = [&](const Product &p, auto f) {
    for (int l = p.least; l <= p.most; l++) {
      f(p.u, l);
      if (p.v != p.u) f(p.v, l);
    }
  };
  for (u32 j = 0; j < t.size(); j++) {
    in[t[j].u].push_back(j);
    if (t[j].v != t[j].u) in[t[j].v].push_back(j);
    options(t[j], [&](u32 w, int l) { degree[id(w, l)]++; });
  }
  std::priority_queue<std::pair<int, long>> queue;
  for (size_t i = 0; i < degree.size(); i++)
    if (degree[i]) queue.push({degree[i], -(long)i});
  while (queue.size()) {
    auto [d, i] = queue.top();
    queue.pop();
    if (d != degree[i = -i]) {
      if (degree[i]) queue.push({degree[i], -i});
      continue;
    }
    u32 w = i / (stages + 1);
    int l = i % (stages + 1);
    for (u32 j : in[w])
      if (Product &p = t[j]; !p.stage && p.least <= l && l <= p.most) {
        p.factor = w, p.stage = l, used[i]++, terms[p.u ^ p.v ^ w]++;
        options(p, [&](u32 x, int k) { degree[id(x, k)]--; });
      }
  }
  for (long moves = 1; moves;) {
    moves = 0;
    for (Product &p : t)
      options(p, [&](u32 w, int l) {
        u32 from = p.u ^ p.v ^ p.factor, to = p.u ^ p.v ^ w;
        if (w == p.factor && l == p.stage) return;
        int change = 2 * !used[id(w, l)] - 2 * (used[id(p.factor, p.stage)] == 1);
        if (from != to)
          change += rows_for(terms[from] - 1) - rows_for(terms[from]) + rows_for(terms[to] + 1) - rows_for(terms[to]);
        if (change >= 0) return;
        used[id(p.factor, p.stage)]--, used[id(w, l)]++, terms[from]--, terms[to]++;
        p.factor = w, p.stage = l, moves++;
      });
  }
}

static Schedule make_schedule(const Prog &G) {
  size_t n = G.w.size();
  vector<char> weighted(n);
  for (u32 a : G.az) weighted[a] = 1;
  for (size_t i = n; i--;)
    if (weighted[i]) each_operand(G, G.w[i], [&](u32 x) { weighted[x] = 1; });
  // A product can be opened one stage above the deeper of its factors.
  Schedule S;
  vector<int> depth(n);
  vector<Product> products;
  for (u32 i = 0; i < n; i++) {
    if (!weighted[i]) continue;
    const Wire &w = G.w[i];
    S.wires.push_back(i);
    each_operand(G, w, [&](u32 x) {
      if (x >= i) puts("a sum names a later wire"), exit(1);
      depth[i] = std::max(depth[i], depth[x]);
    });
    for (u32 j = 0; w.t == SUM && j < w.np; j++) {
      PT p = G.P[w.p0 + j];
      products.push_back({p.u, p.v, i, 1 + std::max(depth[p.u], depth[p.v])});
      depth[i] = std::max(depth[i], products.back().least);
    }
    S.stages = std::max(S.stages, depth[i]);
  }
  if (S.stages > MAX_STAGES) puts("too many stages"), exit(1);
  // It may wait no longer than its sum can: below the products that name the sum, and not above the sums that do.
  vector<int> latest(n, S.stages);
  for (Product &p : products)
    for (u32 x : {p.u, p.v}) latest[x] = std::min(latest[x], p.least - 1);
  for (size_t j = S.wires.size(); j--;) {
    u32 i = S.wires[j];
    each_operand(G, G.w[i], [&](u32 x) { latest[x] = std::min(latest[x], latest[i]); });
  }
  for (Product &p : products) p.most = latest[p.sum];
  choose_factors(products, n, S.stages);
  // A sum is expanded at the stage of its deepest term.
  std::fill(depth.begin(), depth.end(), 0);
  for (Product &p : products) depth[p.sum] = std::max(depth[p.sum], p.stage);
  for (u32 i : S.wires) each_operand(G, G.w[i], [&](u32 x) { depth[i] = std::max(depth[i], depth[x]); });
  for (size_t j = S.wires.size(); j--;)
    if (u32 i = S.wires[j]; G.w[i].t == SUM) S.stage[depth[i]].expand.push_back(i);
  std::stable_sort(products.begin(), products.end(), [](auto &a, auto &b) { return a.factor < b.factor; });
  for (Product &p : products) {
    Stage &s = S.stage[p.stage];
    if (s.factor.empty() || s.factor.back() != p.factor) s.factor.push_back(p.factor), s.first.push_back(s.other.size());
    s.other.push_back(p.u ^ p.v ^ p.factor);
    s.sum.push_back(p.sum);
  }
  for (int l = 1; l <= S.stages; l++) S.stage[l].first.push_back(S.stage[l].other.size());
  return S;
}

// The file: stages, bits of a tile number, bits of a constraint number, then lists, each after its length.
static vector<u32> schedule_words(const Prog &G, const Schedule &S, int tiles) {
  vector<u32> o{(u32)S.stages, (u32)bits_for(tiles), (u32)bits_for(G.az.size() + G.fx.size())};
  auto put = [&](const vector<u32> &v) {
    o.push_back(v.size());
    o.insert(o.end(), v.begin(), v.end());
  };
  put(S.wires);
  for (int l = 0; l <= S.stages; l++) {
    const Stage &s = S.stage[l];
    put(s.expand), put(s.factor), put(s.first), put(s.other), put(s.sum);
  }
  return o;
}

static Schedule read_schedule(const char *file) {
  FILE *f = fopen(file, "rb");
  u32 head[3];
  if (!f || fread(head, 4, 3, f) != 3 || head[0] > MAX_STAGES) printf("no schedule in %s\n", file), exit(1);
  auto get = [&](vector<u32> &v) {
    u32 n = 0;
    if (fread(&n, 4, 1, f) != 1) exit(1);
    v.resize(n);
    if (fread(v.data(), 4, n, f) != n) exit(1);
  };
  Schedule S;
  S.stages = head[0];
  get(S.wires);
  for (int l = 0; l <= S.stages; l++) {
    Stage &s = S.stage[l];
    get(s.expand), get(s.factor), get(s.first), get(s.other), get(s.sum);
  }
  fclose(f);
  return S;
}
