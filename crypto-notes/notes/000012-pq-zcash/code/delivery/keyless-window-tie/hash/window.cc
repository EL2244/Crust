// window shapes shape dir payments-per-second [odd share [junk kind, blocks [seed]]]
// Makes a synthetic window, its three tables and the inputs of B, O, X, TW and TN. The runs' common words are left for seal.
// With dir "-" it only counts gadgets and rows.
#include <algorithm>
#include <cmath>
#include <string>
#include <utility>
#include "native.h"
#include "tables.h"
#include "synthetic.h"
#include "plan.h"
#include "clear.h"
#include "common_words.h"
#include "read.h"
static string dir;
static void save(const char *n, const void *p, size_t z) {
  FILE *f = fopen((dir + "/" + n).c_str(), "wb");
  if (!f || fwrite(p, 1, z, f) != z || fclose(f)) exit(3);
}
template <class F> static void tapes(const char *name, int g, int common, F run) {
  vector<vector<u128>> t(1 << g);
  long bad = 0, calls = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : bad, calls)
  R(k, 1 << g) {
    tape = &t[k], broken = ncalls = 0;
    t[k].resize(common);
    run(k);
    bad += broken, calls += ncalls;
  }
  FILE *f = fopen((dir + "/" + name + ".in").c_str(), "wb");
  for (auto &x : t) if (!f || fwrite(x.data(), 16, x.size(), f) != x.size()) exit(3);
  if (fclose(f)) exit(3);
  printf("%s: %d runs, %ld hash calls%s\n", name, 1 << g, calls, bad ? ", constraints broken" : "");
}
static void paths(int v, vector<u128> &T, Clear &c) { // as oseal in the box
  const Table &t = SH.t[v];
  long n = c.R[v], pay = t.words - 2 * t.d;
  vector<L2> x(n + 1);
#pragma omp parallel for
  R(i, n) x[i] = keyed(v, 0, (L *)&T[i * t.words], pay, 0, 8);
  R(l, t.d) {
    R(i, n) memcpy(&T[i * t.words + pay + 2 * l], &x[i >> l ^ 1], 32);
    long e = (n - 1 >> l + 1) + 1;
    R(i, e) x[i] = keyed(v, l + 1, &LV(&x[2 * i][0], &x[2 * i][0] + 4)[0], 4, 0, 8);
    x[e] = {};
  }
  R(i, (n - 1 >> t.d) + 1) c.cap[v].push_back(toW(x[i]));
}
int main(int c_, char **v) {
  if (c_ < 5) return puts("window shapes shape dir payments-per-second [odd share [junk kind, blocks [seed]]]"), 2;
  f_init(), gadgets_init(), shape_load(v[1], v[2]);
  dir = v[3];
  if (getenv("FAULT")) FAULT = getenv("FAULT");
  double rate = atof(v[4]), odd = c_ > 5 ? atof(v[5]) : 0, t0 = now();
  const Junk *J = 0;
  long nj = c_ > 7 ? atol(v[7]) : 0, seed = c_ > 8 ? atol(v[8]) : 1;
  for (auto &j : JUNK) if (c_ > 6 && !strcmp(v[6], j.name)) J = &j;
  if (nj && !J) return puts("no such junk"), 2;
  GP = {1};
  R(i, 1 << 16) GP.push_back(mu(GP[i], 2));
  Clear c = {8192 - 200};
  vector<Block> K(WINDOW);
#pragma omp parallel for schedule(dynamic)
  R(h, WINDOW) K[h] = block(seed, c.h0 + h, 75 * rate, odd, h >= 100 && h < 100 + nj ? J : 0);
  double t1 = now();
  Plan P;
  P.dry = dir == "-";
  P.window(K, c.h0, {1, 2});
  static const char *N[] = {"BLK", "NODE", "LNODE", "LRUN", "STAMP", "MINT", "HEAD", "GROUP", "FILE", "ENTRY", "RUN60", "RUN32", "CHUNK", "CUT"};
  R(k, KINDS) printf("%s %ld/%ld%s ", N[k], P.count[k], P.cap[k], P.count[k] > P.cap[k] ? "!" : "");
  double need = 0; // hash calls of the gadgets in use
  R(k, KINDS) {
    int n[KINDS] = {};
    long at[KINDS] = {};
    vector<u128> t;
    Books b;
    n[k] = 4, tape = &t, ncalls = 0;
    pool(b, n, Pool(), at);
    need += ncalls / 4. * P.count[k];
    if (getenv("COSTS")) printf("%s costs %.2f ", N[k], ncalls / 4.);
  }
  printf("calls %.0f", need);
  c.x0 = P.x0, c.end = P.end.lab, c.bounds = P.bounds;
  Rng g{(u64)seed};
  c.hist = g.word(), c.span = g.word();
  for (W &f : c.frontier) f = g.word();
  for (auto &k : K) c.heads.push_back(k.head), c.roots.push_back(k.root), c.anchors.push_back(g.word());
  if (!fault("anchor")) c.anchors.back() = toW(anchor(c)); // the wallet opens the last anchor only
  c.branches.assign(WINDOW, BRANCH), c.branches[300] += fault("branch"), headers(c);
  keys(c);
  auto up = [](long n, int a) { return max(1L, n + (1L << a) - 1 >> a) << a; };
  c.R[BODIES] = up(P.rows, SH.t[0].a), c.R[WORDS] = 1L << SH.t[1].lgR, c.R[TAGS] = up((P.tags.size() + 16) / 17, SH.t[2].a);
  // Words
  vector<u128> T[3], pr(P.words.size());
  vector<int> fill(1 << LGB);
  T[1].assign(c.R[1] * SH.t[1].words, 0);
#pragma omp parallel for
  R(i, pr.size()) pr[i] = prf({KW[0].v ^ (!strcmp(FAULT, "keys") && P.words[i].group / SH.n[0][GROUP] >> SH.g[0] == 1), KW[1].v}, P.words[i].w.a, P.words[i].w.b).a;
  long forced = getenv("SURPLUS") ? atol(getenv("SURPLUS")) : 0; // the server may put any entry in the surplus
  bool many = fault("long-surplus");
  if (many) forced = SH.surplus + 1;
  R(i, pr.size()) {
    long b = pr[i] & (1 << LGB) - 1;
    u128 e = (pr[i] >> LGB & (ONE << 44) - 1) | ONE << 44 | (u128)P.words[i].place << 45;
    if (fault("lost-word")) continue;
    if (fill[b] < 96 && i >= forced) memcpy((u8 *)&T[1][b / 2 * SH.t[1].words] + 9 * (b % 2 * 96 + fill[b]++), &e, 9);
    else c.surplus.push_back(b | e << 32);
  }
  if (fault("extra-surplus")) c.surplus.push_back(5 | ONE << 76);
  if (fault("boundary")) c.bounds[1]++;
  bool over = P.over || c.surplus.size() > SH.surplus + many || c.R[2] > 1L << SH.t[2].lgR;
  printf("\nrows %ld/%d words %ld surplus %ld/%d entries %ld/%d units %ld: %s\n", P.rows, 1 << SH.t[0].lgR, pr.size(), c.surplus.size(),
         SH.surplus, P.tags.size(), 17 << SH.t[2].lgR, P.units, over ? "overflow" : "fits");
  if (P.dry || over) return over;
  // Tags
  struct E { u128 item, e; u32 q; };
  vector<E> es(P.tags.size());
#pragma omp parallel for
  R(i, es.size()) {
    auto &g = P.tags[i];
    u128 nu = (u64)H(tNONCE, {toL(g.a), {(u128)g.n, 0}})[0].v;
    L k[6] = {KN[0], KN[1], nu};
    auto s = call(0, k, 0, 8, 27);
    es[i] = {nu | mu(s[0].v, g.tag) >> 128 - TAGBITS << 64 | ONE << 107, g.tag | (u128)g.mark << 64, g.place | g.c - 1 << 23};
    if (!g.n) es[i].item |= mu(s[1].v, g.mark) >> 128 - MARKBITS << 91 | ONE << 106;
  }
  sort(es.begin(), es.end(), [](auto &a, auto &b) { return (u64)a.item < (u64)b.item; });
  if (fault("filter-order")) swap(es[0], es.back());
  T[2].assign(SH.t[2].words << SH.t[2].lgR, 0);
  R(i, es.size()) {
    c.filter.push_back(es[i].item);
    R(j, 1 + (i % 17 < 15 && i >= 17)) {
      u8 *o = (u8 *)&T[2][(i / 17 - j) * SH.t[2].words] + 20 * (i % 17 + 17 * j);
      memcpy(o, &es[i].e, 16), memcpy(o + 16, &es[i].q, 4);
      if (fault("overlap", j) || fault("overlap-run", j && i / 17 % (1 << SH.t[2].a) == 0) || fault("tag", !j && i % 17 == 16)) *o ^= 1;
    }
  }
  T[0].swap(P.T);
  if (fault("invent")) T[0][2 * (UNITS - DEPTH - 20)] = 1;
  if (fault("invent-flagged")) T[0][2 * (UNITS - DEPTH - 20)] = 1, P.flags[(UNITS - DEPTH - 20) / 128] |= ONE << (UNITS - DEPTH - 20) % 128;
  if (fault("byte")) T[0][2 * START + 20] ^= 4;
  // tests: live[k] says which runs of X are live, and held how many rows of each table the links are given
  long n = c.R[0] >> SH.t[0].a, run = (long)SH.t[0].words << SH.t[0].a, held[3];
  bool late = fault("late-run"), dead = late || fault("dead-run");
  c.R[0] += (long)(dead + late) << SH.t[0].a;
  R(i, 3) paths(i, T[i], c), held[i] = c.R[i];
  auto live = [&](int i, long k) { return i ? k << SH.t[i].a < c.R[i] : k < n || late && k == n + 1; };
  if (dead) fill_n(&T[0][n * run], run, 0), c.R[0] = n + 1 << SH.t[0].a;
  if (fault("odd-rows")) held[0] = c.R[0] += 5;
  if (fault("few-buckets")) c.R[1] -= 1 << SH.t[1].a;
  if (fault("cap")) R(i, 1 << SH.t[0].a) T[0][run + (i + 1) * SH.t[0].words - 1] ^= 1;
  if (fault("filter-tail")) c.filter.resize(17 * c.R[2] + 1), c.filter.back() = ~0ULL | ONE << 107;
  if (fault("cap-tail")) c.cap[0].resize(1 << SH.t[0].lgR - DEPTH), c.cap[0].push_back({1, 1});
  bool swapped = fault("swap-runs");
  if (fault("path")) T[0][SH.t[0].words - 2 * DEPTH] ^= 1;
  if (getenv("READ")) read_all(c, T, K, P);
  double t2 = now();
  LV lists, other;
  R(part, SH.parts + 1) {
    int j = part == SH.parts;
    vector<L2> l(1 << SH.g[j]);
    tapes(j ? "O" : part ? "B1" : "B0", SH.g[j], common(-1), [&](long k) {
      long at[KINDS];
      R(i, KINDS) at[i] = j ? SH.n[0][i] * runs(0) + k * SH.n[1][i] : ((part << SH.g[0]) + k) * SH.n[0][i];
      Books b;
      pool(b, SH.n[j], P.p, at);
      l[k] = b.cv;
    });
    for (auto &x : l) (j ? other : lists).push_back(x[0]), (j ? other : lists).push_back(x[1]);
  }
  vector<u128> items = c.filter;
  items.resize(17 << SH.t[2].lgR);
  R(i, 3) {
    int g = SH.t[i].lgR - SH.t[i].a;
    vector<L2> l(1 << g);
    tapes(i == 0 ? "X" : i == 1 ? "TW" : "TN", g, common(i), [&](long k) {
      Rows w = {T[i].data(), P.flags.data(), items.data(), k ^ (swapped && i == 1 && k < 2), live(i, k)};
      l[k] = rows(i, &w).list;
    });
    if (!i) for (auto &x : l) lists.insert(lists.end(), x.begin(), x.end());
    long m = (long)SH.t[i].words << SH.t[i].a;
    if (swapped && i == 1) swap_ranges(&T[i][0], &T[i][m], &T[i][m]);
    save(i == 0 ? "bodies" : i == 1 ? "words" : "tags", T[i].data(), 16 * held[i] * SH.t[i].words);
  }
  L2 a = chain(cFOLD, lists), b = chain(cFOLD, other);
  c.lists = toW(chain(cFOLD, {a[0], a[1], b[0], b[1]}));
  c.io(fopen((dir + "/clear").c_str(), "wb"), 1);
  fprintf(stderr, "seconds: blocks %.1f tables %.1f inputs %.1f\n", (t1 - t0) / 1e3, (t2 - t1) / 1e3, (now() - t2) / 1e3);
}
