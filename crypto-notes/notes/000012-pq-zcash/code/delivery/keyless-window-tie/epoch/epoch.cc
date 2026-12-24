// epoch shape words dir [fault]: builds a synthetic epoch and writes dir/files (the rows), dir/files.clear (size, epoch,
// key, previous record, record, cap, prefixes, last row). If dir/epoch.statement exists (a digest, then each slice's point) it is used, and
// otherwise test values. The words, the key and the previous record are fixed test values. It proves K, writes dir/K.in (statement | proof), and checks it with the verifier's constraints.
#include "builder.h"
#include "node_verifier.h"
extern "C" {
#include "blake3.h"
extern int tr_gx;
}
#include "f127.h"
#include "opening.h"
#include "opening_verifier.h"
#include "standalone.h"
#include "../hash/chain.h"
#include "layout.h"
#include "tree.h"
#include "prover.h"
#include "verifier.h"
#include "format.h"
static double cpu() { struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static void save(const string &n, const void *p, size_t z, const char *md = "wb") { FILE *f = fopen(n.c_str(), md); if (!f || fwrite(p, 1, z, f) != z || fclose(f)) perror(n.c_str()), exit(3); }
int main(int c, char **v) {
  if (c < 4) return puts("epoch shape words dir [fault]"), 2;
  dsl_init(), vf_init(), chain_init();
  const EShape &s = eshape(v[1]);
  string d = v[3];
  if (c > 4) cheat = v[4];
  int np = 5 + s.lgR, odd = s.m0() & 1, ns = 3 + (2 << odd) + np * s.slices();
  static Fm f = epoch_format(s);
  {
    LV x, top(8);
    R(i, ns) x.push_back(in());
    copy(&x[3], &x[3 + (2 << odd)], &top[2 << odd]);
    vector<LV> pt;
    R(j, s.slices()) pt.push_back(LV(&x[ns - np * (s.slices() - j)], &x[0] + ns - np * (s.slices() - j - 1)));
    Vf t(f);
    EpochV k(t, s, CHAINID, {x[0], x[1]}, x[2], top, pt);
    for (auto &y : k.share) out(y);
    out(k.th), out(k.value);
    finish((d + "/K.check").c_str(), 9, 2);
  }
  double t0 = cpu();
  Epoch E(s, atol(v[2]), CHAINID, 1);
  F *T = (F *)huge(16 * E.R * s.words), top[8], record[2], prev[2] = {uf(3), uf(4)}, dg[2] = {uf(5), uf(6)};
#pragma omp parallel for
  FOR(i, E.R) E.row(i, T + i * s.words);
  vector<u32> pre(E.R);
  FOR(i, E.R) pre[i] = E.prefix(i);
  double t1 = cpu();
  climb(s, E.sp, E.cap(), CHAINID, prev, 1, top, record);
  long hd[2] = {E.n, 1};
  save(d + "/files", T, 16 * E.R * s.words);
  save(d + "/files.clear", hd, 16), save(d + "/files.clear", CHAINID, 32, "ab"), save(d + "/files.clear", prev, 32, "ab"), save(d + "/files.clear", record, 32, "ab");
  save(d + "/files.clear", E.cap(), 32 * E.capsize(), "ab"), save(d + "/files.clear", &pre[0], 4 * E.R, "ab");
  save(d + "/files.clear", T + (E.R - 1) * s.words, 16 * s.words, "ab");
  vector<vector<F>> pt(s.slices(), vector<F>(np));
  FILE *g = fopen((d + "/epoch.statement").c_str(), "rb");
  if (g) fread(dg, 16, 2, g);
  FOR(j, s.slices()) FOR(i, np) if (!g || fread(&pt[j][i], 16, 1, g) < 1) { long z[2] = {i, j}; b3(&pt[j][i], 16, z, 16); }
  // faults in what is committed
  auto is = [&](const char *x) { return !strcmp(cheat, x); };
  long lf = 1L << s.m0();
  if (is("clear")) { // faults in the clear data
    vector<F> cap(E.cap(), E.cap() + 2 * E.capsize());
    F *last = T + (E.R - 1) * s.words, y[8];
    auto test = [&](const char *what, int n, const EShape &z, long R, const F *row, const vector<F> &q) {
      auto run = [&](int d) { return DEL = d, clear_size(z, R, row, q, CHAINID, prev, 1, record, y) < 0 ? "refused" : "accepted"; };
      printf("%s: %s", what, run(-1));
      if (n) printf("; without test %d %s", n, run(n));
      puts("");
    };
    auto flip = [&](const char *what, int n, int k) { last[k] ^= F1, test(what, n, s, E.R, last, cap), last[k] ^= F1; };
    test("the true clear data", 0, s, E.R, last, cap);
    test("the row before the last sent as the last", 90, s, E.R - 1, last - s.words, cap);
    EShape z = s;
    z.least = E.sp + 1;
    test("a tree that a shape with shorter rows holds", 91, z, E.R, last, cap);
    Epoch O(s, E.n, CHAINID, 2);
    vector<F> row(s.words);
    O.row(E.R - 1, &row[0]);
    test("the cap and the last row of another tree", 92, s, E.R, &row[0], vector<F>(O.cap(), O.cap() + cap.size()));
    flip("a word changed in the last row", 93, 2);
    flip("a word past the end that is not all ones", 94, 2 * s.own() - 1);
    flip("a byte after the siblings that is not 0", 95, s.words - 1);
    return 0;
  }
  if (is("word")) E.in[8 * (lf + 5) + 2] ^= F1;
  if (is("node")) E.in[2 * (lf / 4 + 1)] ^= F1;
  if (is("padding")) E.in[8 * (2 * lf - 1)] ^= F1;
  if (is("dead-node")) E.in[2 * (lf / 2 - 1)] ^= F1;
  if (is("unused")) E.in[8 * (lf / 8 + 1)] ^= F1;
  if (is("size")) E.sp--;
  if (is("other-tree") || is("values") || is("carried")) {
    E.in[8 * (lf + 5) + 2] ^= F1, E.hash();
    FOR(i, 8) gap[i] = E.top[i] ^ top[i], E.top[i] = top[i];
  }
  if (is("shifted-top")) { // another tree, whose root is made up for in the input of node 0
    E.in[8 * (lf + 5) + 2] ^= F1, E.hash();
    FOR(i, 8) E.in[i] = E.top[i] ^ top[i], E.top[i] = top[i];
  }
  memcpy(g_fd, f.fd, 32), g_rank = f.rank, tr_gx = 0;
  u8 *pf = (u8 *)huge(1 << 23);
  F *st = (F *)pf;
  st[0] = dg[0], st[1] = dg[1], st[2] = uf(E.sp), memcpy(st + 3, top + (2 << odd), 32 << odd);
  FOR(j, s.slices()) memcpy(st + 3 + (2 << odd) + np * j, &pt[j][0], 16 * np);
  Tr t;
  tr_init(&t, pf + 16 * ns, 1 << 22, 0);
  double t2 = cpu(), w2 = now();
  epoch_prove(&t, E, dg, pt);
  double t3 = cpu(), w3 = now();
  save(d + "/K.in", pf, 16 * ns + t.n);
  Checker k((d + "/K.check").c_str());
  if (is("flips")) {
    int ok = 0;
    u64 z = 1;
    FOR(i, 200) { // the first 50 in the statement
      z = z * 6364136223846793005ULL + 1442695040888963407ULL;
      u8 *q = pf + (z >> 20) % (16 * ns + (i < 50 ? 0 : t.n)), b = 1 << (z >> 61);
      *q ^= b, ok += !k.run(pf), *q ^= b;
    }
    return printf("accepted %d of 200 flipped bits\n", ok), 0;
  }
  long bad = k.run(pf);
  int sh = 1, pr = fe(k.out(s.slices() + 1), prefix_value(s, &pre[0], pre.size(), k.out(s.slices())));
  FOR(j, s.slices()) { // what a true link exports
    vector<F> e(32), r(1L << s.lgR);
    F x = F0;
    feq(&pt[j][0], 5, &e[0], F1), peq(&pt[j][5], s.lgR, &r[0], F1);
    FOR(i, pre.size()) x ^= fm(r[i], fdot(&e[0], T + i * s.words + 32 * j, 32));
    sh &= fe(x, k.out(j));
  }
  printf("%ld words, %ld rows, proof %ld bytes: %s%s%s%s\n", E.n, (long)pre.size(), t.n, bad || !sh || !pr ? "refused by" : "accepted",
         bad ? " K" : "", sh ? "" : " the shares", pr ? "" : " the prefixes");
  if (memcmp(top, E.top, 128)) puts("cap and tree differ");
  fprintf(stderr, "processor seconds: table %.1f, K %.1f; elapsed %.1f (commit %.1f, sums %.1f, layers %.1f, weights %.1f, open %.1f)\n", t1 - t0,
          t3 - t2, (w3 - w2) / 1e3, etime[0] / 1e3, etime[1] / 1e3, etime[2] / 1e3, etime[3] / 1e3, etime[4] / 1e3);
}
