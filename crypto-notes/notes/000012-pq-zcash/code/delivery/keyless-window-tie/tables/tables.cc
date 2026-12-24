// tables release full|small entry t:program.pg ...   writes entry.list, entry.tree and entry.root; program t is table t of the list
// tables prove full|small entry statement out [fault]  statement = three points and 16 values; out = the proof S
// tables test full|small entry t:program.pg ...      proves the values at fresh points, checks, cheats
#include <sys/wait.h>
#include <unistd.h>
#include "builder.h"
#include "node_verifier.h"
extern "C" {
#include "blake3.h"
extern int tr_gx;
void tb_evalm(int, const u32 *, const F *const *, const u32 *, F *);
}
#include "f127.h"
#include "opening.h"
#include "opening_verifier.h"
#include "standalone.h"
#include "layout.h"
#include "list.h"
#include "prover.h"
#include "verifier.h"
#ifndef S_RANK
#define S_RANK 6
#endif
static double cpu() { struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static void io(const string &n, void *p, size_t z, int wr) {
  FILE *f = fopen(n.c_str(), wr ? "wb" : "rb");
  if (!f || (wr ? fwrite(p, 1, z, f) : fread(p, 1, z, f)) != z) printf("file %s\n", n.c_str()), exit(3);
  fclose(f);
}
struct Statement { F pt[NPT][PB_], val[NT]; };
// points drawn from the root, and the values there by proof-node's own evaluation
static void fresh(Statement &s, const u8 *root, int c, char **v) {
  tb_init();
  static F e[8][512];
  FOR(p, NPT) {
    vector<F> g[8];
    const F *ep[8];
    u32 n[8];
    FOR(k, 8) { FOR(i, GMX[k]) { long z[7] = {p, k, i}; F a; memcpy(z + 3, root, 32), b3(&a, 16, z, 56); g[k].push_back(a); } }
    auto q = flat_point(g);
    memcpy(s.pt[p], &q[0], 16 * PB_);
    FOR(k, 8) reverse(g[k].begin(), g[k].end()), feq(&g[k][0], GMX[k], e[k], F1), ep[k] = e[k], n[k] = 1 << GMX[k];
    for (int i = 4; i < c; i++) {
      u32 a = atoi(v[i]), id = TP + a;
      if (table_point(a) == p) tb_prog(id, pg_load(strchr(v[i], ':') + 1)), tb_evalm(1, &id, ep, n, s.val + a);
    }
  }
}
int main(int c, char **v) {
  dsl_init(), vf_init();
  string cmd = v[1], en = v[3];
  const TLayout &y = strcmp(v[2], "small") ? LIST : SMALL_LIST;
  static Fm f = tables_format(y, S_RANK);
  memcpy(g_fd, f.fd, 32), g_rank = f.rank, tr_gx = 0;
  static const int gone[5] = {40, 41, 42, 22, -1};
  if (cmd == "test") FOR(j, 5) if (j == 4 || !fork()) { // the verifier, and copies that lack one check
    if (j < 4) freopen("/dev/null", "w", stdout);
    DEL = gone[j];
    LV x;
    R(i, 2 + NPT * PB_ + NT) x.push_back(in());
    vector<LV> pt;
    R(p, NPT) pt.push_back(LV(&x[2 + PB_ * p], &x[2 + PB_ * (p + 1)]));
    Vf t(f);
    tables_verify(t, y, {x[0], x[1]}, pt, LV(x.end() - NT, x.end()));
    finish((en + ".check" + (j < 4 ? to_string(DEL) : "")).c_str(), 9, S_RANK + 1);
    if (j < 4) _exit(0);
    while (wait(0) > 0) {}
  }
  List ls(y);
  ExactTree T;
  F *P = (F *)huge(16L << y.vars());
  T.shape(y, P);
  if (cmd == "release") {
    double t0 = cpu();
    for (int i = 4; i < c; i++) ls.add(atoi(v[i]), pg_load(strchr(v[i], ':') + 1));
    long n[2 * NPT] = {};
    FOR(b, PARTS) if (y.type(b) >= 0) n[y.type(b)] += ls.used[b];
    FOR(p, NPT) printf("point %ld: %ld terms of %ld, %ld items of %ld\n", p, n[2 * p], (long)y.n[p][0] << y.lo, n[2 * p + 1], (long)y.n[p][1] << y.lo);
    printf("%ld indices\n", ls.index.size());
    ls.pack(P), T.release();
    ls.save((en + ".list").c_str()), io(en + ".tree", T.nd, 64 * T.n(), 1), io(en + ".root", T.nd + 32, 32, 1);
    static Statement s;
    F o[NT] = {};
    fresh(s, T.nd + 32, c, v), ls.values(s.pt, o);
    if (memcmp(o, s.val, sizeof o)) return puts("list and tables differ"), 2;
    puts("list and tables agree at fresh points");
    fprintf(stderr, "processor seconds: release %.1f\n", cpu() - t0);
    return 0;
  }
  ls.load((en + ".list").c_str()), ls.pack(P);
  T.nd = (u8 *)mmap(0, 64 * T.n(), 1, MAP_SHARED, fileno(fopen((en + ".tree").c_str(), "rb")), 0);
  u8 *in_ = (u8 *)huge(1 << 22), *pf = in_ + 32 + sizeof(Statement);
  Statement &s = *(Statement *)(in_ + 32);
  memcpy(in_, T.nd + 32, 32);
  auto prove = [&] {
    Tr t;
    tr_init(&t, pf, 1 << 21, 0);
    double t0 = cpu(), w = now();
    tables_prove(&t, ls, T, P, s.pt, s.val);
    if (!cheat) fprintf(stderr, "processor seconds: S %.1f; elapsed %.1f (sums %.1f, tree %.1f, bits %.1f, opening %.1f)\n", cpu() - t0, (now() - w) / 1e3,
                         stime_[0] / 1e3, stime_[1] / 1e3, stime_[2] / 1e3, stime_[3] / 1e3);
    long n = t.n;
    tr_free(&t);
    return n;
  };
  if (cmd == "prove") {
    io(v[4], &s, sizeof s, 0);
    if (c > 6) cheat = 3;
    return io(v[5], pf, prove(), 1), 0;
  }
  fresh(s, T.nd + 32, c, v);
  Checker k((en + ".check").c_str());
  long n = prove();
  if (k.run(in_)) return printf("proof %ld bytes: refused\n", n), 1;
  printf("proof %ld bytes: accepted\n", n);
  int ok = 0;
  u64 z = 1;
  FOR(i, 100) {
    z = z * 6364136223846793005ULL + 1442695040888963407ULL;
    long j = (z >> 20) % (n + 32 + sizeof s);
    in_[j] ^= 1 << (z >> 60 & 7), ok += !k.run(in_), in_[j] ^= 1 << (z >> 60 & 7);
  }
  printf("accepted %d of 100 flipped bits\n", ok);
  vector<Checker> less;
  FOR(j, 4) less.emplace_back((en + ".check" + to_string(gone[j])).c_str());
  for (int a : {atoi(v[4]), atoi(v[c - 1]), 13}) {
    s.val[a] ^= F1;
    for (cheat = 0; cheat < 4; cheat++) {
      prove();
      printf("false value of table %d, carried to check %d: %ld false constraints, and %ld without it\n", a, gone[cheat], k.run(in_), less[cheat].run(in_));
    }
    s.val[a] ^= F1;
  }
}
