// link_test a L G k sparse panels lg-panels first per R [keep [rows file]]: proves one slice of a table of fixed random
// bytes, under constant seeds, checks the proof by running the verifier's constraints, and does the wallet's part.
// WARM=1 times a second run, BOX=1 compares the hints with the box's Build, FAULT, LIE, GIVEN and LAZY plant faults
// (prover.h), and DEL=n deletes a check.
#include "builder.h"
#include "node_verifier.h"
extern "C" {
#include "blake3.h"
extern int tr_gx;
}
#include "f127.h"
#include "verifier.h"
#include "standalone.h"
#include "prover.h"
int main(int c, char **v) {
  if (c < 11) return puts("link_test a L G k sparse panels lg-panels first per R [keep [rows file]]"), 2;
  dsl_init(), vf_init(), gdsl_init();
  Slice s = {atoi(v[1]), atoi(v[2]), atoi(v[3]), atoi(v[4]), atoi(v[5]), 0, atoi(v[6]), atoi(v[7]), atoi(v[8]), atoi(v[9]), atol(v[10]), {1}, {2}};
  Layout Y(s);
  if (Y.groups > 32 || s.R < 1 || s.R > 1L << s.a) return puts("shape"), 2;
  u32 fd[8] = {7, 1};
  static Fm f = foreign_format(fd, 1);
  char fn[] = "/tmp/link_test_XXXXXX";
  if (close(mkstemp(fn))) return perror(fn), 3;
  {
    L d0 = in(), d1 = in(), rw = in();
    LinkVerifier V_(Y, f);
    V_.run({d0, d1}, rw);
    for (auto &x : V_.points) out(x);
    for (auto &x : V_.values) out(x);
    for (auto &x : V_.r) out(x);
    out(V_.value);
    finish(fn, 9, 2);
  }
  memcpy(g_fd, fd, 32), g_rank = 1, tr_gx = 0;
  u8 *rows = (u8 *)huge(s.R * s.L), *pf = (u8 *)huge(4 << 20);
  u64 z = 1;
  FOR(i, s.R * s.L / 8) z = z * 6364136223846793005ULL + 1442695040888963407ULL, ((u64 *)rows)[i] = z ^ z >> 29;
  FILE *in_ = c > 12 ? fopen(v[12], "rb") : 0;
  if (c > 12 && (!in_ || fread(rows, s.L, s.R, in_) != s.R)) return puts("short file"), 1;
  if (getenv("FAULT")) FAULT = atoi(getenv("FAULT")), SENT = DEL;
  if (getenv("LIE")) LIE = atoi(getenv("LIE"));
  if (getenv("GIVEN")) GIVEN = 1;
  if (getenv("LAZY")) LAZY = atoi(getenv("LAZY"));
  static u32 hint[32 * 2048];
  LinkProver P(Y);
  double t0, w0;
  long n;
  for (int k = getenv("WARM") ? 2 : 1; k--;)
    t0 = cpu_s(), w0 = now(), n = P.run(rows, hint, [&](u32 *h, F *o) { b3(o, 32, h, 4 * 2048 * Y.groups), memcpy(pf, o, 48); }, pf + 48, (4 << 20) - 48, c > 11 ? atoi(v[11]) : 2);
  fprintf(stderr, "proved in %.1f processor seconds, %.1f s elapsed\n", cpu_s() - t0, (now() - w0) / 1e3);
  Checker k(fn);
  unlink(fn);
  long bad = k.run(pf);
  printf("proof %ld bytes, %d read; false constraints %ld\n", n, k.P->nin - 48, bad);
  if (bad && getenv("VERB")) FOR(i, bad < 8 ? bad : 8) printf("  slot %ld\n", (long)k.er[2 * i][0]);
  std::vector<F> pt, val(Y.values());
  FOR(i, Y.points()) pt.push_back(k.out(i));
  if (getenv("BOX")) lb_open(&s, rows, 1), printf("hints %s the box's\n", lb_check_hints(hint) ? "equal" : "differ from"), lb_close();
  lb_open(&s, 0, 1);
  t0 = cpu_s();
  bool ok = wallet_values(Y, hint, pt.data(), val.data());
  fprintf(stderr, "wallet %.1f ms\n", (cpu_s() - t0) * 1e3);
  FOR(i, val.size()) ok &= fe(val[i], k.out(pt.size() + i));
  Pt r;
  FOR(i, s.a + Y.b) r.push_back(k.out(pt.size() + val.size() + i));
  std::vector<F> e(1L << Y.b), g(1L << s.a);
  feq(r.data(), Y.b, e.data(), F1), feq(r.data() + Y.b, s.a, g.data(), F1);
  F x = F0;
  long take = s.sparse ? s.np * (128 / s.G) : 128L * s.per, from = s.first * (s.sparse ? 1 : 128);
  FOR(i, s.R) FOR(j, take) x ^= fm(fm(g[i], e[j]), _mm_loadu_si128((F *)(rows + i * s.L) + from + j));
  printf("wallet's %d points and %d values %s; export %s\n", Y.points(), Y.values(), ok ? "agree" : "differ", fe(x, k.out(pt.size() + val.size() + r.size())) ? "true" : "false");
  if (!bad && !FAULT && !LAZY) {
    int acc = 0;
    for (int j : {0, 16, 40}) pf[j] ^= 1, acc += !k.run(pf), pf[j] ^= 1; // byte 8 of R is only absorbed
    for (u128 xi : {(u128)1, P127 - 1}) pt[5] = uf(xi), acc += wallet_values(Y, hint, pt.data(), std::vector<F>(val).data());
    printf("accepted %d of 3 changed statements and 2 values of xi\n", acc);
    acc = 0;
    FOR(i, 40) {
      z = z * 6364136223846793005ULL + 1442695040888963407ULL;
      long j = (z >> 20) % (n + 48);
      pf[j] ^= 1 << (z >> 60 & 7);
      if (!k.run(pf)) {
        bool same = true;
        FOR(h, val.size()) same &= fe(val[h], k.out(pt.size() + h));
        acc += same;
      }
      pf[j] ^= 1 << (z >> 60 & 7);
    }
    printf("accepted %d of 40 flipped bits\n", acc);
  }
}
