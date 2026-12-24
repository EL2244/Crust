// epoch-tie seal shape release dir words     builds a synthetic epoch and Files, and proves the links and K
// epoch-tie check shape release dir [flips]  the wallet's check of the epoch's tie
#include <string>
#include <omp.h>
#include <unistd.h>
#include <openssl/sha.h>
#include "../hash/native.h"
#include "../hash/tables.h"
#include "../hash/clear.h"
#include "f127.h"
#include "../link/prover.h"
extern "C" {
extern int tr_gx;
#include "programs.h"
#include "formats.h"
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
void *gk_px(const Pg *), tb_init(void);
}
namespace ep {
#ifdef HOOKS // DEL=n leaves out test n on the clear data
static int DEL = atoi(getenv("DEL") ?: "-1");
#else
enum { DEL = -1 };
#endif
#include "../epoch/layout.h"
#include "../epoch/tree.h"
#include "../epoch/prover.h"
#include "../epoch/format.h"
#include "files_slices.h"
}
using namespace ep;
static vector<u8> load(const string &n) {
  FILE *f = fopen(n.c_str(), "rb");
  vector<u8> x;
  if (f) fseek(f, 0, 2), x.resize(ftell(f)), rewind(f), fread(x.data(), 1, x.size(), f), fclose(f);
  return x;
}
static void save(const string &n, const void *p, long z, const char *md = "wb") { FILE *f = fopen(n.c_str(), md); fwrite(p, 1, z, f), fclose(f); }
static const EShape *S;
static struct { long epoch, zero; W prev, record; } hd; // from the headers
static W release, salt_;
static vector<F> cap, last;
static vector<u32> pre, hint;
static long groups() { return Layout(files_slice(*S, 0)).groups; }
static Slice at(int j) {
  Slice z = files_slice(*S, j);
  z.R = pre.size(), z.seg = 45 + hd.epoch % 15;
  struct { W salt; long t, lg, L, G; } q = {salt_, 3, z.a, z.L, z.G};
  W o = oracle("code", &q, sizeof q);
  memcpy(z.salt, &o, 32);
  return z;
}
static W linkdigest(int j, const u32 *h) {
  struct { W a, b, c, d; long R, seg, j, z; } q = {release, salt_, oracle("hints", h, 8192 * groups()), oracle("cap", &cap[0], 16 * cap.size()), (long)pre.size(), at(j).seg, j};
  return oracle("link", &q, sizeof q);
}
static W kdigest() {
  W q[3] = {release, hd.record, oracle("prefixes", &pre[0], 4 * pre.size())};
  return oracle("epoch", q, 96);
}
static L2 words(int j, const F *pt, bool *ok) { // digest of a link's points and of the values that follow from them
  Slice z = at(j);
  Layout Y(z);
  LV v((L *)pt, (L *)pt + Y.points());
  v.resize(Y.points() + Y.values());
  lb_open(&z, 0, 1);
  *ok &= wallet_values(Y, &hint[2048 * groups() * j], (F *)&v[0], (F *)&v[Y.points()]);
  lb_close();
  return chain(cFOLD, v);
}
static Pg *VP;
static F *w;
static vector<u8> ENT;
static double lap[3];
static bool check(const vector<u8> &tie) {
  double t0 = cpu_s();
  const EShape &s = *S;
  if (pre.empty() || last.size() != s.words || hint.size() != 2048 * groups() * s.slices() ||
      tie.size() < 16 + 16L * s.slices() * Layout(files_slice(s, 0)).points()) return 0;
  F top[8];
  long R_ = pre.size(), odd = s.m0() & 1, sp = clear_size(s, R_, &last[0], cap, CHAINID, &hd.prev, hd.epoch, &hd.record, top);
  if (sp < 0) return 0;
  const F *x = (const F *)&tie[0];
  W kd = kdigest();
  LV p{kd.a, kd.b, (u128)sp};
  R(i, 2 << odd) p.push_back(fu(top[(2 << odd) + i]));
  p.push_back(fu(*x)), p.push_back(fu(prefix_value(s, &pre[0], R_, *x++)));
  double t1 = cpu_s();
  bool ok = 1;
  R(j, s.slices()) {
    W d = linkdigest(j, &hint[2048 * groups() * j]);
    L2 h = words(j, x, &ok);
    x += Layout(files_slice(s, 0)).points();
    p.insert(p.end(), {d.a, d.b, (u128)R_, h[0], h[1]});
  }
  L2 pub = chain(cFOLD, p);
  if (ENT.size()) pub = chain(cFOLD, {pub[0], pub[1], ((L *)&ENT[0])[0], ((L *)&ENT[0])[1], ((L *)&ENT[0])[2], ((L *)&ENT[0])[3]});
  if (!ok) return 0;
  if (char *o = getenv("STATEMENT")) { FILE *f = fopen(o, "wb"); return fwrite(&pub, 32, 1, f), !fclose(f); } // for a join
  double t2 = cpu_s();
  long m = &tie[0] + tie.size() - (u8 *)x;
  if (m + 32 != VP->nin) return 0;
  vector<u8> in(VP->nin + 64);
  memcpy(&in[0], &pub, 32), memcpy(&in[32], x, m);
  ok = !gk_run(VP, &in[0], w, w + VP->nword, -1, 0, -1);
  lap[0] = t1 - t0, lap[1] = t2 - t1, lap[2] = cpu_s() - t2;
  return ok;
}
int main(int c, char **v) {
  f_init(), g_init(), gadgets_init();
  const EShape &s = *(S = &eshape(v[2] + 6));
  string d = realpath(v[4], 0);
  if (chdir(v[3])) return 2;
  memcpy(&release, &load("record")[0], 32);
  int np = 5 + s.lgR, odd = s.m0() & 1;
  if (!strcmp(v[1], "seal")) {
    double t0 = cpu_s();
    Epoch E(s, atol(v[5]), CHAINID, 1);
    F *T = (F *)huge(16L * s.words << s.lgR), top[8];
#pragma omp parallel for
    R(i, E.R) E.row(i, T + i * s.words);
    hd = {1, 0, {3, 4}};
    climb(s, E.sp, E.cap(), CHAINID, &hd.prev, hd.epoch, top, (F *)&hd.record);
    const char *planted = getenv("FAULT") ?: "";
    if (!strcmp(planted, "record")) hd.record.a ^= 1, planted = ""; // tests: the headers hold the record of another tree
    salt_ = oracle("salt", &hd, sizeof hd);
    cap.assign(E.cap(), E.cap() + 2 * E.capsize()), last.assign(T + (E.R - 1) * s.words, T + E.R * s.words);
    R(i, E.R) pre.push_back(E.prefix(i));
    hint.resize(2048 * groups() * s.slices());
    printf("tree and rows: %.1f processor seconds\n", cpu_s() - t0);
    vector<vector<F>> pt;
    vector<F> head(1);
    u8 *pf = (u8 *)huge(8 << 20);
    R(j, s.slices()) {
      t0 = cpu_s();
      Layout Y(at(j));
      files_fd(s, g_fd), g_rank = 1, tr_gx = 0;
      LinkProver P(Y);
      const char *fault = j || !*planted ? 0 : planted; // tests: a link on another table, and a point for K that makes up for it
      if (fault) T[3 * s.words] ^= F1;
      long n = P.run((u8 *)T, &hint[2048 * groups() * j], [&](u32 *h, F *o) { W x = linkdigest(j, h); memcpy(o, &x, 32), memcpy(pf, o, 48); }, pf + 48, (4 << 20) - 48, 2);
      save(d + "/link3" + to_string(j), pf, n + 48);
      head.insert(head.end(), &P.points[0], &P.points[0] + Y.points());
      pt.push_back(vector<F>(&P.export_point[0], &P.export_point[0] + np));
      if (fault) T[3 * s.words] ^= F1;
      if (fault && !strcmp(fault, "point")) {
        F y[2] = {}, &x = pt[0][0];
        vector<F> e(1L << np);
        R(b, 2) { x = uf(b), feq(&pt[0][0], np, &e[0], F1); R(i, E.R) y[b] ^= fdot(&e[32 * i], T + i * s.words, 32); }
        x = fm(y[0] ^ P.export_value, finv(y[0] ^ y[1]));
      }
      printf("link files %ld: %ld bytes, %.1f processor seconds\n", j, n, cpu_s() - t0);
    }
    release_pool();
    t0 = cpu_s();
    Fm f = epoch_format(s);
    memcpy(g_fd, f.fd, 32), g_rank = f.rank, tr_gx = 0;
    W kd = kdigest();
    F *st = (F *)pf;
    memcpy(st, &kd, 32), st[2] = uf(E.sp), memcpy(st + 3, top + (2 << odd), 32 << odd), st += 3 + (2 << odd);
    for (auto &p : pt) memcpy(st, &p[0], 16 * np), st += np;
    Tr t;
    tr_init(&t, (u8 *)st, 4 << 20, 0);
    head[0] = epoch_prove(&t, E, (F *)&kd, pt).th;
    save(d + "/K.in", pf, (u8 *)st - pf + t.n);
    printf("K: %ld bytes, %.1f processor seconds\n", t.n, cpu_s() - t0);
    save(d + "/tie.head", &head[0], 16 * head.size()), save(d + "/header", &hd, sizeof hd), save(d + "/cap", &cap[0], 16 * cap.size());
    save(d + "/last", &last[0], 16 * last.size()), save(d + "/prefixes", &pre[0], 4 * pre.size()), save(d + "/hints", &hint[0], 4 * hint.size());
    return 0;
  }
  static Fm f;
  fm_load(&f, "final.fm"), tb_init();
  R(i, TMAX) if (f.low[i]) tb_prog(i, f.low[i]);
  VP = pg_load("final.check");
  if (memcmp(VP->pad + 4, f.fd, 32) || !reg("check", VP->dg, 0)) return puts("release"), 2;
  ty_walk(VP, f.low), gk_px(VP);
  w = (F *)aligned_alloc(64, 16L * (VP->nword + VP->nform + 8 & -4));
  auto get = [&](auto &x, const char *n) { auto b = load(d + n); x.resize(b.size() / sizeof x[0]); copy_n(b.data(), x.size() * sizeof x[0], (u8 *)x.data()); };
  auto head = load(d + "/header");
  if (head.size() != sizeof hd) return puts("refused: no header"), 1;
  memcpy(&hd, &head[0], sizeof hd);
  salt_ = oracle("salt", &hd, sizeof hd);
  get(cap, "/cap"), get(last, "/last"), get(pre, "/prefixes"), get(hint, "/hints");
  ENT = load("entry");
  auto tie = load(d + "/tie");
  check(tie); // a first run, so that the times printed below are of a warm run
  bool ok = check(tie);
  printf("%s, tie of %ld bytes\n", ok ? "accepted" : "refused", tie.size());
  fprintf(stderr, "milliseconds: clear data %.1f links' values %.1f final proof %.1f\n", lap[0] * 1e3, lap[1] * 1e3, lap[2] * 1e3);
  if (c < 6 || !ok) return !ok;
  auto flip = [&](const char *what, void *p, long bytes) {
    int acc = 0, k = atoi(v[5]);
    static u64 z = 1;
    R(i, k) {
      z = z * 6364136223846793005 + 1442695040888963407;
      u8 *q = (u8 *)p + (z >> 20) % bytes, b = 1 << (z >> 61);
      *q ^= b, acc += check(tie), *q ^= b;
    }
    printf("one bit flipped in %s: accepted %d of %d\n", what, acc, k);
  };
  flip("the tie", &tie[0], tie.size()), flip("a hint", &hint[0], 4 * hint.size()), flip("the record", &hd.record, 32);
  flip("the cap", &cap[0], 16 * cap.size()), flip("the prefixes", &pre[0], 4 * pre.size()), flip("the last row", &last[0], 16 * last.size());
  if (ENT.size()) flip("the entry", &ENT[0], 64);
}
