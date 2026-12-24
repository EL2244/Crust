// wallet shapes shape release dir [flips]
// The wallet's check of a window's tie. It reads the clear data and the hints from dir, derives salts, keys and challenges,
// recomputes the values that the links took as given, rebuilds F's public input, and checks the final proof on it.
// With WORDS_ONLY set it takes digests for Bodies and Tags.
#include <string>
#include <fcntl.h>
#include <unistd.h>
#include <omp.h>
#include "../hash/native.h"
#include "../hash/tables.h"
#include "../hash/clear.h"
#include "../hash/common_words.h"
#include "../hash/challenges.h"
#include "f127.h"
#include "../link/prover.h"
#include "slices.h"
#include "statement.h"
extern "C" {
#include "programs.h"
#include "formats.h"
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
void *gk_px(const Pg *), tb_init(void);
}
static Pg *VP;
static F *w;
static Clear c;
static u32 *hint[3][2];
static double lap[4];
static const L *given; // with WORDS_ONLY set: the digests that stand for Bodies and Tags
static long spared;
static L *ENT; // the release's entry for this record, if the circuit tables are proved
#ifdef HOOKS // DEL=n leaves out test n
#define TEST(n, ...) if (!(__VA_ARGS__) && n != atoi(getenv("DEL") ?: "")) return 0
#else
#define TEST(n, ...) if (!(__VA_ARGS__)) return 0
#endif
static bool clear_ok() { // tests on the clear data
  L2 root = anchor(c);
  TEST(86, c.branches == vector<long>(WINDOW, BRANCH));
  TEST(87, root[0].v == c.anchors.back().a && root[1].v == c.anchors.back().b);
  R(t, 3) {
    const Table &T = SH.t[t];
    TEST(80, c.R[t] >= 1 && c.R[t] <= 1L << T.lgR && c.cap[t].size() == (c.R[t] - 1 >> T.d) + 1);
    TEST(81, c.R[t] % (1 << T.a) == 0);
  }
  TEST(82, c.R[WORDS] == 1L << SH.t[WORDS].lgR);
  TEST(83, c.surplus.size() <= SH.surplus);
  R(i, c.bounds.size()) {
    u128 b = c.bounds[i], a = c.bounds[i ? i - 1 : 0];
    TEST(84, b >> 32 < c.R[BODIES] && !((u32)b >> 23) && (i ? b >> 32 > a >> 32 && (u32)b > (u32)a : !(b >> 32)));
  }
  TEST(85, c.filter.size() <= 17 * c.R[TAGS]);
  long run = 0;
  R(i, c.filter.size()) {
    u128 y = c.filter[i];
    run = i && (u64)y == (u64)c.filter[i - 1] ? run + 1 : 1;
    TEST(85, y >> 107 == 1 && run <= 16 && (!i || (u64)y >= (u64)c.filter[i - 1]));
  }
  for (u128 s : c.surplus) TEST(83, !((u32)s >> LGB) && !(s >> 100) && s >> 76 & 1);
  return 1;
}
static bool check(const u8 *tie, long n) {
  double t0 = cpu_s();
  long head = 16;
  R(t, 3) head += 16L * SH.t[t].slices * Layout(slice(t, 0)).points();
  if (n < head || !headers(c) || !clear_ok()) return 0;
  keys(c), spared = given ? -128 : 0;
  const L *x = (const L *)tie + 1;
  LV words[3][2], hd;
  R(t, 3) R(s, SH.t[t].slices) {
    Slice sl = slice_at(c, t, s);
    Layout Y(sl);
    const L *g = given + 10 + 4 * (hd.size() / 2);
    if (given && t != WORDS) {
      words[t][s] = LV(g, g + 4), hd.push_back(g[0]), hd.push_back(g[1]);
      x += Y.points(), spared += 16 * Y.points() - 64;
      continue;
    }
    W d = linkdigest(c, t, s, hint[t][s]);
    LV v(x, x + Y.points());
    x += v.size();
    v.resize(Y.points() + Y.values());
    lb_open(&sl, 0, 1);
    bool ok = wallet_values(Y, hint[t][s], (F *)&v[0], (F *)&v[Y.points()]);
    lb_close();
    if (!ok) return 0;
    L2 h = chain(cFOLD, v);
    words[t][s] = {d.a, d.b, h[0], h[1]};
    hd.push_back(d.a), hd.push_back(d.b);
  }
  double t1 = cpu_s();
  Digests p = given ? Digests{{{given[0], given[1]}, capdigest(c, WORDS), {given[4], given[5]}}, {given[6], given[7]}, {given[8], given[9]}, chain(cFOLD, hd)}
                    : digests(c, chain(cFOLD, hd));
  W sd = seed(c, p, RECORD);
  if (((u64 *)tie)[1]) return 0;
  TEST(88, ground(sd, *(u64 *)tie));
  challenges(sd, *(u64 *)tie);
  L2 pub = statement(c, p, words, 0);
  if (ENT) pub = chain(cFOLD, {pub[0], pub[1], ENT[0], ENT[1], ENT[2], ENT[3]});
  if (char *o = getenv("STATEMENT")) { FILE *f = fopen(o, "wb"); return fwrite(&pub, 32, 1, f), !fclose(f); } // for a join
  double t2 = cpu_s();
  long m = tie + n - (u8 *)x;
  if (m + 32 != VP->nin) return 0;
  vector<u8> in(VP->nin + 64);
  memcpy(&in[0], &pub, 32), memcpy(&in[32], x, m);
  bool ok = !gk_run(VP, &in[0], w, w + VP->nword, -1, 0, -1);
  lap[0] = t1 - t0, lap[1] = t2 - t1, lap[2] = cpu_s() - t2;
  return ok;
}
int main(int n, char **v) {
  f_init(), g_init(), gadgets_init(), shape_load(v[1], v[2]);
  string d = realpath(v[4], 0);
  if (chdir(v[3])) return 2;
  static Fm f;
  fm_load(&f, "final.fm"), tb_init();
  R(i, TMAX) if (f.low[i]) tb_prog(i, f.low[i]);
  VP = pg_load("final.check");
  if (memcmp(VP->pad + 4, f.fd, 32) || !reg("check", VP->dg, 0)) return puts("release"), 2;
  ty_walk(VP, f.low), gk_px(VP);
  w = (F *)aligned_alloc(64, 16L * (VP->nword + VP->nform + 8 & -4));
  long z, zt;
  memcpy(&RECORD, mapped("record", &z, 0), 32);
  ENT = (L *)mapped("entry", &z, 0);
  c.io(fopen((d + "/clear").c_str(), "rb"), 0);
  R(t, 3) R(s, SH.t[t].slices) {
    u8 *h = mapped(d + "/hints" + to_string(t) + to_string(s), &z, 0);
    if (!h || z != hintbytes(t)) return puts("refused: hints and slices differ"), 1;
    memcpy(hint[t][s] = (u32 *)malloc(z), h, z);
  }
  if (getenv("WORDS_ONLY")) {
    given = (L *)mapped(d + "/digests", &z, 0);
    if (!given || z != 16 * (10 + 4 * (SH.t[0].slices + SH.t[1].slices + SH.t[2].slices))) return puts("refused: digests and slices differ"), 1;
    c.bounds.clear(), c.filter.clear();
  }
  u8 *m = mapped(d + "/tie", &zt, 0);
  if (!m) return puts("refused: no tie"), 1;
  u8 *tie = (u8 *)aligned_alloc(64, zt + 64 & -64);
  memcpy(tie, m, zt);
  check(tie, zt); // a first run, so that the times printed below are of a warm run
  bool ok = check(tie, zt);
  printf("%s, tie of %ld bytes\n", ok ? "accepted" : "refused", zt + 48 - spared); // with the digest of the lists and the last label
  fprintf(stderr, "milliseconds: links' values %.1f clear data %.1f final proof %.1f\n", lap[0] * 1e3, lap[1] * 1e3, lap[2] * 1e3);
  if (n < 6 || !ok) return !ok;
  auto flip = [&](const char *what, void *p, long bytes) {
    int acc = 0, k = atoi(v[5]);
    static u64 s = 1;
    R(i, bytes ? k : 0) {
      s = s * 6364136223846793005 + 1442695040888963407;
      u8 *q = (u8 *)p + (s >> 20) % bytes, b = 1 << (s >> 61);
      *q ^= b, acc += check(tie, zt), *q ^= b;
    }
    printf("one bit flipped in %s: accepted %d of %d\n", what, acc, bytes ? k : 0);
  };
  flip("the tie", tie, zt), flip("a hint", hint[0][0], hintbytes(0) / 4 * 4), flip("the block before", &c.x0, 32);
  flip("the headers", c.heads.data(), 32 * WINDOW), flip("the blocks' roots", c.roots.data(), 32 * WINDOW);
  flip("the branches", c.branches.data(), 8 * WINDOW);
  R(t, 3) flip((string("the cap of ") + TABLE[t]).c_str(), c.cap[t].data(), 32 * c.cap[t].size());
  flip("the boundaries", c.bounds.data(), 16 * c.bounds.size()), flip("the filter", c.filter.data(), 16 * c.filter.size());
  flip("the surplus", c.surplus.data(), 16 * c.surplus.size());
}
