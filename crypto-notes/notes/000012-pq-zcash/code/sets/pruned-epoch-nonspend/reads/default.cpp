// default.cpp: default-mode reads of one file's tree on the two-level private read (shared/private-read, 1,638 B records, a secret a slot,
// no digest) clear: router (server.cpp) + nodes of height 8; trip 1: 16 nodes of height 2, their first words, siblings of heights 4..7;
// trip 2: 16 leaves. Slots = max(8, power of two), pads are fresh words, order uniform; env LOW = half-height tables (fewer bytes, more
// RAM), TH = workers of the table build
#include "tree.h"
#include <sys/random.h>
typedef unsigned char u8;
extern "C" {
void *gt_new(const u32 *, long, int);
int gt_put(void *, int, int, const u8 *, long, const u32 *);
void gt_threads(int), gt_pub(void *, u8 *), gt_query(const u32 *, long, int, int, long, const u32 *, u8 *),
    gt_answer(void *, const u8 *, int, u8 *, const int *, int),
    gt_decode(const u32 *, long, int, long, const u32 *, const u32 *, const u8 *, const u8 *, u8 *), gt_free(void *, int);
long gt_up(long, int), gt_down(), gt_shared(), seg_open(void *), seg_clear(const u64 *), seg_blk(const u64 *);
}
enum { RW = 1638 };
static const u32 PAR[8] = {1};
static void fresh(void *p, long n) {
  for (long o = 0, r; o < n; o += r)
    if ((r = getrandom((u8 *)p + o, n - o, 0)) < 1) abort();
}
struct Tb {
  void *t;
  long R, n;
  int nb, id;
  vector<u32> s;
  vector<u8> sh;
  double tq = 0, ta = 0;
  int missing = 0; // replies whose counter says that no candidate for the online block was small
  template <class G>
  Tb(long R, long n, int id, const u64 *Rc, G rec) : R(R), n(n), nb((n + R - 1) / R), id(id), s(8 * nb), sh(gt_shared()) {
    t = gt_new(PAR, R, id);
    vector<u8> x(std::min(32 * R, n) * RW);
    for (int b = 0; b < nb; b += 32) {
      int m = std::min(32, nb - b);
      long k = std::min(m * R, n - b * R);
      memset(&x[0], 0, k * RW);
      for (long i = 0; i < k; i++) rec(b * R + i, &x[i * RW]);
      for (int j = 0; j < m; j++) memcpy(&s[8 * (b + j)], Rc, 32), s[8 * (b + j)] ^= id;
      while (!gt_put(t, b, m, &x[0], k, &s[8 * b]))
        for (int j = 0; j < m; j++) s[8 * (b + j) + 1]++;
    }
    gt_pub(t, &sh[0]);
  }
  vector<u8> re;
  vector<u32> sd;
  void ask(const vector<long> &p) {
    int C = p.size();
    long u = gt_up(R, nb);
    vector<u8> up(u * C);
    vector<int> c(nb);
    for (int i = 0; i < nb; i++) c[i] = i;
    re.resize(gt_down() * C);
    sd.resize(8 * C);
    double z = omp_get_wtime();
    fresh(&sd[0], 32 * C);
    for (int i = 0; i < C; i++) gt_query(PAR, R, nb, id, p[i], &sd[8 * i], &up[u * i]);
    double y = omp_get_wtime();
    gt_answer(t, &up[0], C, &re[0], &c[0], nb);
    tq += y - z;
    ta += omp_get_wtime() - y;
    for (int i = 1; i <= C; i++) missing += re[gt_down() * i - 1] > 3;
  }
  void get(int i, long p, u64 *o, int dm) {
    u8 *r = &re[gt_down() * i];
    double z = omp_get_wtime();
    if (dm) r[5200 + 37 * i] ^= 0x81, r[5201 + 37 * i] ^= 0x81;
    gt_decode(PAR, R, id, p, &s[8 * (p / R)], &sd[8 * i], &sh[0], r, (u8 *)o);
    if (dm) r[5200 + 37 * i] ^= 0x81, r[5201 + 37 * i] ^= 0x81;
    else tq += omp_get_wtime() - z;
  }
};
extern "C" int default_rows(void *fl, const u64 *Rc, int n, const u64 *w, u64 *out, int lie, long *by) {
  EpochFile *z = (EpochFile *)fl;
  const TC &T = z->C;
  seg_open(fl);
  long cl = seg_clear(Rc);
  if (cl < 0 || T.keep > 2 || T.L < 8) return 0;
  gt_threads(getenv("TH") ? atoi(getenv("TH")) : 1);
  double t0 = omp_get_wtime();
  int lo = !!getenv("LOW");
  Tb A(4096 >> lo, T.cnt[4], 0, Rc,
       [&](long i, u8 *o) {
         memcpy(o, T.lv[2] + 64 * i, 512);
         for (int j = 0; j < 16; j++)
           if (16 * i + j < T.cnt[2]) memcpy(o + 512 + 32 * j, z->key + 192 * (16 * i + j), 32);
           else memset(o + 512 + 32 * j, 255, 32);
         for (int h = 4; h < 8; h++)
           for (int j = 1; j < 4; j++) memcpy(o + 608 + 96 * h + 32 * j, T.lv[h] + 4 * (i >> 2 * h - 8 ^ j), 32);
       }),
      B((T.cnt[2] > 1 << 20 ? 16384 : 4096) >> lo, T.cnt[2], 1, Rc,
        [&](long i, u8 *o) { memcpy(o, z->key + 192 * i, 32 + 96 * std::min(16L, T.cnt[0] - 16 * i)); });
  t0 = omp_get_wtime() - t0;
  // client: reads P, n, the clear part, offers and replies
  int C = 8;
  while (C < n) C *= 2;
  vector<u64> g(4 * C), pd(C);
  fresh(&pd[0], 8 * C);
  vector<int> sl(C);
  vector<long> p(C), q(C);
  fresh(&g[0], 32 * C);
  for (int i = 0; i < C; i++) {
    int j = g[4 * i] % (i + 1);
    sl[i] = sl[j];
    sl[j] = i;
  }
  for (int i = 0; i < C; i++) {
    if (sl[i] < n) memcpy(&g[4 * i], w + 4 * sl[i], 32);
    p[i] = seg_blk(&g[4 * i]);
  }
  A.ask(p);
  vector<Row> r(C);
  vector<int> ok(C);
  vector<u64> nd(4 * C);
  int fa = 0, ca = 0, acc = 0;
  for (int d = 1; d >= 0; d--)
    for (int i = 0; i < C; i++) {
      u64 x[256], c[4];
      A.get(i, p[i], x, d || lie);
      int j = 0;
      while (j < 15 && lt4(x + 68 + 4 * j, &g[4 * i])) j++;
      Row &e = r[i];
      memset(e.nd[3], 0, 128);
      for (int k = 0; k < 4; k++)
        if (4 * p[i] + k < T.cnt[3]) hs(z->P, posn(3), x + 16 * k, 16, e.nd[3] + 4 * k, 4);
      memcpy(e.nd[2], x + j / 4 * 16, 128);
      for (int h = 4; hs(z->P, posn(h), e.nd[h - 1], 16, c, 4), h < 8; h++)
        for (int k = 0; k < 4; k++) memcpy(e.nd[h] + 4 * (p[i] >> 2 * h - 8 & 3 ^ k), k ? x + 76 + 12 * h + 4 * k : c, 32);
      ok[i] = !memcmp(c, T.lv[8] + 4 * (p[i] >> 8), 32) && 16 * p[i] + j < T.cnt[2];
      if (d) {
        ca += !ok[i];
        fa += ok[i] && memcmp(x, T.lv[2] + 64 * p[i], 512);
      }
      q[i] = ok[i] ? 16 * p[i] + j : pd[i] % T.cnt[2];
      memcpy(&nd[4 * i], x + 4 * j, 32);
    }
  B.ask(q);
  for (int d = 1; d >= 0; d--)
    for (int i = 0; i < C; i++) {
      u64 x[512] = {};
      static Buf t;
      B.get(i, q[i], x, d);
      long m = std::min(16L, T.cnt[0] - 16 * q[i]), j = 0;
      while (j < 3 * m - 1 && lt4(x + 4 * j + 4, &g[4 * i])) j++;
      u64 a = 16 * q[i] + j / 3;
      T.sub(16 * q[i], m, 2, x, t, a, r[i].nd);
      int k = ok[i] && !memcmp(t[0], &nd[4 * i], 32) && lt4(x, &g[4 * i]) && !lt4(x + 12 * m, &g[4 * i]);
      if (d) {
        ca += !k;
        fa += k && memcmp(x, z->key + 192 * q[i], 32 + 96 * m);
        continue;
      }
      acc += k;
      if (!k || sl[i] >= n) continue;
      u64 *o = out + 300 * sl[i];
      o[0] = a;
      memcpy(o + 1, x + j / 3 * 12, 128);
      for (int h = 0; h < T.L; h++)
        for (int u = 1; u < 4; u++)
          memcpy(o + 13 + 12 * h + 4 * u, h < 8 ? r[i].nd[h] + 4 * (a >> 2 * h & 3 ^ u) : T.lv[h] + 4 * (a >> 2 * h ^ u), 32);
    } // heights >= 8 follow from the clear nodes
  by[0] = C * (gt_up(A.R, A.nb) + gt_up(B.R, B.nb));
  by[1] = 2 * (C * gt_down() + gt_shared()) + cl;
  printf(
      "  default reads: %d needs, %d slots, 2 trips (%d x %ld, %d x %ld records); up %ld, down %ld (clear %ld) KB; client %.0f ms, server %.0f + %.0f ms (this wallet alone), preprocess %.0f s; rows %d/%d; damaged replies caught %d/%d, false data accepted %d\n",
      n, C, A.nb, A.R, B.nb, B.R, by[0] / 1000, by[1] / 1000, cl / 1000, 1e3 * (A.tq + B.tq), 1e3 * A.ta, 1e3 * B.ta, t0, acc, C, ca, 2 * C,
      fa);
  gt_free(A.t, A.nb);
  gt_free(B.t, B.nb);
  return acc == C && !fa && !A.missing && !B.missing;
}
