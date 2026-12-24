// wallet_test t dir : tests against the archive server (server.cpp).  wallet_test m dir n notes bind [log2 run words, blocks a run, top
// bits ground to 0]; VER=1 compares with the archive, COLD=1 drops the page cache before the cut : one epoch timed
// Both modes work in a fresh subdirectory of dir, which must exist, and touch nothing else there.
#include <filesystem>
#include "wallet.h"
#include <sys/resource.h>
#include <sys/wait.h>
#include <map>
extern "C" {
void *fl_build(u64, long, const u64 *, long, int);
int fl_rec(void *, u64 *), fl_row(void *, const u64 *, u64 *), fl_check(int, const u64 *, const u64 *, const u64 *, u64 *);
void fl_link(u64, u64, const u64 *, const u64 *, u64 *);
}
static u64 sm(u64 x) {
  x *= 0x9e3779b97f4a7c15;
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9;
  x ^= x >> 27;
  x *= 0x94d049bb133111eb;
  return x ^ x >> 31;
}
static u64 rs = 1;
static u64 rn() { return sm(rs++); }
static Kk rk(int sk = 0) { return {rn(), rn(), sk > 63 ? rn() & 1 : rn(), sk > 63 ? 0 : rn() >> sk}; }
static std::string D;
static long bad, nrow, nmem, nfile;
#define CK(c)                                                                                                                              \
  if (!(c)) {                                                                                                                              \
    if (bad++ < 5) printf("FAIL line %d\n", __LINE__);                                                                                     \
    if (MU) exit(1);                                                                                                                       \
  }
struct Ch {
  u64 E, L;
  vector<Hd> h;
  vector<vector<Act>> b;
  vector<Kk> id, c;
  vector<EpochFile *> f; // honest node: files by the archive's code
  void add(vector<Act> a) {
    u64 t = h.size();
    if (t && t % E == 0) {
      u64 w = t / E - 1, R[16];
      vector<Kk> s(1);
      for (u64 i = t - E; i < t; i++)
        for (auto &x : b[i]) s.push_back(x.g[w - x.x]);
      f.push_back((EpochFile *)fl_build(w, 0, s[0].a + 4, s.size() - 1, 1));
      Kk o;
      fl_rec(f[w], R);
      fl_link(w, w, w ? c[w - 1].a : Z4, R, o.a);
      c.push_back(o);
    }
    Hd d = {t, a.size(), {rn()}};
    if (t) memcpy(d.prev, &id[t - 1], 32);
    bid(a.data(), a.size(), d.body);
    if (t >= E + L) memcpy(d.hist, &c[(t - L) / E - 1], 32);
    h.push_back(d);
    b.push_back(a);
    id.push_back({});
    hid(d, id[t].a);
  }
  void ep(vector<Kk> s, long upto = -1) {
    u64 w = h.size() / E;
    for (long r = (w + 1) * E - h.size(); r && h.size() != upto; r--) {
      vector<Act> a;
      for (long k = r == 1 ? s.size() : rn() % (2 * s.size() / r + 1); k-- && s.size(); s.pop_back()) {
        int j = w && rn() & 1;
        Act x = {w - j, {rk(), rk()}};
        x.g[j] = s.back();
        a.push_back(x);
      }
      add(a);
    }
  }
  void cut(u64 t) {
    h.resize(t);
    b.resize(t);
    id.resize(t);
    f.resize(t ? (t - 1) / E : 0);
    c.resize(f.size());
  }
};
typedef std::map<u64, vector<Kk>> Wm;
static void ini(Own &o, Ch &c, Wm &g, u64 RB, u64 BB) {
  o.dir = D;
  for (int i = 0; i < 4; i++) o.P[i] = i + 1;
  o.E = c.E;
  o.L = c.L;
  o.RB = RB;
  o.BB = BB;
  o.sy = 0;
  o.words = [&](u64 w) { return g[w]; };
  o.on = [&](u64 h, const u64 *i) { return !~h || h < c.h.size() && eq(i, &c.id[h]); };
}
static void wipe() { std::filesystem::remove_all(D), std::filesystem::create_directory(D); } // D is the test's own subdirectory
static long go(Own &o, Ch &c, u64 b, long lim = 1e9) {
  long t = o.load(), k = 0;
  if (t == -1) o.birth(b, b ? c.id[b * c.E - 1].a : Z4), t = o.load();
  while (t >= 0 && t < c.h.size() && k++ < lim && k < 9999) t = o.block(c.h[t], c.b[t].data(), c.b[t].size());
  o.flush();
  return t < 0 || k >= 9999 ? -1 : k;
}
static void cmp(Own &o, Ch &c, Wm &g, u64 b) {
  u64 x = c.h.size() > c.L ? (c.h.size() - 1 - c.L) / c.E : 0;
  for (u64 w = b; w < x + 3; w++) {
    if (w >= x) {
      CK(!o.has('k', w) || w < c.h.size() / c.E);
      continue;
    }
    CK(o.has('k', w) && !o.has('r', w) && !o.has('l', w) && !o.has('p', w));
    auto v = o.get('k', w);
    if (v.size() < sizeof(Fh) / 8) {
      CK(0);
      return;
    }
    Fh &h = *(Fh *)&v[0];
    EpochFile *z = c.f[w];
    CK(h.D == z->D && h.n == z->n && !memcmp(h.R, z->R, 128) && eq(h.c, &c.c[w]) && h.m >= 8 && !(h.m & h.m - 1) &&
       h.m >= g[w].size() && v.size() == sizeof h / 8 + h.m * (10 + 12 * h.D));
    if (h.D != z->D || v.size() < sizeof h / 8 + g[w].size() * (10 + 12 * h.D)) return;
    nfile++;
    for (int i = 0; i < g[w].size(); i++) {
      u64 *r = &v[sizeof h / 8 + i * (10 + 12 * h.D)], y[300], nd[400];
      int k = fl_row(z, g[w][i].a, y);
      CK(eq(r, &g[w][i]) && k == 5 + 12 * h.D && !memcmp(y, r + 5, 8 * k));
      int u = eq(r, Z4) || eq(r, &ONE) ? -1 : fl_check(h.D, h.R, r, r + 5, nd);
      CK(u == (int)r[4]);
      nrow++;
      nmem += !u;
    }
  }
}
static vector<Kk> mk(long n, int md) {
  vector<Kk> s;
  for (long i = 0; i < n; i++) s.push_back(rk(md & 8 ? 64 : md & 16 ? 40 : 0));
  if (md & 1)
    for (long i = 0; i < n / 3; i++) s.push_back(s[rn() % n]);
  if (md & 2) s.insert(s.begin() + rn() % (n + 1), 2, Kk{});
  if (md & 4)
    for (int i = 0; i < 3; i++) s.insert(s.begin() + rn() % (n + 1), ONE);
  return s;
}
static vector<Kk> mine(vector<Kk> s) {
  std::sort(s.begin(), s.end());
  s.erase(std::unique(s.begin(), s.end(), [](auto &a, auto &b) { return !(a < b); }), s.end());
  vector<Kk> g = {Kk{}, ONE, Kk{1}, {~1ull, ~0ull, ~0ull, ~0ull}, rk(), rk(), rk(64), rk(40)};
  long n = s.size();
  auto ad = [&](long i) {
    if (i >= 0 && i < n)
      for (int d : {0, 1, -1, 0}) {
        Kk y = s[i];
        y.a[0] += d;
        g.push_back(y);
      }
  };
  for (long i : {0L, 1L, 2L, n - 1, n - 2, n - 3}) ad(i);
  for (long i = 3072; i <= n + 2; i += 3072 * (1 + rn() % 4))
    for (int d = -3; d < 2; d++) ad(i + d);
  for (int i = 0; i < 9 && n; i++) ad(rn() % n);
  for (long i = g.size(); --i;) std::swap(g[i], g[rn() % (i + 1)]);
  return g;
}
int main(int c_, char **a) {
  if (c_ < 3 || strcmp(a[1], "t") && strcmp(a[1], "m") ||
      *a[1] == 'm' && (c_ < 6 || !(atof(a[3]) >= 0) || atol(a[4]) < 0 || c_ > 6 && (u32)atoi(a[6]) > 30 || c_ > 8 && (u32)atoi(a[8]) > 64))
    return fputs("usage: wallet_test t dir | wallet_test m dir n notes bind [log2 run words, blocks a run, top bits]\n", stderr), 2;
  omp_set_num_threads(1);
  D = std::string(a[2]) + "/wallet-XXXXXX";
  if (!mkdtemp(&D[0])) return perror(a[2]), 2;
  setbuf(stdout, 0);
  if (*a[1] == 'm') {
    long n = atof(a[3]), m = atol(a[4]), E = 4096, L = 512;
    wipe();
    Own o{D, {1, 2, 3, 4}};
    o.bind = atoi(a[5]);
    if (c_ > 6) o.RB = 1 << atoi(a[6]);
    if (c_ > 7) o.BB = atoi(a[7]);
    int sk = c_ > 8 ? atoi(a[8]) : 0;
    o.words = [&](u64 w) {
      vector<Kk> g(m);
      for (u64 i = 0; i < m; i++) {
        u64 k[4] = {i};
        nullifier(k, w, g[i].a);
        if (i % 9 == 8)
          for (int j = 0; j < 4; j++) g[i].a[j] = sm((w << 40) + 4 * i + j + 1);
      }
      return g;
    };
    o.on = [](u64, const u64 *) { return 1; };
    o.birth(1, Z4);
    long t = o.load(), w0;
    double tf = 0;
    vector<Act> b(n / E + 1);
    Hd d = {};
    int ver = !!getenv("VER");
    for (; t <= 2 * E + L;) {
      long k = (t % E + 1) * n / E - t % E * n / E;
      for (long i = 0; i < k; i++) {
        b[i] = {t / E - (i & 1), {rk(sk), rk(sk)}};
        if (ver)
          for (int j = 0; j < 4; j++) b[i].g[i & 1].a[j] = sm((t / E << 40) + 4 * (t % E * n / E + i) + j + 1);
      }
      d.h = t;
      d.n = k;
      if (o.bind) bid(&b[0], k, d.body);
      if (t == 2 * E + L) memcpy(d.hist, ((Fh *)&o.get('p', 1)[0])->c, 32);
      if (t == 2 * E - 1 && getenv("COLD")) o.flush(), posix_fadvise(o.fr, 0, 0, POSIX_FADV_DONTNEED);
      double q = Own::cpu();
      long u = o.block(d, &b[0], k);
      if (t < 2 * E) tf += Own::cpu() - q, w0 = o.wr;
      if (u != t + 1) return puts("stop"), 1;
      t = u;
      hid(d, d.prev);
    }
    rusage u;
    getrusage(0, &u);
    auto v = o.get('k', 1);
    printf(
        "lanes %d n %.3g notes %ld bind %d run 2^%d: flight %.2f core-s, cut %.2f core-s, wallet memory %ld MB (generator %.1f), written %.1f MB, read %.1f, held %.1f, kept %.1f KB, hashes %ld, D %lu, R %016lx\n",
        KW, (double)n, m, o.bind, __builtin_ctz(o.RB), tf - o.tcut, o.tcut, u.ru_maxrss >> 10, b.size() * 72e-6, w0 / 1e6,
        o.rd / 1e6, o.held / 1e6, v.size() * 8e-3, o.hc, ((Fh *)&v[0])->D, ((Fh *)&v[0])->R[0]);
    if (ver) {
      Ch c = {E, L};
      c.h.resize(2 * E + L + 1);
      c.f = {0, (EpochFile *)fl_build(1, n, 0, 0, omp_get_num_procs())};
      c.c.resize(2);
      fl_link(1, 1, Z4, c.f[1]->R, c.c[1].a);
      Wm g;
      g[1] = o.words(1);
      cmp(o, c, g, 1);
      printf("against the archive: %ld rows (%ld listed), failures %ld\n", nrow, nmem, bad);
    }
    wipe();
    return !!bad;
  }
  alarm(MU ? 600 : 3600);
  {
    Ch c = {64, 8};
    c.ep({});
    auto s = mk(50000, 1);
    c.ep(s);
    c.ep(mk(900, 0));
    long z[4] = {}, k = 0;
    for (int v = 0; v < 6; v++) {
      Wm g;
      for (int i = 0; i < (v ? v + 3 : 0); i++) g[1].push_back(v == 1 ? s[i] : v == 2 ? Kk{(u64)i} : v == 3 ? ONE : rk());
      wipe();
      Own o;
      ini(o, c, g, 8192, 5);
      go(o, c, 1);
      cmp(o, c, g, 1);
      long y[4] = {o.ops, o.wr, o.rd, o.hc};
      if (v) { CK(!memcmp(y, z, 32)); }
      memcpy(z, y, 32);
      k++;
    }
    printf("A same work, %ld wallets of 0-8 words: ops %ld, written %ld, read %ld, hashes %ld, failures %ld\n", k, z[0], z[1], z[2], z[3],
           bad);
  }
  {
    long r[2][7][3] = {};
    for (int it = 0; it < (MU ? 56 : 700); it++) {
      int bd = it & 1, l = it / 2 % 7;
      Ch c = {8, 3};
      Wm g;
      for (int w = 0; w < 4; w++) {
        auto s = mk(20 + rn() % (it % 5 ? 200 : 5000), 0);
        g[w] = mine(s);
        c.ep(s);
      }
      Ch f = c;
      u64 t;
      do t = 8 + rn() % 8;
      while (f.b[t].size() < 2);
      auto &b = f.b[t];
      long i = rn() % b.size();
      Act x = b[i];
      if (l == 0 || l == 2 || l == 4) b.erase(b.begin() + i);
      if (l == 1) b.push_back({1, {g[1][9].a[1] + 1 > 1 ? Kk{rn(), 1, 2, 3} : rk(), rk()}});
      if (l == 2) f.b[16 + rn() % 3].push_back({2, {x.g[1 - x.x], rk()}});
      if (l == 3) std::swap(b[i], b[(i + 1) % b.size()]);
      if (l == 4) f.b[8 + (t + 1 + rn() % 7) % 8].push_back(x);
      if (l == 5) b.push_back(x);
      if (l == 6) b[i].x ^= 1;
      wipe();
      Own o;
      ini(o, c, g, 8192, 3);
      o.bind = bd;
      o.birth(1, c.id[7].a);
      long u = o.load(), v = 0;
      while (u > v && u < 20) v = u, u = o.block(f.h[u], f.b[u].data(), f.b[u].size());
      int e = u == -2 ? 0 : u <= v ? 1 : 2;
      r[bd][l][e]++;
      CK(e == (bd ? 0 : l == 3 || l == 4 || l == 5 ? 2 : 1));
      CK(o.has('k', 1) == (e == 2) && o.acts == (e == 2));
      if (e == 1) { CK(u == 8 && v == 19 && !o.has('p', 1) && !o.has('l', 2) && !o.has('r', 2) && o.get('r', 1).empty()); }
      CK(go(o, c, 1) > 0);
      cmp(o, c, g, 1);
    }
    for (int b : {1, 0}) {
      printf("B lies, bodies %s (block refused/dropped at the turn/harmless):", b ? "bound" : "not bound");
      int l = 0;
      for (auto s : {"drop", "add", "other epoch", "reorder", "other block", "repeat", "other word"})
        printf(" %s %ld/%ld/%ld", s, r[b][l][0], r[b][l][1], r[b][l][2]), l++;
      puts("");
    }
    Ch c = {8, 3};
    Wm g;
    c.ep({});
    Ch f = c;
    f.cut(4);
    f.ep({});
    wipe();
    Own o;
    ini(o, c, g, 64, 3);
    go(o, c, 0, 5);
    CK(o.block(f.h[5], 0, 0) == -2 && o.block(c.h[6], 0, 0) == -2);
  }
  {
    long k = 0, re = 0;
    Ch c0 = {8, 3};
    Wm g;
    vector<vector<Kk>> S;
    for (int w = 0; w < 6; w++) S.push_back(mk(w == 2 ? 3300 : 40, w)), g[w] = mine(S[w]), c0.ep(S[w]);
    auto grow = [&](Ch &c, long t) {
      while (c.h.size() < t) {
        auto s = mk(30, 0);
        u64 w = c.h.size() / 8;
        s.push_back(g[w][rn() % g[w].size()]);
        c.ep(s, t);
      }
    };
    for (long tip = 9; tip < 40; tip++)
      for (long f = std::max(6L, tip - 20); f <= tip; f++) {
        Ch c = c0;
        c.cut(tip);
        wipe();
        Own o;
        ini(o, c, g, 4096, 2);
        o.BB = 1 + tip % 2;
        go(o, c, 1);
        o.BB = 2;
        cmp(o, c, g, 1);
        c.cut(f);
        grow(c, tip + 1);
        long n = go(o, c, 1);
        CK(n > 0);
        if (tip - f < 3) re = std::max(re, n - (tip + 1 - f));
        cmp(o, c, g, 1);
        grow(c, 45);
        CK(go(o, c, 1) > 0 && !o.drops);
        cmp(o, c, g, 1);
        k++;
      }
    printf("C reorgs %ld (E 8, L 3, depth 0-20); shallower than L: at most %ld extra blocks streamed (run = 2); failures %ld\n", k, re,
           bad);
    k = 0;
    for (int sc = 0; sc < 7; sc++) {
      long tip = sc ? 23 + sc : 8, f = sc < 2 ? tip : sc < 6 ? tip - 4 : 13;
      Ch c = c0, d = c0;
      c.cut(tip);
      d.cut(f);
      if (sc < 2) d = c0;
      else grow(d, 38);
      for (int back : {0, 1})
        for (long die = 1;; die++) {
          wipe();
          {
            Own o;
            ini(o, c, g, 4096, 2);
            if (sc == 1) {
              o.bind = 0;
              Ch e = c;
              int t = 16;
              while (e.b[t].empty()) t++;
              e.b[t].push_back({2, {rk(), rk()}});
              go(o, e, 1);
            } else if (sc) go(o, c, 1);
          }
          int st;
          for (int j = 0; j < 2; j++) {
            if (!fork()) {
              Own o;
              ini(o, d, g, 4096, 2);
              o.die = j ? 1 + sm(die) % 9 : die;
              go(o, d, 1);
              _exit(sc != 1 && o.drops);
            }
            int s;
            wait(&s);
            CK(WIFEXITED(s) && s != 256);
            if (!j) st = s;
          }
          Ch &e = back ? c0 : d;
          Own o;
          ini(o, e, g, 4096, 2);
          CK(go(o, e, 1) >= 0 && (sc == 1 || !o.drops));
          cmp(o, e, g, 1);
          k++;
          if (!st) break;
        }
    }
    printf(
        "D kills %ld (before every write, rename, unlink, truncate; writes torn; killed twice; plain, after a lie, in reorgs, chain flips back); failures %ld\n",
        k, bad);
  }
  printf("A-D: files %ld rows %ld compared\n", nfile, nrow);
  {
    nfile = nrow = nmem = 0;
    vector<long> N;
    for (long i = 0; i < 70; i++) N.push_back(i);
    for (long p = 64; p <= (MU ? 16384 : 262144); p *= 4)
      for (long k : {1, 2, 3})
        for (long d = -2; d < 3; d++)
          if (k * p < 3e5) N.push_back(3 * k * p + d);
    for (int i = 0; i < (MU ? 5 : 40); i++) N.push_back(rn() % (1 << rn() % 19));
    Ch c = {8, 3};
    Wm g;
    for (long n : N)
      for (int md : {0, (int)(rn() % 32)}) {
        auto s = mk(n, md);
        g[c.h.size() / 8] = mine(s);
        c.ep(s);
      }
    c.ep({});
    wipe();
    Own o;
    ini(o, c, g, 1 << 20, 2);
    CK(go(o, c, 0) > 0);
    cmp(o, c, g, 0);
    printf("E rows = archive: %ld files, %ld rows (%ld listed), failures %ld\n", nfile, nrow, nmem, bad);
  }
  return !!bad;
}
