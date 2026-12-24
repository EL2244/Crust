// wallet.h: a wallet that streams all bodies builds each closed file itself (one-word rule, lag L). Files in dir: r<w> sorted runs, l<w>
// log, p<w> rows not yet tested, k<w> rows kept
#pragma once
#include "tree.h"
#include <functional>
#include <string>
#include <unistd.h>
#include <fcntl.h>
#include <dirent.h>
#include <time.h>
#ifndef MU
#define MU 0 // mutant number
#endif
#define M_(i, a, b) (MU == i ? (b) : (a))
typedef Key<4> Kk;
static bool eq(const void *a, const void *b) { return !memcmp(a, b, 32); }
static const Kk ONE = {~0ull, ~0ull, ~0ull, ~0ull};
struct Hd {
  u64 h, n, z[2], prev[4], body[4], hist[4];
};
struct Act {
  u64 x;
  Kk g[2];
}; // toy header (TurboSHAKE, kinds 60-62; 63 checks a log entry); an action: index and pair
static const u64 Z4[4] = {};
static void hid(const Hd &d, u64 *o) { hs(Z4, position(60), &d.h, 16, o, 4); }
static void bid(const Act *a, long n, u64 *o) {
  u64 t[4 * KW + 16], y[16 * KW];
  memset(o, 0, 32);
  for (long i = 0; i < 9 * n; i += 16 * KW) {
    long m = std::min(16L * KW, 9 * n - i);
    memset(y, 0, sizeof y);
    memcpy(y, &a->x + i, 8 * m);
    hw<16, 4>(Z4, position(61), y, 16, t);
    for (int j = 0; 16 * j < m; j += 4) {
      u64 k[4], u[16] = {};
      memcpy(k, o, 32);
      memcpy(u, t + 4 * j, 32 * std::min(4, KW - j));
      hs(k, position(62), u, 16, o, 4);
    }
  }
}
struct En {
  u64 h, off, id[4], hist[4], ck;
  u64 sum() const {
    u64 o;
    hs(Z4, position(63), &h, 10, &o, 1);
    return o;
  }
}; // all blocks <= h are in the first off words
struct Fh {
  En base;
  u64 w, D, n, m, R[16], prev[4], c[4];
};
enum { SL = 6 + 16 + 12 * 19 }; // slot: word, verdict (0 listed, 1 + u, -1 none), a, leaf, siblings
struct Tr {
  const u64 *P;
  vector<u64> &s;
  vector<int> o;
  long hc = 0, n = 0, m = 1, na = 0, c[24] = {}, q[24] = {};
  u64 z[4 * 3073 + 256] = {}, t[6][4096 + 256], f[24][16] = {}; // streamed tree; o = slots in word order
  u64 *sl(long i) { return &s[SL * o[i]]; }
  void sib(u64 *r, int h, const u64 *g) {
    for (int j = 1; j < 4; j++) memcpy(r + 18 + 12 * h + 4 * j, g + 4 * ((r[5] >> 2 * h & 3) ^ M_(1, j, 4 - j)), 32);
  }
  void fl(int h) {
    for (; q[h] < na && M_(2, sl(q[h])[5] >> 2 * h + 2 == c[h + 1], 1); q[h]++) sib(sl(q[h]), h, f[h]);
    u64 y[4];
    hs(P, posn(1), f[h], 16, y, 4);
    hc++;
    if (MU != 3) memset(f[h], 0, 128);
    up(h + 1, y);
  }
  void up(int h, const u64 *d) {
    if (c[h] && c[h] % 4 == 0) fl(h);
    memcpy(f[h] + 4 * (c[h]++ & 3), d, 32);
  }
  void run(long nl, int e, int last) {
    TC T = {P, 0, 0, 12};
    long a0 = c[5] << 10;
    for (int h = 0; h <= e; h++, nl = nl + 3 >> 2) {
      T.hash(h, nl, h ? t[h - 1] : z, t[h]);
      hc += nl;
      if (MU != 4) memset(t[h] + 4 * nl, 0, 1024);
    }
    if (e == 5) up(5, t[5]);
    for (; na < o.size() && (last || M_(5, !lt4(z + 4 * m - 4, sl(na)), lt4(sl(na), z + 4 * m - 4))); na++) {
      u64 *r = sl(na);
      long a = 0, b = m;
      while (b - a > 1) {
        long k = a + b >> 1;
        if (M_(6, lt4(z + 4 * k, r), !lt4(r, z + 4 * k))) a = k;
        else b = k;
      }
      r[4] = MU != 7 && (eq(r, Z4) || eq(r, &ONE)) ? -1 : M_(8, eq(r, z + 4 * a + 4), 0) ? 0 : 1 + a % 3;
      a /= 3;
      r[5] = a0 + a;
      memcpy(r + 6, z + 12 * a, 128);
      for (int h = 0; h < e; h++) sib(r, h, t[h] + 16 * (a >> 2 * h + 2));
    }
  }
  void put(const Kk &g) {
    if (MU != 9 && M_(10, n, 1) && eq(&g, z + 4 * m - 4)) return;
    n++;
    memcpy(z + 4 * m++, &g, 32);
    if (m == 3073) run(1024, 5, 0), memcpy(z, &g, 32), m = 1;
  }
  int end(u64 *R) {
    memset(z + 4 * m, M_(11, 255, 0), 128);
    int D = dep(M_(12, n / 3 + 1, (n + 2) / 3));
    run((m - 1) / 3 + 1, std::min(5, D - 1), 1);
    for (int h = 5; h < D - 1; h++) fl(h);
    memcpy(R, D > 5 ? f[D - 1] : t[D - 1], 128);
    return D;
  }
};
struct Own {
  std::string dir;
  u64 P[4], E = 4096, L = 512, RB = 1 << 18, BB = 64;
  int bind = 1, sy = 1;
  std::function<vector<Kk>(u64)> words;
  std::function<int(u64, const u64 *)>
      on; // words(w): nf_w of every note born <= w and not listed in a kept file below w; on(h, id): is that header on the best chain
  long die = -1, ops = 0, wr = 0, rd = 0, hc = 0, held = 0, acts = 0, drops = 0;
  double tcut = 0;
  u64 w;
  vector<En> lg;
  En cur;
  vector<Kk> p, q;
  long m = 0;
  int fr = -1, fl_ = -1;
  std::string nm(char c, u64 x) { return dir + "/" + c + std::to_string(x); }
  int has(char c, u64 x) { return !access(nm(c, x).c_str(), 0); }
  int op() { return ++ops == die; }
  void wrt(int f, const void *b, long n, long at) {
    if (op()) pwrite(f, b, n * (1 + die % 4 * 2) / 8, at), _exit(9);
    if (pwrite(f, b, n, at) != n) abort();
    wr += n;
    if (sy) fdatasync(f);
  }
  void ds() {
    if (sy) {
      int f = open(dir.c_str(), 0);
      fsync(f);
      close(f);
    }
  }
  void rm(char c, u64 x) {
    if (op()) _exit(9);
    unlink(nm(c, x).c_str());
    ds();
  }
  void mv(char a, char b, u64 x) {
    if (op()) _exit(9);
    rename(nm(a, x).c_str(), nm(b, x).c_str());
    ds();
  }
  void put(char c, u64 x, const void *b, long n) {
    char t = M_(13, 't', c);
    int f = open(nm(t, x).c_str(), O_RDWR | O_CREAT | O_TRUNC, 0600);
    wrt(f, b, n, 0);
    close(f);
    mv(t, c, x);
  }
  vector<u64> get(char c, u64 x) {
    int f = open(nm(c, x).c_str(), 0);
    vector<u64> v(f < 0 ? 0 : lseek(f, 0, 2) / 8);
    pread(f, v.data(), 8 * v.size(), 0);
    close(f);
    return v;
  }
  vector<En> log(u64 x) {
    auto v = get('l', x);
    v.resize(v.size() + M_(14, 0, 10));
    vector<En> e;
    for (long i = 0; 11 * i + 11 <= v.size() && M_(14, ((En *)&v[11 * i])->ck == ((En *)&v[11 * i])->sum(), 1); i++)
      e.push_back(*(En *)&v[11 * i]);
    return e;
  }
  void birth(u64 x, const u64 *id) {
    En e = {x * E - 1};
    memcpy(e.id, id, 32);
    e.ck = e.sum();
    put('l', x, &e, 88);
  } // id of block xE - 1
  void release() {
    close(fr);
    close(fl_);
    fr = fl_ = -1;
  }
  ~Own() { release(); }
  // start, resume and reorg are one call; returns the next height wanted, or -1: begin again with birth()
  long load() {
    release();
    p.resize(RB);
    q.resize(RB);
    m = 0;
    long x = -1;
    DIR *d = opendir(dir.c_str());
    while (auto e = readdir(d))
      if (*e->d_name == 'l') x = std::max(x, atol(e->d_name + 1));
    closedir(d);
    if (x < 0) return -1;
    for (w = x;; w--) {
      if (MU != 15) rm('p', w);
      if (MU != 16) rm('k', w);
      rm('r', w + 1);
      for (lg = log(w); lg.size() && !on(lg.back().h, lg.back().id);) lg.pop_back();
      if (lg.size()) break;
      int l = w && has('l', w - 1), k = w && has('k', w - 1);
      if (!l && k) put('l', w - 1, &get('k', w - 1)[0], 88);
      rm('l', w);
      if (!l && !k) return rm('r', w), -1;
    }
    cur = lg.back();
    fr = open(nm('r', w).c_str(), O_RDWR | O_CREAT, 0600);
    fl_ = open(nm('l', w).c_str(), O_RDWR);
    if (op()) _exit(9);
    if (MU != 17) ftruncate(fl_, 88 * lg.size());
    if (sy) fsync(fl_);
    if (op()) _exit(9);
    ftruncate(fr, 32 * cur.off);
    if (w && has('k', w - 1)) rm('l', w - 1), rm('r', w - 1);
    if (w && has('l', w - 1) && !has('p', w - 1)) merge(w - 1);
    return step();
  }
  long step() {
    if (cur.h + 1 == (w + 1) * E) {
      flush();
      En e = cur;
      e.off = 0;
      e.ck = e.sum();
      put('l', w + 1, &e, 88);
      return load();
    }
    if (w && cur.h + 1 > w * E + M_(18, L, 0) && has('p', w - 1)) return turn();
    return cur.h + 1;
  }
  void flush() {
    if (cur.h == lg.back().h) return;
    u64 o = 0;
    for (long j = 0; j < m; j++) o |= p[j].a[3] ^ p[0].a[3];
    if (m < 4096) std::sort(&p[0], &p[m]), p.swap(q);
    else srt(&p[0], &q[0], m, std::min(36, __builtin_clzll(o | 1)));
    u64 at = cur.off;
    cur.off += m;
    cur.ck = cur.sum();
    if (MU == 19) wrt(fl_, &cur, 88, 88 * lg.size());
    wrt(fr, &q[0], 32 * m, 32 * at);
    wrt(fl_, &cur, 88, 88 * lg.size());
    lg.push_back(cur);
    m = 0;
  } // call at the end of a session
  // next height wanted (a smaller one after a drop); -2: block refused
  long block(const Hd &d, const Act *a, long n) {
    u64 y[4];
    if (d.h != cur.h + 1 || M_(20, !eq(d.prev, cur.id), 0) || n > RB || bind && (n != d.n || (bid(a, n, y), M_(21, !eq(y, d.body), 0))))
      return -2;
    for (long i = 0; i < n; i++)
      if (w - a[i].x > 1) return -2;
    if (m + n > RB || d.h - lg.back().h > BB) flush();
    for (long i = 0; i < n; i++) p[m++] = a[i].g[M_(22, w - a[i].x, 0)];
    cur.h = d.h;
    hid(d, cur.id);
    memcpy(cur.hist, d.hist, 32);
    return step();
  }
  void merge(u64 x) {
    double t0 = cpu();
    auto e = log(x);
    int f = open(nm('r', x).c_str(), 0);
    long k = e.size() - 1, n = e[k].off, K = 1;
    while (K < k) K *= 2;
    if (RB < 2 * K) p.resize(2 * K);
    long B = p.size() / K;
    auto &b = p;
    vector<long> at(K), en(K), u(K), v(K);
    vector<int> T(K), W(2 * K);
    for (int r = 0; r < k; r++) at[r] = e[r].off, en[r] = e[r + 1].off;
    auto ld = [&](int r) {
      long c = std::min(B, en[r] - at[r]);
      u[r] = B * r;
      v[r] = u[r] + c;
      if (c) rd += pread(f, &b[u[r]], 32 * c, 32 * at[r]);
      else b[u[r]] = ONE;
      at[r] += c;
    };
    for (int r = 0; r < K; r++) ld(r), W[K + r] = r;
    for (int i = K - 1; i; i--) {
      int y = W[2 * i], z = W[2 * i + 1];
      if (b[u[z]] < b[u[y]]) std::swap(y, z);
      W[i] = y;
      T[i] = z;
    }
    auto g = words(M_(23, x, x + 1));
    long c = 8;
    while (c < g.size()) c *= 2;
    if (MU == 24) c = g.size();
    for (u64 i = g.size(); i < c; i++) {
      Kk y;
      if (getentropy(&y, 32)) abort();
      g.push_back(y);
    }
    vector<u64> s(SL * c + 64);
    Tr *F = new Tr{P, s};
    for (int i = 0; i < c; i++) memcpy(&s[SL * i], &g[i], 32), F->o.push_back(i);
    std::sort(F->o.begin(), F->o.end(), [&](int i, int j) { return g[i] < g[j]; });
    int y = W[1];
    for (long i = 0; i < n; i++) {
      Kk &t = b[u[y]];
      F->put(t);
      if (!~t.a[3] && MU != 25 && eq(&t, &ONE)) break;
      if (++u[y] == v[y]) ld(y);
      for (int j = K + y >> 1; j; j >>= 1) {
        int z = T[j];
        u64 c = b[u[z]].a[3], d = b[u[y]].a[3];
        bool l = c < d || c == d && MU != 26 && b[u[z]] < b[u[y]];
        T[j] = l ? y : z;
        y = l ? z : y;
      }
    }
    close(f);
    Fh h = {e[0], x};
    h.D = F->end(h.R);
    h.n = F->n;
    h.m = c;
    memcpy(h.prev, e[M_(27, k, 0)].hist, 32);
    recd(h.prev, h.R, x, x, h.c);
    hc += F->hc + 1;
    delete F;
    long z = 10 + 12 * h.D, o = sizeof h / 8;
    for (int i = 0; i < c; i++) memmove(&s[z * i], &s[SL * i], 8 * z);
    memmove(&s[o], &s[0], 8 * z * c);
    memcpy(&s[0], &h, sizeof h);
    put(M_(28, 'p', 'k'), x, &s[0], 8 * (o + z * c));
    tcut += cpu() - t0;
  }
  long turn() {
    flush();
    auto v = get('p', w - 1);
    Fh &h = *(Fh *)&v[0];
    held = std::max<long>(held, 32 * (cur.off + log(w - 1).back().off) + 8 * v.size());
    if (M_(29, eq(h.c, cur.hist), 1)) {
      mv('p', 'k', w - 1);
      acts++;
      rm('l', w - 1);
      if (MU != 30) rm('r', w - 1);
      return cur.h + 1;
    }
    drops++;
    if (MU != 31) put('l', w - 1, &h.base, 88);
    rm('l', w);
    return load();
  }
  static double cpu() {
    timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return t.tv_sec + t.tv_nsec / 1e9;
  }
};
