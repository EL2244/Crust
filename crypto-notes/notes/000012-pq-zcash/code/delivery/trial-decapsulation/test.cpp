// Usage: OP T G N [NA ..], with T text words, G keys per account and NA accounts. OP is one of:
// h: compare with reference.h on N entries of each class; v: miss rate; s: time the scan; p: one run with phase marks;
// r: time the plain reader.
#include "marks.h"
static int ph_;
#define PHS(x)                                                                                                         \
  if (ph_) PH(x);
#include "reference.h"
#include <stdio.h>
#include <time.h>
#include <algorithm>
#include <unistd.h>
using namespace fs;
using std::vector;
static u64 s0 = 88172645463325252;
static u64 rn() {
  s0 ^= s0 << 13;
  s0 ^= s0 >> 7;
  s0 ^= s0 << 17;
  return s0 * 0x2545F4914F6CDD1D;
}
static W rw() { return {rn(), rn(), rn(), rn()}; }
extern "C" void g3(const u8 *, const u8 *, u8 *), jz(const u8 *, const u8 *, u8 *), raw(const u8 *, const u8 *, u8 *);
static double now() {
  timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
enum { NC = 23 };
static const char *nm[NC] = {"valid",
                             "junk",
                             "to another",
                             "sent",
                             "self, public",
                             "self, inner",
                             "u field +-1, tags right",
                             "v field +-1, tags right",
                             "u = 0, tags right",
                             "copied c, new words",
                             "copied entry, other body",
                             "wrong class",
                             "wrong format byte",
                             "place out of range",
                             "valid c, other key's inner K",
                             "box names another place",
                             "one word flipped",
                             "box names another j",
                             "all zero",
                             "all ones",
                             "small u, tags right",
                             "word 0 names another cm",
                             "sealed under J(z, c)"};
struct In {
  W p_[2 * 16], e[72], *pr;
  u32 n, o;
};
static int lg;
static int fmt = 1, g, t, na, nv;
static vector<Ref> R;
static void fld(u8 *c, int B, int i, int d) {
  u32 x;
  memcpy(&x, c + i * B / 8, 4);
  int s = i * B % 8;
  u32 m = (1 << B) - 1 << s;
  x = x & ~m | x + (d << s) & m;
  memcpy(c + i * B / 8, &x, 4);
}
static void mk(In &x, int c) {
  if (!lg) x.pr = x.p_, x.o = 0;
  for (int i = 0; i < 32; i++) x.pr[2 * x.o + i] = rw();
  for (auto &w : x.e) w = rw();
  u32 k = 1 + rn() % (lg ? 13 : 16);
  x.n = lg ? 16 * 43 - 3 : k;
  if (c == 1) return;
  if (c == 18 || c == 19) {
    memset(x.e, c == 18 ? 0 : 255, sizeof x.e);
    return;
  }
  Ref &me = R[rn() % (na * nv)], &ot = R[na * nv], &to = c == 2 || c == 3 ? ot : me, &fr = c > 2 && c < 6 ? me : ot;
  W j = N(rn(), rn() >> 8 | (u64)(fmt + (c == 5 ? 128 : c == 12)) << 56), tx[16], r = rw();
  for (auto &w : tx) w = rw();
  int i = to.scope(j);
  if (c == 11) i = (i + 1) % g;
  Adr a = to.adr(j, i);
  if (c == 5) memcpy(a.ek, &ot.ek[0], 1568);
  u64 v = rn(), p = x.o + rn() % k, q = x.o + rn() % k;
  W psi = x.pr[2 * p + 1];
  x.pr[2 * p] = fr.cm(a, tx, r, v, psi);
  W K = fr.entry(a, tx, r, v, psi, p, x.e);
  u8 *ct = (u8 *)(x.e + 6 + t), m[32], o[64];
  int re = 1;
  if (c == 6)
    fld(ct, 11, rn() % 1024, rn() & 1 ? 1 : -1);
  else if (c == 7)
    fld(ct + 1408, 5, rn() % 256, rn() & 1 ? 1 : -1);
  else if (c == 8 || c == 20) {
    memset(ct, 0, 1408);
    if (c == 20) fld(ct, 11, rn() % 1024, rn() % 200);
    raw((u8 *)&to.sd[2 * i], ct, m);
    g3(m, a.ek, o);
    memcpy(&K, o, 32);
  } else if (c == 14) {
    k = (i + 1) % g;
    do j.a[0]++;
    while (to.scope(j) != k);
    a = to.adr(j);
    x.pr[2 * p] = fr.cm(a, tx, r, v, psi);
    raw((u8 *)&to.sd[2 * k], ct, m);
    g3(m, a.ek, o);
    memcpy(&K, o, 32);
  } else if (c == 22)
    ct[rn() % 1568] ^= 1 << rn() % 8, jz((u8 *)&to.sd[2 * i + 1], ct, (u8 *)&K);
  else if (c == 9)
    K = rw();
  else if (c == 13)
    p = rn() & 1 ? x.n : p + (1ull << 32 + rn() % 32);
  else
    re = 0;
  if (re) fr.seal(a, tx, r, v, psi, p, K, x.e);
  if (c == 10) x.pr[2 * p + (rn() & 1)] = rw();
  if (c == 15) {
    x.e[5].a[3] ^= p ^ q;
    int z = rn() % 3;
    if (z) x.pr[2 * q] = x.pr[2 * p];
    if (z > 1) x.pr[2 * q + 1] = psi;
  }
  if (c == 16) x.e[rn() % (6 + t)].a[rn() % 4] ^= 1ull << rn() % 64;
  if (c == 21 && p != q) {
    W h = H(241, a.ek, 49), hc = H(246, ct, 49), k = H(247, {K, h, hc, N(5)}), d = x.pr[2 * q];
    x.e[0].a[2] ^= p ^ q;
    x.e[1] = r ^ H(247, {k, d, N(6)});
    x.e[3] = a.pk ^ H(247, {k, d, N(7)});
  }
  if (c == 17) {
    Adr b = a;
    b.j.a[0] ^= 1;
    W h = x.e[0];
    x.pr[2 * p] = fr.cm(b, tx, r, v, psi);
    fr.seal(b, tx, r, v, psi, p, K, x.e);
    x.e[0] = h;
  }
}
int main(int ac, char **av) {
  char op = *av[1];
  static Acct a;
  t = atoi(av[2]);
  g = atoi(av[3]);
  long n = atol(av[4]);
  na = ac > 5 ? atoi(av[5]) : 1;
  CHAIN = rw();
  vector<W> au, vr;
  nv = getenv("NV") ? atoi(getenv("NV")) : 1;
  for (int i = 0; i <= na * nv; i++) {
    au.push_back(rw());
    if (i % nv == 0) vr.push_back(rw());
    if (op == 'h' || op == 'v' || op == 'r') R.emplace_back(fmt, g, t, &au[i], vr[i / nv]);
  }
  double t0 = now();
  if (op == 'p') PH("open");
  if (!open(a, fmt, g, t, 1, CHAIN, na, &au[0], &vr[0], nv)) return puts("refused");
  t0 = now() - t0;
  if (op == 's' || op == 'p') {
    int np = ac > 6 ? atoi(av[6]) : 4;
    if (op == 'p') PH("make");
    vector<W> b(n * (55 + t) + 2 * np);
    for (auto &w : b) w = rw();
    vector<Ent> e(n);
    for (int i = 0; i < n; i++) e[i] = {(u8 *)&b[2 * np + i * (55 + t)], (u8 *)&b[0], (u32)np};
    vector<Row> r(2 * n);
    vector<double> T;
    ph_ = op == 'p';
    ncmp = nkec = nover = 0;
    for (int i = 0; i < (ph_ ? 1 : 201); i++) {
      double x = now();
      entries(a, &e[0], n, &r[0], &r[n]);
      T.push_back((now() - x) / n);
    }
    if (ph_) PH(0);
    std::sort(T.begin(), T.end());
    printf("variant %c text %d keys %d pairs %d: us an entry min %.2f median %.2f; open %.0f us, tables %ld B, work "
           "%ld B; BLAKE3 %ld Keccak %ld an entry, %.2f beside BLAKE3\n",
           ISA, t, a.G, np, T[0], T[T.size() / 2], t0, a.sz, sizeof(Wk), ncmp / n / T.size(), nkec / n / T.size(),
           (double)nover / n / T.size());
    return 0;
  }
  if (op == 'r') {
    vector<In> x(n);
    for (auto &y : x) mk(y, 1);
    Row y;
    vector<double> T;
    R[0].recv(x[0].pr, 4, x[0].e, 0, y);
    PH("ref");
    for (auto &z : x) {
      t0 = now();
      for (int j = 0; j < g; j++) R[0].recv(z.pr, 4, z.e, j, y);
      R[0].out(z.pr, 4, z.e, y);
      T.push_back(now() - t0);
    }
    PH(0);
    std::sort(T.begin(), T.end());
    return printf("reference reader: us an entry min %.0f median %.0f\n", T[0], T[n / 2]), 0;
  }
  if (op == 'v') {
    vector<In> x(4096);
    vector<Ent> e(4096);
    vector<Row> r(4096);
    int c = atoi(av[6]);
    long k = 0;
    for (long z = 0; z < n; z++) {
      for (int i = 0; i < 4096; i++) mk(x[i], c), e[i] = {(u8 *)x[i].e, (u8 *)x[i].pr, x[i].n};
      entries(a, &e[0], 4096, &r[0], 0);
      for (auto &y : r) k += !y.ok;
    }
    printf("toy %d keys %d class '%s': missed %ld of %ld", TOY, a.G, nm[c], k, 4096 * n);
    return puts(""), 0;
  }
  vector<In> x(n * NC);
  vector<Ent> e;
  vector<W> B(32 * (x.size() + 48));
  lg = !!getenv("LONG"); /* LONG: 43 entries share a body of 685 pairs */
  for (int i = 0; i < x.size(); i++) {
    x[i].pr = &B[i / 43 * 43 * 32];
    x[i].o = i % 43 * 16;
    mk(x[i], (i + i / NC) % NC); /* each class visits every lane */
    e.push_back({(u8 *)x[i].e, (u8 *)x[i].pr, x[i].n});
  }
  vector<Row> r(2 * x.size());
  entries(a, &e[0], e.size(), &r[0], &r[e.size()]);
  long C[NC][6] = {}, bad = 0;
  {
    Ent y = e[0];
    Row q;
    q.ok = 1;
    y.n = MAXN + 1;
    bad += entries(a, &y, 1, &q, 0) || q.ok;
  }
  u64 dg = 0;
  for (int i = 0; i < x.size(); i++) {
    long *c = C[(i + i / NC) % NC];
    Row y, z = {}, s;
    int k = 0;
    for (int j = 0; j < a.G * nv; j++)
      if (R[j / g].recv(x[i].pr, x[i].n, x[i].e, j % g, y))
        k++, z = y, z.key = j / g / nv * g + j % g, z.av = j / g % nv;
    s = {};
    for (int v = 0; v < na * nv; v++)
      if (R[v].out(x[i].pr, x[i].n, x[i].e, y) && (y.mine || v % nv == 0)) s = y, s.av = v % nv, s.key = v / nv;
    c[0] += k;
    c[1] += r[i].ok;
    c[2] += s.ok;
    c[3] += k > 1 || memcmp(&z, &r[i], 224 + 32 * t);
    c[5] += r[i].ok && memcmp(&z, &r[i], 224 + 32 * t);
    c[4] += !!memcmp(&s, &r[e.size() + i], 224 + 32 * t);
    for (int j = 0; j < 28 + 4 * t; j++)
      dg = (dg ^ ((u64 *)&r[i])[j] ^ 3 * ((u64 *)&r[e.size() + i])[j]) * 0x9E3779B97F4A7C15 + 1;
  }
  for (int c = 0; c < NC; c++) {
    if (ac > 6)
      printf("%-26s ref %ld fast %ld sent %ld differ %ld %ld, outside ref %ld\n", nm[c], C[c][0], C[c][1], C[c][2],
             C[c][3], C[c][4], C[c][5]);
    bad += C[c][4] + (c < NC - 1 ? C[c][3] : C[c][1] + n - C[c][0]);
  }
  printf("variant %c text %d keys %d: %ld entries, differ %ld (class J apart: ref %ld fast %ld), rows %016lx\n", ISA, t,
         a.G, x.size(), bad, C[NC - 1][0], C[NC - 1][1], dg);
}
