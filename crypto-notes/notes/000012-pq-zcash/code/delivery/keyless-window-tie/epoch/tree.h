// A synthetic epoch: its sorted words, its tree, the rows of Files and the clear data
#pragma once
struct Epoch {
  EShape s;
  long n, sp, R;  // words; floor(n / 3); rows
  F *in;          // the inputs of all nodes
  F top[8];       // the values of nodes 0 to 3
  u64 key[4];
  bool live(long x) const { // node x lies within the tree
    if (!x) return 0;
    int b = 63 - __builtin_clzl(x), d = s.m0() - b;
    return !(d & 1) && x - (1L << b) <= sp >> d;
  }
  F *value(long x) { return x < 4 ? top + 2 * x : in + 2 * x; }
  void hash() {
    memset(top, 0, sizeof top);
    for (int d = 0; d <= s.m0(); d += 2) {
      long a = 1L << (s.m0() - d), e = (sp >> d) + 1;
#pragma omp parallel for schedule(static)
      FOR(g, (e + 7) / 8) {
        V v[25];
        u64 t[8][25];
        FOR(l, 8) absorb(t[l], key, in + 8 * (a + std::min(8 * g + l, e - 1)), (d ? 5ULL : 4ULL) << 48, 0x2B);
        FOR(i, 25) FOR(l, 8) ((u64 *)(v + i))[l] = t[l][i];
        kp8(v, 12);
        FOR(l, std::min(8L, e - 8 * g)) FOR(i, 4) ((u64 *)value(a + 8 * g + l))[i] = ((u64 *)(v + i))[l];
      }
    }
  }
  Epoch(const EShape &s_, long n_, const void *k, u64 seed) : s(s_), n(n_), sp(n_ / 3) {
    R = (sp >> s.c()) + 1;
    if (sp >> s.m0()) puts("the epoch does not fit"), exit(2);
    memcpy(key, k, 32);
    in = (F *)huge(16L << s.vars());
    F *lf = in + (8L << s.m0());
    u64 gap = ~0ULL / (n + 2);
#pragma omp parallel for schedule(static)
    FOR(a, 1L << s.m0()) FOR(e, 4) {
      long i = 3 * a + e; // z_i: the top limbs rise
      u64 *w = (u64 *)(lf + 8 * a + 2 * e);
      FOR(j, 4) {
        u64 z = (4 * i + j + seed * 0x100000001b3) * 0x9e3779b97f4a7c15; // SplitMix64
        z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9, z = (z ^ z >> 27) * 0x94d049bb133111eb, z ^= z >> 31;
        w[j] = !i ? 0 : i > n ? ~0ULL : j < 3 ? z : i * gap + z % gap;
      }
    }
    hash();
  }
  void row(long i, F *o) const {
    memset(o, 0, 16 * s.words);
    const F *lf = in + 8 * ((1L << s.m0()) + (i << s.c()));
    FOR(u, s.own()) { long c = std::min(u / 3, (1L << s.c()) - 1); memcpy(o + 2 * u, lf + 8 * c + 2 * (u - 3 * c), 32); }
    for (int l = 2; l < s.hc; l++) {
      long x = (1L << (s.m0() - 2 * l)) + (i << s.lgm >> 2 * (l - 2));
      FOR(j, s.sibs(l)) memcpy(o + 2 * (s.at(l) + j), in + 2 * ((x & -4) + s.child(l, x & 3, j)), 32);
    }
  }
  u32 prefix(long i) const { return ((u32 *)(in + 8 * ((1L << s.m0()) + (i << s.c())) + 1))[3]; }
  const F *cap() const { return in + (2L << (s.m0() - 2 * s.hc)); }
  long capsize() const { return (sp >> 2 * s.hc) + 1; }
};
// the wallet's side: from the cap up to the values of nodes 0 to 3, and the epoch record
static void climb(const EShape &s, long sp, const F *cap, const void *key, const void *prev, u64 epoch, F *top, F *record) {
  std::vector<F> x(2 * ((sp >> 2 * s.hc) + 8), F0);
  memcpy(&x[0], cap, 32 * ((sp >> 2 * s.hc) + 1));
  int lam = 0;
  while (sp >> 2 * (lam + 1)) lam++;
  if (lam < s.hc) puts("the tree is lower than the cap"), exit(2);
  for (int l = s.hc;; l++) {
    u64 a[25];
    if (l == lam) absorb(a, prev, &x[0], epoch | epoch << 24, 0x2C), kp(a, 12), memcpy(record, a, 32);
    if (s.m0() - 2 * l < 2) break;
    long e = (sp >> 2 * (l + 1)) + 1;
    FOR(i, e) absorb(a, key, &x[8 * i], 5ULL << 48, 0x2B), kp(a, 12), memcpy(&x[2 * i], a, 32);
    std::fill(&x[2 * e], &x[0] + x.size(), F0);
  }
  memset(top, 0, 128);
  memcpy(top + (2 << (s.m0() & 1)), &x[0], 32 << (s.m0() & 1));
}
// the wallet's test of row i against the cap; every byte is hashed or constant
static bool row_ok(const EShape &s, long sp, long i, const F *x, const F *cap, const void *key) {
  F d[64] = {};
  u64 a[25];
  long at = i << s.c(), m = 1L << s.c(), ok = 1;
  FOR(k, s.own()) if (3 * at + k > 3 * sp + 3 && DEL != 94) ok &= fu(x[2 * k] & x[2 * k + 1]) == ~(u128)0;
  auto node = [&](F *o, const F *in, int l, long j) {
    absorb(a, key, in, (l ? 5ULL : 4ULL) << 48, 0x2B), kp(a, 12);
    j <= sp >> 2 * l ? memcpy(o, a, 32) : memset(o, 0, 32);
  };
  FOR(l, 3) { FOR(j, m) node(d + 2 * j, l ? d + 8 * j : x + 6 * j, l, at + j); if (l < 2) at >>= 2, m >>= 2; }
  for (int l = 2; l < s.hc; l++, at >>= 2) {
    F q[8];
    memcpy(q + 2 * (at & 3), d, 32 * (4 - s.sibs(l)));
    FOR(j, s.sibs(l)) {
      int c = s.child(l, at & 3, j);
      memcpy(q + 2 * c, x + 2 * (s.at(l) + j), 32);
      if ((at & -4) + c > sp >> 2 * l) ok &= fz(q[2 * c] | q[2 * c + 1]);
    }
    node(d, q, l + 1, at >> 2);
  }
  for (int k = 2 * s.at(s.hc); k < s.words; k++) ok &= fz(x[k]) || DEL == 95;
  return ok && (!memcmp(d, cap + 2 * at, 32) || DEL == 93);
}
// The wallet's tests on R prefixes, the last row and the cap. Returns floor(size / 3) and the top, or -1.
// Tests 90 to 95 can be deleted.
static long clear_size(const EShape &s, long R, const F *last, const std::vector<F> &cap, const void *key, const void *prev, u64 epoch,
                       const void *record, F *top) {
  long n = (R - 1) * (s.own() - 1) - 1;
  FOR(k, s.own()) n += fu(last[2 * k] & last[2 * k + 1]) != ~(u128)0;
  long sp = n / 3;
  if (R < 1 || R > 1L << s.lgR || n < 0 || sp < 1L << 2 * s.hc || cap.size() != 2 * ((sp >> 2 * s.hc) + 1)) return -1;
  if (R != (sp >> s.c()) + 1 && DEL != 90 || sp < s.least && DEL != 91) return -1;
  F rec[2];
  climb(s, sp, &cap[0], key, prev, epoch, top, rec);
  if (memcmp(rec, record, 32) && DEL != 92) return -1;
  return row_ok(s, sp, R - 1, last, &cap[0], key) ? sp : -1;
}
static F prefix_value(const EShape &s, const u32 *p, long R, F th) { // rows past the end have the prefix 2^32 - 1
  F v = F0;
  for (long i = 1L << s.lgR; i--;) v = fm(v, th) ^ uf(i < R ? p[i] : ~0u);
  return v;
}
