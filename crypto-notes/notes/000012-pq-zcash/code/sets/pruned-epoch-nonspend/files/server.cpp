// server.cpp: archive and row server (C face of tree.h)
#include "tree.h"
typedef EpochFile VF_; // the epoch tree behind the void * handles of the C interface
static u64 sm(u64 x) {
  x *= 0x9e3779b97f4a7c15;
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9;
  x ^= x >> 27;
  x *= 0x94d049bb133111eb;
  return x ^ x >> 31;
}
static u64 P[4] = {1, 2, 3, 4};
extern "C" {
void *fl_build(u64 w, long n, const u64 *s, long m, int thr) {
  VF_ *z = new VF_{{P[0], P[1], P[2], P[3]}, w};
  z->keep = n > 1e6 ? 2 : 0;
  omp_set_num_threads(thr);
  z->build(n + m, [&](long i, int k, u64 *b) {
    for (long j = 0; j < 4 * k; j++) b[j] = 4 * i + j < 4 * m ? s[4 * i + j] : sm((w << 40) + 4 * (i - m) + j + 1);
  });
  omp_set_num_threads(1);
  return z;
}
int fl_rec(void *p, u64 *R) {
  memcpy(R, ((VF_ *)p)->R, 128);
  return ((VF_ *)p)->D;
}
void fl_link(u64 w, u64 lo, const u64 *c, const u64 *R, u64 *o) { recd(c, R, w, lo, o); }
// wire row: a, leaf, three siblings a level
int fl_row(void *p, const u64 *g, u64 *o) {
  VF_ *z = (VF_ *)p;
  vector<u64> v;
  o[0] = z->find(g) / 3;
  static Row r;
  z->at(o[0], r);
  memcpy(o + 1, r.leaf, 128);
  for (int h = 0; h < z->D - 1; h++)
    for (int j = 1; j < 4; j++) memcpy(o + 13 + 12 * h + 4 * j, r.nd[h] + 4 * ((o[0] >> 2 * h & 3) ^ j), 32);
  return 17 + 12 * (z->D - 1);
}
// client: -1 false reply, 0 listed (proved), 1 + u absent; nd = leaf and children
int fl_check(int D, const u64 *R, const u64 *g, const u64 *o, u64 *nd) {
  static Row r;
  TC c = {P, D - 1, 0, 12};
  r.a = o[0];
  if (D < 1 || D > 19 || r.a >> 2 * D) return -1;
  c.unrec(r.a, 0, vector<u64>(o + 1, o + 17 + 12 * (D - 1)), r.leaf, r.nd);
  u64 t[4];
  if (!climb(P, D - 1, r, t) || memcmp(t, R + 4 * (r.a >> 2 * D - 2), 32)) return -1;
  memcpy(nd, r.leaf, 128 * D);
  for (r.i = 0; r.i < 3; r.i++) {
    if (test(g, r)) return 1 + r.i;
    if (!memcmp(g, r.leaf + 4 * r.i + 4, 32)) return 0;
  }
  return -1;
}
}
// private reads of one file: record i = 256 leaves (769 words) + siblings of heights 4..7, zero padded to 24,992 B; clear: nodes
// of height 8, router = top 40 bits of each record's first word
static VF_ *z;
static TC U;
static vector<u64> rt;
static long nr;
enum { E = 4, HC = 8, MW = 3124 };
extern "C" {
long seg_open(void *p) {
  z = (VF_ *)p;
  nr = z->C.cnt[E];
  rt.clear();
  for (long i = 0; i < nr; i++) rt.push_back(z->key[3072 * i + 3] >> 24);
  return nr + 2047 & ~2047;
}
void seg_rec(long i, char *o) {
  memset(o, 0, 8 * MW);
  if (i >= nr) return;
  TC c = z->C;
  c.L = HC;
  static vector<u64> v;
  c.rec(i << 2 * E, E, v);
  memcpy(o, &v[0], 8 * v.size());
}
long seg_clear(const u64 *R) {
  if (z->D - 1 < HC) return -1; // the tree has no nodes of height HC
  TC &u = U;
  u = {P, z->D - 1, HC, 12};
  memcpy(u.cnt, z->C.cnt, sizeof u.cnt);
  u.lv[HC] = z->C.lv[HC];
  for (int h = HC + 1; h <= u.L; h++)
    u.lv[h] = bigm(4 * u.cnt[h] + 256), u.hash(h, u.cnt[h], u.lv[h - 1], u.lv[h]), memset(u.lv[h] + 4 * u.cnt[h], 0, 1024);
  int l = 0;
  while (nr << l + 1 < 1L << 40) l++;
  return memcmp(u.lv[u.L], R, 128) ? -1 : 32 * u.cnt[HC] + nr * (l + 3) / 8;
} // router counted as Elias-Fano
static long un(u64 a, const char *x, Row &r) {
  TC c = U;
  c.L = HC;
  long m = 12 * std::min<long>(256, U.cnt[0] - (a & ~255)) + 52;
  c.unrec(a, E, vector<u64>((u64 *)x, (u64 *)x + m), r.leaf, r.nd);
  for (int h = HC; h < U.L; h++) memcpy(r.nd[h], U.lv[h] + 16 * (a >> 2 * h + 2), 128);
  return m;
}
int seg_chk(long i, const char *x) {
  static Row r;
  u64 o[4], s = 0;
  for (long j = un(i << 2 * E, x, r); j < MW; j++) s |= ((u64 *)x)[j];
  hs(P, posn(HC), r.nd[HC - 1], 16, o, 4);
  return !s && !memcmp(o, U.lv[HC] + 4 * (i >> 2 * (HC - E)), 32);
}
long seg_blk(const u64 *g) { return std::lower_bound(rt.begin() + 1, rt.end(), g[3] >> 24) - rt.begin() - 1; }
void seg_row(const u64 *g, const char *x, u64 *o) {
  static Row r;
  long j = 0;
  while (j < 767 && lt4((u64 *)x + 4 * j + 4, g)) j++;
  un(o[0] = (seg_blk(g) << 8) + j / 3, x, r);
  memcpy(o + 1, r.leaf, 128);
  for (int h = 0; h < U.L; h++)
    for (int j = 1; j < 4; j++) memcpy(o + 13 + 12 * h + 4 * j, r.nd[h] + 4 * ((o[0] >> 2 * h & 3) ^ j), 32);
}
}
