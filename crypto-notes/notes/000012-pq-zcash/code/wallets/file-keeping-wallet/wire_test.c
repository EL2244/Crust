// Runs the checked pass on a random table of a given shape, with every message packed into bytes, and prints the bytes sent.
// usage: wire_test entries used entry_bytes path_words needs passes
// An entry holds its data and the lowest path_words siblings of its Merkle path. The client downloads the nodes above those, and 4 bytes of routing data for each entry in use.
#define _GNU_SOURCE
#include <openssl/sha.h>
int seg_chk(long, const char *);
void seg_rec(long, char *);
#include "checked_coding.h"
static long used, m, np;
static u8 (*lev[16])[32];
static const u32 data_seed[8] = {7};
static void data(long i, u8 *x) { xof(x, m - 32 * np, data_seed, 5, i, 0); }
static long width(int k) { return (used + (1L << np) - 1) >> np << (np - k); }
static void tree(void) {
  u8 *x = malloc(m + 64);
  for (int k = 0; k <= np; k++) lev[k] = calloc(width(k), 32);
  for (long i = 0; i < used; i++) data(i, x), SHA256(x, m - 32 * np, lev[0][i]);
  for (int k = 0; k < np; k++)
    for (long i = 0; i < width(k + 1); i++) SHA256(lev[k][2 * i], 64, lev[k + 1][i]);
  free(x);
}
void seg_rec(long i, char *x) {
  memset(x, 0, m);
  if (i >= used) return;
  data(i, (u8 *)x);
  for (int k = 0; k < np; k++) memcpy(x + m - 32 * (np - k), lev[k][i >> k ^ 1], 32);
}
int seg_chk(long i, const char *x) { // climbs to the downloaded nodes
  u8 h[64], t[32];
  SHA256((u8 *)x, m - 32 * np, t);
  for (int k = 0; k < np; k++) {
    int r = i >> k & 1;
    memcpy(h + 32 * r, t, 32);
    memcpy(h + 32 * !r, x + m - 32 * (np - k), 32);
    SHA256(h, 64, t);
  }
  return !memcmp(t, lev[np][i >> np], 32);
}
static u8 *put(u8 *o, const u32 *v, size_t n, int b, int sh) {
  u64 a = 0;
  int c = 0;
  for (size_t i = 0; i < n; i++)
    for (a |= (u64)(v[i] >> sh & (1ULL << b) - 1) << c, c += b; c >= 8; c -= 8) *o++ = a, a >>= 8;
  return o;
}
static const u8 *get(const u8 *o, u32 *v, size_t n, int b, int sh) {
  u64 a = 0;
  int c = 0;
  for (size_t i = 0; i < n; i++) {
    for (; c < b; c += 8) a |= (u64)*o++ << c;
    v[i] = (u32)(a & (1ULL << b) - 1) << sh, a >>= b, c -= b;
  }
  return o;
}
int main(int argc, char **a) {
  if (argc != 7) return fputs("usage: wire_test entries used entry_bytes path_words needs passes\n", stderr), 2;
  size_t R = atol(a[1]);
  used = atol(a[2]), m = atol(a[3]), np = atol(a[4]);
  int g = atoi(a[5]), C = atoi(a[6]), K = (g * m + N - 1) / N, grp = 8, good = 0, bad = 0;
  long up = 0, reply = 0, n = (long)K * N;
  if (np < 0 || np > 15 || m < 32 * np || g < 1 || g > 64 || used < g || used > R || C < 1 || C > 8)
    return fputs("at most 15 path words, 64 needs and 8 passes, and needs <= used <= entries\n", stderr), 2;
  init();
  TH = DEL / 2 - g - 1;
  widths(R, K, 4.53);
  tree();
  Blk *B = calloc(K, sizeof(Blk)), *M = calloc(K, sizeof(Blk));
  Tab T = {R, m, m / 32, {3}};
  T.X = al(m);
  u32 par[8] = {1}, sel[8][64], ks[8][8], *raw = al(4 * C * n), *w = al(4 * n);
  Pub *p = pub(par, R);
  Qry *cl[8], *sv[8];
  u8 *buf = al(4 * R + 4 * n + TK * 4 * N), *e;
  for (int i = 0; i < C; i++) { // the client's uploads, as the server parses them
    cl[i] = al(sizeof(Qry)), sv[i] = alz(sizeof(Qry));
    cl[i]->q = al(4 * R), sv[i]->q = al(4 * R);
    rb(ks[i], 32);
    for (int j = 0; j < g; j++) sel[i][j] = (j * (used / g) + ks[i][0] % (used / g)) % used;
    keys(p, cl[i], ks[i], 1);
    enc(p, cl[i], ks[i], 2, sel[i], g, 27);
    e = put(put(put(buf, cl[i]->q, R, 27, 5), cl[i]->y1, TD * N, 32, 0), (u32 *)cl[i]->y2, 4 * N, 32, 0);
    up += e - buf;
    get(get(get(buf, sv[i]->q, R, 27, 5), sv[i]->y1, TD * N, 32, 0), (u32 *)sv[i]->y2, 4 * N, 32, 0);
  }
  long mask = 0;
  for (int b = 0; b < K; b += grp) {
    int nb = K - b < grp ? K - b : grp;
    for (int l = 0; l < nb; l++) B[b + l].D = B[l].D, B[b + l].U = B[l].U;
    fill(&T, B + b, b, nb);
    prep(p, B + b, nb);
    answer(p, B + b, nb, sv, C, 27, raw + (size_t)b * N, K);
    for (int l = 0; l < nb; l++) mask += put(buf, (u32 *)B[b + l].a, N, 32, 0) - buf, get(buf, (u32 *)M[b + l].a, N, 32, 0);
  }
  double *as = al(8 * n), *f = al(8 * n);
  u16 *bp = al(2 * n);
  u8 *X = al(n);
  for (int i = 0; i < C; i++) {
    rnd12(bp, raw + i * n, n);
    for (long j = 0; j < n; j++) w[j] = bp[j];
    reply += put(buf, w, n, BB, 0) - buf;
    get(buf, w, n, BB, 0);
    phase(cl[i], M, K, as);
    smudge(f, n, SGF, ks[i], 3);
    for (int d = 0; d < 2; d++) { // as sent, then with one value damaged
      for (long j = 0; j < n; j++) bp[j] = w[j];
      if (d) bp[777] ^= 64;
      *(d ? &bad : &good) += finish(&T, cl[i], sel[i], g, K, as, bp, f, X);
    }
  }
  printf("%ld %ld %ld %ld %d %d\n", up, reply, mask, 4 * used + 32 * width(np), good, bad);
}
