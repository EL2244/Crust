// prover of the top
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#include "top_formats.h"
#include <omp.h>
#include <unistd.h>
#include <sys/random.h>
#define R(i, n) for (long i = 0; i < (long)(n); i++)
u8 *pool_;
int CH, KQ, Gg, Ga[2] = {1}, GnEu, GnU, GLN, GNH, GCL, C0, C1, H0, H1, GNL = 1;
long GKB;
size_t poolz;
extern const u8 *gk_tab;
extern long gk_nt;
extern int Gord, Gpl, Gdup;
extern const u32 *ly_ct;
extern double gk_tm[12];
extern V *gk_raw;
void ly_init(int), ly_trace(V *, const V *), ly_prove(Tr *, Wt *, F *), gk_init(const Pg *),
    gk_top(Tr *, const Pg *, const V *, Wt *, F *);
int eb(Tr *, Wt *, F *, int), gk_wit(const Pg *, V *, const u8 *const *, F *, u8 *);
static void fset(const Pg *P, const Tf *f, int pr, int *h) {
  Gg = f->g;
  GnEu = C0 = P->C;
  H0 = P->H;
  GnU = 4 * C0 + H0;
  GKB = (long)GnU << Gg;
  long nE = (long)C0 << Gg;
  for (GLN = 8; GKB > 2L << GLN;) GLN++;
  CH = GKB + (1 << GLN - 3) - 1 >> GLN - 3;
  for (GNH = Gg > 1 ? Gg : 1; nE > 16L << GNH;) GNH++;
  GCL = nE + (1 << GNH) - 1 >> GNH;
  pc_init(GLN, 4, f->sh, pr);
  pc_hdr(h);
}
static const Top *T;
static const Tf *f;
static V *IN, *RAW;
static Wt w[6];
static F s[8 * 2048], st[256];
static u8 *in[64], ok[64], *pf;
static const u8 *EP, *LI;
static long NT, xl, NL, pl, xb;
static double tm[8];
static const long xi = 16 * 910; // the last 910 input words of the program are its pads, which stay 0
// one format a process
int tp_init(const Top *t) {
  T = t;
  f = T->f;
  const Pg *P = T->P;
  int h[80];
  f_init();
  fset(P, f, 0, h);
  if (memcmp(h, f->h, 320)) return 0;
  Gpl = Gord = 1;
  Gdup = 0; /* with live bits the number of children is hidden */
  ly_init(1);
  poolz = 0;
  gk_init(P);
  ly_ct = P->ct;
  fset(P, f, 1, h);
  R(i, 6) w[i].top = calloc(16, GnU);
  xb = 1 << T->lb - 3;
  xl = LA(P) ? 66 - 32 * P->pad[13] << T->lb - L2(P) : 0;
  R(k, 1 << Gg) in[k] = calloc(1, P->nin + 64);
  pf = big(1 << 20);
  poolz = poolz + 4095 & -4096L;
  pool_ = big(poolz + ((long)(GCL << GNH) + 4) * TS * 64);
  IN = big(INBYTES(GLN));
  gk_raw = RAW = (V *)(pool_ + poolz);
  pc_pool();
  return 1;
}
static int wit() {
  double a = now();
  const Pg *P = T->P;
  int k = gk_wit(P, IN, (void *)in, st, ok);
  tm[0] = now() - a;
  return k;
}
static void prove1() {
  Tr t;
  double a = now(), b;
  ly_trace(IN, RAW);
  tm[5] = (b = now()) - a;
  tr_init(&t, pf, 1 << 20, 0);
  tr_pub(&t, EP, 64);
  pc_commit(&t, IN);
  tm[1] = (a = now()) - b;
  F d[16];
  R(i, 16) d[i] = uf(i);
  tr_pub(&t, d, 256);
  ly_prove(&t, w + 2, s + 4096);
  tm[3] = (b = now()) - a;
  memset(gk_tm, 0, 96);
  gk_top(&t, T->P, IN, w, s);
  eb(&t, w, s, 1);
  tm[2] = (a = now()) - b;
  pc_open(&t, IN, w);
  pl = t.n;
  tr_free(&t);
  tm[4] = now() - a;
}
static void stmt(const u8 *ep, const u8 *l, long n) {
  EP = ep;
  LI = l;
  NL = n;
  gk_tab = l + 32 * n;
  gk_nt = NT;
  memcpy(g_fd, T->fd, 32);
  g_rank = 2;
}
#define KY(k, i) (xl && !((i) & l2) ? b[k] + z + 66 * ((i) >> l2) : b[k] + 32 * (i))
// lift: a block shows a table of anchors, and the entry each cell uses is a witness; a slot is usable if its anchor is
// in the table, and an index that names another entry is looked up again
static u32 *ah;
static int an(u8 *q, const u8 *a) {
  u16 j;
  memcpy(&j, q, 2);
  j &= (1 << LA(T->P)) - 1;
  if (!memcmp(a, gk_tab + 32 * (j < NT ? j : 0), 32)) return 1;
  for (u32 x = *(u16 *)a; ah[x]; x = x + 1 & 65535)
    if (!memcmp(a, gk_tab + 32 * (j = ah[x] - 1), 32)) return memcpy(q, &j, 2), 1;
  return 0;
}
#define AN(k, i) (!xl || (i) & l2 || an(in[k] + z + xb + u * V + 2 * ((i) >> l2), KY(k, i) + 32))
long tp_miss; // after a refusal: the first listed item without a usable slot, or -1
#define LV_(k, i) in[k][z + (i) / 8] |= 1 << (i) % 8, got++
// inputs of the clients: m batches (items | proof | lift: a lifted item D 32, anchor 32, index u16), one live slot for
// each listed item; 0 if an item is not held
static int load(const u8 *const *b, int m) {
  long K = 1 << Gg, B = 1 << T->lb, z = T->P->nin - xi - xb - xl, M = 64, got = 0, l2 = L2(T->P), V = B >> l2,
       u = xl / V - 2;
  if (!ah) ah = malloc(4 << 16);
  memset(ah, 0, 4 << 16);
  R(i, NT) {
    u32 x = *(u16 *)(gk_tab + 32 * i);
    while (ah[x]) x = x + 1 & 65535;
    ah[x] = i + 1;
  }
  R(k, K) {
    const u8 *p = b[k < m ? k : 0];
    memcpy(in[k], p, z);
    memset(in[k] + z, 0, xb);
    if (xl)
      R(i, V)
        memcpy(in[k] + z + xb + u * i, p + z + 66 * i + 64 - u, u),
            memcpy(in[k] + z + xb + u * V + 2 * i, p + z + 66 * i + 64, 2);
  }
  while (M < 2 * NL) M *= 2;
  u32 *h = calloc(4, M);
  u64 y;
  if (getrandom(&y, 8, 0) != 8) exit(9);
  y |= 1;
  int sh = 64 - __builtin_ctzl(M);
  R(i, NL) {
    long j = *(u64 *)(LI + 32 * i) * y >> sh;
    while (h[j]) j = j + 1 & M - 1;
    h[j] = i + 1;
  }
  R(k, m)
    R(i, B)
      for (long j = *(u64 *)KY(k, i) * y >> sh; h[j]; j = j + 1 & M - 1)
        if (~h[j] && !((h[j] - 1 ^ i) & l2) && !memcmp(KY(k, i), LI + 32 * (h[j] - 1L), 32) && AN(k, i)) {
          h[j] = -1;
          LV_(k, i);
          break;
        }
  R(j, M)
    if (h[j] + 1 > 1 && h[j] - 1L < (u64)tp_miss) tp_miss = h[j] - 1;
  free(h);
  return got == NL;
}
