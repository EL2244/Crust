// formats, their types and digests
#include "interface.h"
#include "programs.h"
#include "formats.h"
#include "census.h"
const u64 NDG[4] = {0x4e9a99508b5ae9bc, 0xce99f76e99d14ec9, 0xd7badb76ca82da5, 0x17e44517881f827c}; // value of tb_ndg()
int fm_lite;
int CH, KQ, Gg, Ga[2], GnEu, GnU, GLN, GNH, GCL, C0, C1, H0, H1, GNL;
u8 *pool_;
size_t poolz;
void fm_set(Fm *f, int pr) {
  Gg = f->g;
  Gmo = f->mask ? 4 : 0;
  GNL = f->nl;
  Ga[0] = f->a[0];
  Ga[1] = f->a[1];
  C0 = f->P[0]->C;
  H0 = f->P[0]->H;
  C1 = H1 = 0;
  if (GNL > 1) C1 = f->P[1]->C, H1 = f->P[1]->H;
  f->neu = GnEu = C0 * Ga[0] + C1 * Ga[1];
  f->nU = GnU = 4 * GnEu + H0 * Ga[0] + H1 * Ga[1] + f->mask;
  long KB = (long)GnU << Gg, nE = (long)GnEu << Gg;
  for (GLN = 8; KB > 2L << GLN;) GLN++;
  CH = KB + (1 << GLN - 3) - 1 >> GLN - 3;
  for (GNH = Gg > 1 ? Gg : 1; nE > 16L << GNH;) GNH++;
  GCL = nE + (1 << GNH) - 1 >> GNH;
  f->nh = GNH;
  g_rank = f->rank;
  memcpy(g_fd, f->fd, 32);
  if (pr >= 0) pc_init(GLN, f->gx, f->sh, pr), pc_hdr(f->h);
}
// digest of the tables a program's claims name
void tabdg(const Pg *P, Pg **low, u32 *o) {
  static u8 b[TMAX][32];
  memset(b, 0, sizeof b);
  for (int i = 0; i < P->nclm; i++) {
    int t = P->clm[i].tab;
    if (t >= TP && t != P->ty->z[1]) { // z[1]: the program's own table, if it verifies its own format
      if (!low[t]) {
        printf("table %d missing\n", t);
        exit(6);
      }
      memcpy(b[t], low[t]->dg, 32);
    }
  }
  b3(o, 32, b, sizeof b);
}
void tabck(const Pg *P, Pg **low) {
  u32 d[8];
  tabdg(P, low, d);
  if (memcmp(d, P->pad + 12, 32)) {
    puts("tables differ from the program's");
    exit(6);
  }
}
#define NO(x, w) \
  if (x) { \
    printf("type: %s (kind %c)\n", w, t->k); \
    exit(10); \
  }
void ty_of(Ch *c, const Fm *f) {
  memset(c, 0, 512);
  memcpy(c->fd, f->fd, 32);
  c->rank = f->rank;
  c->g = f->g;
  c->xw = f->xw;
  c->ns = f->ns;
  c->ty = yLEAF;
  if (f->P[0]) {
    Ty *t = f->P[0]->ty;
    memcpy(c->pg, f->P[0]->dg, 32);
    memcpy(c->xt, t->xt, 32);
    c->ty = t->ty;
    c->par = t->par;
    memcpy(c->h, f->h, 320);
    memcpy(c->q, f, 60);
    c->q[15] = f->xw | f->pl << 16 | f->cs << 17;
  }
}
static void dty(u32 *o, u32 r, u32 k, u32 w, const u32 *x) {
  u32 b[11] = {r, k, w};
  memcpy(b + 3, x, 32);
  b3(o, 32, b, 44);
}
#ifdef TYPES // a registry with other kinds of program supplies ty_set, form and walk
#include TYPES
#else
#define MASKED(t) ((t)->ty == yRNK)
// the rules: type and digest type of a program from its kind (0 no child, m check of one child, B and M ranked merge) and child
void ty_set(Ty *t) {
  Ch *c = t->c;
  int k = t->k, y = c->ty, src = y == yLEAF || y == yLANE && !c->par;
  memset(t->xt, 0, 32);
  if (!k) {
    NO(t->n, "lane with children")
    t->ty = yLANE;
    return;
  }
  NO(k > 127 || !strchr("m" IF_RANKED("BM"), k) || t->n != 1, "form")
  if (k == 'm') {
    NO(!src && y != yMRG IF_RANKED(&&y != yRNK) || t->par, "m")
    t->ty = yMRG;
    if (src)
      dty(t->xt, 0, 0, 0, c->fd);
    else
      dty(t->xt, c->rank, 1 << c->g, c->xw, c->xt);
  }
#if FORM == 2
  if (k == 'B') {
    NO(y != yLEAF || t->par != 8 << c->g, "B")
    t->ty = yRNK;
  }
  if (k == 'M') {
    NO(y != yRNK || t->par != 2 * c->par, "M")
    t->ty = yRNK;
  }
#endif
}
static void form(const Pg *P, u32 rank, u32 g) {
  const Ty *t = P->ty;
  NO(t->ty == yRNK && g, "format of this type")
  NO(t->n && t->c->rank >= rank, "rank")
}
static Ch SN[64];
static int ns_;
static void walk(const Pg *P, Pg **low, int dp) {
  const Ty *t = P->ty;
  Ty u = *t;
  ty_set(&u);
  NO(memcmp(&u, t, 4096) || dp > 40 || t->n && memcmp(P->pad + 4, t->c->fd, 32), "header")
  NO(P->nx > (P->ns + 4095 & -4096), "x-slots above the rows")
  for (int i = 0; i < t->n; i++) {
    const Ch *c = t->c + i;
    int j = 0, y = c->ty;
    if (P->coef)
      for (int h = 0, q; h < 2; h++) {
        for (q = 0; q < P->ncoef && memcmp(P->coef + q, c->fd + 4 * h, 16);) q++;
        NO(q == P->ncoef, "child FD is no constant of the rows")
      }
    NO(y <= yLEAF && !reg(y ? "leaf" : "lane", c->fd, 0), "child is not pinned")
    while (j < ns_ && memcmp(SN[j].fd, c->fd, 32)) {
      NO((y <= yMRG ? SN[j].ty <= yMRG && SN[j].rank == c->rank && SN[j].ns == c->ns
                    : SN[j].ty == y && SN[j].par == c->par),
         "two formats for one digest (tag, length)")
      j++;
    }
    if (j < ns_) {
      NO(memcmp(SN + j, c, 512), "records differ")
      continue;
    }
    NO(ns_ > 63, "size")
    SN[ns_++] = *c;
    if (y == yLEAF) continue;
    struct {
      char n[32];
      u64 net, br;
      int h[96];
      u8 d[4][32];
    } b = {"pq/proof/node/fmt", reg1("net"), reg1("branch")};
    u8 d[32];
    memcpy(b.h, c->h, 384);
    memcpy(b.d, c->pg, 32);
    memcpy(b.d[3], NDG, 32);
    b3(d, 32, &b, sizeof b);
    NO(memcmp(d, c->fd, 32) || c->q[0] != c->rank || c->q[1] != c->g || c->q[2] < 4 || (c->q[15] & 65535) != c->xw ||
           !c->q[4] != (y != yRNK),
       "FD of a child is not that of its record")
    j = c->q[9];
    NO(j < TP || j >= TMAX || !low[j] || memcmp(low[j]->dg, c->pg, 32), "child program missing")
    Ty *v = low[j]->ty;
    // Refuse a child compiled with a check deleted. A test build (-DHOOKS) of FORM=2 admits it when DEL is set, for control tests.
#ifdef HOOKS
    NO(*v->z IF_RANKED(&&!getenv("DEL")), "child has a deleted check")
#else
    NO(*v->z, "child has a deleted check")
#endif
    NO(v->ty != y || v->par != c->par || memcmp(v->xt, c->xt, 32) ||
           c->ns != low[j]->pad[0] + (low[j]->npub - 1 - low[j]->pad[0] << c->g) + c->xw,
       "record of a child")
    form(low[j], c->rank, c->g);
    walk(low[j], low, dp + 1);
  }
}
#endif
void ty_walk(const Pg *P, Pg **low) {
  ns_ = 0;
  walk(P, low, 0);
}
void fm_load(Fm *f, const char *fn) {
  memset(f, 0, sizeof *f);
  FILE *g = fopen(fn, "r");
  if (g && strstr(fn, ".kf")) {
    if (fread(f, 1, sizeof *f, g) < (u8 *)&f->cs - (u8 *)f) exit(5);
    f->cs = 0;
    fclose(g);
    memcpy(g_fd, f->fd, 32);
    return;
  }
  char c, s[99];
  int id;
  if (!g || fscanf(g, "%d %d %d %127s %d", &f->rank, &f->g, &f->gx, f->sh, &f->mask) < 5) exit(5);
  f->nl = *f->a = 1;
  f->cs = f->mask >> 5;
  f->pl = f->mask >> 4 & 1;
  if (f->cs && !(f->mask & 15)) exit(5);
  if (f->cs > 1 || f->gx < 4 || f->gx > 8 || f->g < 0 || f->g > 10 || (f->mask &= 15) % 5 || f->mask > 5) {
    puts("type: X, g or mask");
    exit(10);
  }
  struct {
    char n[32];
    u64 net, br;
    int h[80], q[16];
    u8 d[4][32];
  } b = {"pq/proof/node/fmt", reg1("net"), reg1("branch")};
  {
    if (fscanf(g, " %d %98s", f->tab, s) < 2) exit(5);
    if (*f->tab < TP || *f->tab >= TMAX) {
      puts("type: table id");
      exit(10);
    }
    Pg *P = f->low[*f->tab] = *f->P = pg_load(s);
    // Ranks from 128 up hash with SHA-256 (foreign_oracle.h), so no program may make a call with such a rank.
    for (long i = 0; i < 128L * P->C; i++)
      if (P->ct[8 * i + 4] >> 23 & 1 && P->ct[8 * i + 5] == GHI) {
        puts("foreign calls are in no circuit");
        exit(8);
      }
    for (long i = 0; i < 128L * P->C; i++) {
      u32 y = P->ct[8 * i + 4];
      if (P->ct[8 * i + 5] == GHI && (y & 255) < KD_K && y >> 16 >= f->rank + !!P->ty->z[1]) {
        puts("child rank not below");
        exit(8);
      }
    }
    *f->ln = f->g;
    memcpy(b.d, P->dg, 32);
    f->ns = P->pad[0] + ((long)P->npub - 1 - P->pad[0] << f->g);
  }
  if (fscanf(g, " word %ld", &f->xw) == 1) f->ns += b.q[15] = f->xw;
  if (!fm_lite)
    while (fscanf(g, " tab %d %98s", &id, s) == 2) {
      Pg *q = pg_load(s);
      if (id < TP || id >= TMAX || f->low[id] && memcmp(f->low[id]->dg, q->dg, 32)) {
        puts("type: table id names two programs or a gate table");
        exit(10);
      }
      if (!f->low[id]) f->low[id] = q;
    }
  if (f->xw & ~4 || !fm_lite && fscanf(g, " %c", &c) == 1) {
    puts("type: text");
    exit(10);
  }
  fclose(g);
  if (!fm_lite) tabck(f->P[0], f->low);
  {
    Ty *t = f->P[0]->ty;
    NO(!f->mask != !MASKED(t), "mask")
    form(f->P[0], f->rank, f->g);
    if (!fm_lite) ty_walk(f->P[0], f->low);
  }
  memcpy(f->gb, f->P[0]->gb, 32);
  fm_set(f, 0);
  memcpy(b.h, f->h, 320);
  memcpy(b.q, f, 60);
  memcpy(b.d[3], NDG, 32);
  b.q[15] |= f->pl << 16 | f->cs << 17;
  b3(f->fd, 32, &b, sizeof b);
  memcpy(g_fd, f->fd, 32);
}
// after ty_walk: every format below is one of the listed "fmt" files, so its query counts are the solver's
void ty_recount(void) {
  static Fm e;
  static u8 d[64][32];
  static int n = -1;
  char a[16], s[80];
  if (n < 0) {
    u32 k[8];
    memcpy(k, g_fd, 32);
    FILE *g = fopen("reg.txt", "r");
    fm_lite = 1;
    for (n = 0; n < 64 && fscanf(g, "%15s %79s", a, s) == 2;)
      if (!strcmp(a, "fmt")) fm_load(&e, s), memcpy(d[n++], e.fd, 32);
    fm_lite = 0;
    fclose(g);
    memcpy(g_fd, k, 32);
  }
  for (int i = 0, j; i < ns_; i++)
    if (SN[i].ty != yLEAF) {
      for (j = 0; j < n && memcmp(d[j], SN[i].fd, 32);) j++;
      if (j == n) {
        puts("type: a format below is not listed");
        exit(10);
      }
    }
}
