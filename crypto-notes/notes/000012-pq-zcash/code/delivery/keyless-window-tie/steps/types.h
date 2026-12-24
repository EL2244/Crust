// The rules for the tie's registry, included by proof-node's formats.c. Kinds: g has no child format, r verifies its
// children, v is the check outside circuits. Ranks fall strictly from parent to child.
enum { ySTEP = yRNK + 1, yCHK };
#define MASKED(t) 0
void ty_set(Ty *t) {
  int k = t->k;
  memset(t->xt, 0, 32);
  NO(!k || k > 127 || !strchr("grv", k) || t->n > 7 || !t->n != (k == 'g'), "form")
  t->ty = k == 'v' ? yCHK : ySTEP;
  t->par = 0;
}
static void form(const Pg *P, u32 rank, u32 g) {
  const Ty *t = P->ty;
  NO(t->ty == yCHK, "format of this type")
  for (int i = 0; i < t->n; i++) NO(t->c[i].rank >= rank, "rank")
}
static Ch SN[64];
static int ns_;
static void walk(const Pg *P, Pg **low, int dp) {
  const Ty *t = P->ty;
  Ty u = *t;
  ty_set(&u);
  NO(memcmp(&u, t, 4096) || dp > 40 || memcmp(P->pad + 4, t->c->fd, 32), "header")
  NO(P->nx > (P->ns + 4095 & -4096), "x-slots above the rows")
  for (int i = 0; i < t->n; i++) {
    const Ch *c = t->c + i;
    int j = 0;
    if (P->coef)
      for (int h = 0, q; h < 2; h++) {
        for (q = 0; q < P->ncoef && memcmp(P->coef + q, c->fd + 4 * h, 16);) q++;
        NO(q == P->ncoef, "child FD is no constant of the rows")
      }
    for (; j < ns_ && memcmp(SN[j].fd, c->fd, 32); j++) NO(SN[j].q[9] == c->q[9], "one table number for two programs")
    if (j < ns_) {
      NO(memcmp(SN + j, c, 512), "records differ")
      continue;
    }
    NO(ns_ > 63, "size")
    SN[ns_++] = *c;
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
    NO(memcmp(d, c->fd, 32) || c->q[0] != c->rank || c->q[1] != c->g || c->xw || c->q[4], "FD of a child is not that of its record")
    NO(c->q[2] < 4, "extra grinding")
    j = c->q[9];
    NO(j < TP || j >= TMAX || !low[j] || memcmp(low[j]->dg, c->pg, 32), "child program missing")
    Ty *v = low[j]->ty;
    NO(*v->z && !getenv("DEL"), "child has a deleted check")
    NO(v->ty != c->ty || c->ns != low[j]->pad[0] + (low[j]->npub - 1 - low[j]->pad[0] << c->g), "record of a child")
    form(low[j], c->rank, c->g);
    walk(low[j], low, dp + 1);
  }
}
