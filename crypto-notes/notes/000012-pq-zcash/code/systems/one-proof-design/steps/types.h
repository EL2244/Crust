// The rules for a well-typed registry (Appendix B, "Merging and closing"), included by proof-node's formats.c.
// Kinds: m merge (also the validator's program and the cover), c cut, p product, l list step, j join, u universal step,
// b block proof, v check, k link (a history proof's first step), h history. A type record holds the records of a program's children.
#include "tags.h"
#define ADMIT 0
#ifdef HOOKS // tests: OFF names a rule to leave out, by words of its message; DEL admits children with a deleted check
#undef ADMIT
#define ADMIT getenv("DEL")
#undef NO
#define NO(x, w) \
  if ((x) && !(getenv("OFF") && strstr(w, getenv("OFF")))) printf("type: %s (kind %c)\n", w, t->k), exit(10);
#endif
enum { yCUT = yRNK + 1, yLST, yUNI, yBLK, yCHK, yLNK, yHIS };
#define MASKED(t) ((t)->ty == yBLK)
// xt names the tree of digests that a merge exports, down to one batch format
static void exported(u32 *o, const Ch *c) {
  if (c->ty == yMRG)
    dty(o, c->rank, 1 << c->g, c->xw, c->xt);
  else
    dty(o, 0, 0, 0, c->fd);
}
void ty_set(Ty *t) {
  Ch *c = t->c;
  int k = t->k, y = c->ty;
  memset(t->xt, 0, 32);
  NO(!k || k > 127 || !strchr("mcpljubvkh", k) || t->n < 1 || t->n > 4, "form")
  NO(t->n != 1 && k != 'j' && k != 'u', "one child")
  if (k == 'm') {
    NO(y != yLEAF && y != yMRG && y != yBLK, "a merge reads batches, merges or block proofs")
    t->ty = yMRG;
    exported(t->xt, c);
  }
  if (k == 'c') {
    NO(y != yLEAF, "a cut reads a batch")
    t->ty = yCUT;
  }
  if (k == 'p') {
    NO(y != yCUT || c->xw, "a product reads cuts")
    t->ty = yCUT;
  }
  if (k == 'l') { // the record is that of the merge of batches whose lists the step cuts
    NO(y != yMRG || c->xw || c->par, "a list step follows a merge of batches")
    t->ty = yLST;
    exported(t->xt, c);
  }
  if (k == 'j') {
    NO(t->n != 2 || y != yMRG || c[1].ty != yLST, "a join reads a merge and a list step")
    NO(c->g != c[1].g || c->xw || c[1].xw || memcmp(c->xt, c[1].xt, 32), "the two sides of a join differ")
    t->ty = yCUT;
  }
  if (k == 'u') {
    for (int i = 0; i < t->n; i++)
      NO(c[i].ty != yCUT || c[i].g || c[i].xw || c[i].rank != c->rank || c[i].ns != c->ns ||
             memcmp(c[i].h, c->h, 320) || c[i].q[15] != c->q[15],
         "classes are cuts of one shape")
    t->ty = yUNI;
  }
  if (k == 'b') {
    NO(y != yUNI || c->xw, "the block proof reads the universal step")
    t->ty = yBLK;
  }
  if (k == 'k') {
    NO(y != yBLK, "a link reads block proofs")
    t->ty = yLNK;
  }
  if (k == 'h') { // its other child is itself
    NO(y != yLNK || c->g != 1 || c->xw, "a history step reads links")
    t->ty = yHIS;
  }
  NO(!t->z[1] != (k != 'h'), "only a history step names its own table")
  if (k == 'v') t->ty = yCHK; // a check outside circuits, of any format; no kind reads it
  t->par = k == 'm' && y != yLEAF; // 0 for a merge of batches
}
static void form(const Pg *P, u32 rank, u32 g) {
  const Ty *t = P->ty;
  NO(t->ty == yCHK || t->ty == yBLK && g, "format of this type")
  NO(rank >= TAG_CUT, "a rank among the tags")
  for (long i = 0; i < 128L * P->C; i++) NO(P->ct[8 * i + 4] == (KD_K | TAG_GAMMA << 16), "a call under the tag of gamma")
  for (int i = 0; i < t->n; i++) NO(t->k == 'h' ? t->c[i].rank != rank || g != 1 : t->k != 'l' && t->c[i].rank >= rank, "rank")
}
static Ch SN[64];
static int ns_;
static void walk(const Pg *P, Pg **low, int dp) {
  const Ty *t = P->ty;
  Ty u = *t;
  ty_set(&u);
  NO(memcmp(&u, t, 4096) || dp > 40 || memcmp(P->pad + 4, t->c->fd, 32), "header")
  NO(P->nx > (P->ns + 4095 & -4096), "x-slots above the rows")
  if (t->k == 'l') return; // it verifies nothing; the join compares its type with the merge's
  for (int i = 0; i < t->n; i++) {
    const Ch *c = t->c + i;
    int j = 0, y = c->ty;
    if (P->coef)
      for (int h = 0, q; h < 2; h++) {
        for (q = 0; q < P->ncoef && memcmp(P->coef + q, c->fd + 4 * h, 16);) q++;
        NO(q == P->ncoef, "child FD is no constant of the rows")
      }
    NO(y == yLEAF && !reg("leaf", c->fd, 0), "child is not pinned")
    for (; j < ns_ && memcmp(SN[j].fd, c->fd, 32); j++) {
      NO(y <= yMRG && SN[j].ty <= yMRG && SN[j].rank == c->rank && SN[j].ns == c->ns,
         "two formats for one digest (rank, length)")
      NO(y == yBLK && SN[j].ty == yBLK, "two block formats")
      NO(y != yLEAF && SN[j].ty != yLEAF && SN[j].q[9] == c->q[9], "one table number for two programs")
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
    NO(memcmp(d, c->fd, 32) || c->q[0] != c->rank || c->q[1] != c->g || (c->q[15] & 65535) != c->xw ||
           !c->q[4] != (y != yBLK),
       "FD of a child is not that of its record")
    NO(c->q[2] < 4, "extra grinding")
    j = c->q[9];
    NO(j < TP || j >= TMAX || !low[j] || memcmp(low[j]->dg, c->pg, 32), "child program missing")
    Ty *v = low[j]->ty;
    NO(*v->z && !ADMIT, "child has a deleted check")
    NO(v->ty != y || v->par != c->par || memcmp(v->xt, c->xt, 32) ||
           c->ns != low[j]->pad[0] + (low[j]->npub - 1 - low[j]->pad[0] << c->g) + c->xw,
       "record of a child")
    form(low[j], c->rank, c->g);
    walk(low[j], low, dp + 1);
  }
}
