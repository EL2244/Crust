/* Exhaustive search of erasure in Gyre. erasure-gyre.py compiles and runs this file and states the model.
 *
 * Use: search T f runs RECORD... WORD...
 * K0123=aanb  key generation that has ended. Digits are hosts. a holds the key, b a second key of the same record (c: after a part
 *             in the first), n took part in the key and stored nothing, p has still to store it, o took no part,
 *             x is exposed from the start.
 * G0123       key generation that has still to run, up to "runs" times. Z0123 is one whose record names strangers as its source.
 * M7:a:4567   a record with label 7 whose purpose names the source a, b or the first name of record k. With !a the newcomers were
 *             told a false old record, and 1@2 is the first name of record 1 under record 2. The letter s is a stranger.
 * W1          record 1 with a second link key of an exposed party. A1: the keys of record 1 under the true old record.
 * one:34      two parties on one machine.
 * Words are settings, dropped or split clauses, and added rules (the list below). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;

static const char *words[] = {
  "careless", "proofs", "mem", "births", "phase", "damage", "filed", "open", "bad-reads", "narrow-ask", "narrow-start", "clean",
  "late-control", "split", "leave", "true-source", "sell", "no-give-up", "known", "reads-block", "volatile",
  "no-parent", "no-parent-test", "no-record", "any-order", "equal-order", "no-origin", "no-zeros", "no-givers", "f-givers", "no-key-test",
  "no-p2", "no-name-link", "no-link-signature", "one-master", "acknowledgement-first", "store-unseeded", "store-twice", "store-apart", "store-torn",
  "resend-untested", "acknowledgement-on-failure", "by-name", "give-up-named", "give-up-apart", "seed-apart", "erase-torn", "processes-stay",
  "links-stay", "absent-at-store", "restore", "notice-is-evidence", "label-again", "draw-apart", "join-unproved", "proof-apart", "no-start",
  "drop-early", "missing-acknowledgement", "over", "takes-along", "stores-over", "command", "erase-at-store", "seeds-first",
  "absent-at-draw", "absent-at-give-up", "pair-alone", "label-wide", "absent-at-proof",
  "kept", "kept-one-less", "kept-old-only", "kept-first", "kept-dropped", "approve-bare", "kept-line", "keep-proof",
  "word-applies", "seeds-by-b", "b-without-word", "line",
  "rule-c", "c-any-label", "c-zero", "c-equal", "c-bare", "late-keys", "cut-off", 0};
enum { CARELESS, COPIES, MEM, BIRTHS, PHASE, DAMAGE, FILED, OPEN, BADREADS, NARROWASK, NARROWSTART, CLEAN,
  LATE, SPLIT, LEAVE, TRUESRC, SELL, NOGIVE, KNOWN, BLOCK, VOLATILE,
  NOPARENT, NOPTEST, NORECORD, ANYORDER, EQORDER, NOORIGIN, NOZEROS, NOGIVERS, FGIVERS, NOKEY,
  NOP2, NOTIE, NOLINKSIG, ONEMASTER, RECFIRST, UNSEEDED, TWICE, STOREAPART, STORETORN,
  RESEND, RECFAIL, BYNAME, GIVENAMED, GIVEAPART, SEEDAPART, ERASETORN, PROCSTAY,
  LINKSTAY, ABSENT, RESTORE, NOTICE, AGAIN, DRAWAPART, UNPROVED, PROOFAPART, NOSTART,
  DROPEARLY, MISSING, OVER, ALONG, STOREOVER, COMMAND, ATSTORE, SEEDSFIRST,
  ABSENTDRAW, ABSENTGIVE, PAIRALONE, LABELWIDE, ABSENTSEED,
  KEPT, KEPTLESS, KEPTOLD, KEPTFIRST, KEPTDROP, BARE, KEPTLINE, KEEP, WORDAPPLIES, SEEDSB, BNOWORD, LINE,
  RULEC, CANY, CZERO, CEQUAL, CBARE, LATEKEYS, CUT, NWORDS };
static char on[NWORDS];
#define ON(x) (on[x])

enum { MAXH = 14, MAXP = 5, MAXR = 8, MAXT = 32, MAXN = 32, MAXB = 16, MAXQ = 32, ZERO = -1, FALSE_REC = -2, NOPROOF = 255 };
enum { NONE, TRUE_SHARE, JUNK, DAMAGED, OTHER, FALSEKEY };            /* what a stored or decoded share is worth */
enum { H_NONE, H_STORE, H_GIVE, H_SEED, H_DRAW };                     /* the first half of a split act is done */
typedef struct {
  u8 m, l, node, val;       /* disk: master seed and link seed (0 not drawn, 1 stored, 2 gone, 3 another link seed), the stored pair, its worth */
  u8 proc, pnode, pval, link, kg, phase, pq, half;                    /* memory */
  u8 x, bad, ended, had, dep, bak, pad[2];   /* notes: exposed (2: read after its end), faulty, ended, stored a true share, took part in the key */
  u32 ack, ew;              /* acknowledgements or certificates that have left; words to erase that are filed */
} Place;
typedef struct { u32 held, dueA, due, conf, copy; u8 fell, noted, gone, pad; Place p[MAXP]; } Host;
  /* stored proofs, those still to apply (to old names, to all), signed as kept, written beside the share; the caller was controlled, its notes */
typedef struct { u32 ran, vals, sold, full; u8 kg, covered, seen, pad; } Glob;
typedef struct { Glob g; Host h[MAXH]; } State;
typedef struct { int label, org, par, pur, twin, forged, n, strangers, depth, root; } Rec;
typedef struct { int o, X, c, key, src; } Task;                      /* old record, name, next record, true key, source node */
typedef struct { int task, name, node; } Batch;
typedef struct { int task, node, batch; } Proof;
static int T, F, RUNS, H, NP, NR, NT, NN = 1, NB, NQ, NAMES, member[MAXP], budget[MAXP], first[MAXP], group[MAXH], mate[MAXH], live_root;
static Rec R[MAXR]; static Task tk[MAXT]; static Batch bt[MAXB]; static Proof pf[MAXQ];
static struct { int name, rec, tree; } nd[MAXN];
static char nm[24][12];
enum { NA = 1, NB2 = 2, NW = 3 };                                     /* names: the key, the second key, a worthless one */
#define IN(p, h) (member[p] >> (h) & 1)
#define EACH(p, h) for (int h = 0; h < H; h++) if (IN(p, h))

static int node(int name, int rec) {
  for (int i = 1; i < NN; i++) if (nd[i].name == name && nd[i].rec == rec) return i;
  if (NN == MAXN) { puts("too many nodes"); exit(2); }
  nd[NN].name = name, nd[NN].rec = rec; return NN++;
}
static int same_source(int a, int b) {                               /* B.6: the same sharing and old record */
  return (R[a].org == R[b].org || ON(NOORIGIN)) && (R[a].par == R[b].par || ON(NOPARENT));
}
static int above(int a, int b) { for (; b >= 0; b = R[b].par) if (R[a].pur == R[b].pur) return 1; return 0; }  /* a is b or an ancestor */
static void task(int o, int X, int c, int key) {                     /* B.1: the new purpose names the sharing in use and the old record */
  if ((R[c].org != X && !ON(NOORIGIN)) || (R[c].par != o && !ON(NOPARENT) && !ON(NOPTEST))) return;
  if (!key && !ON(NOKEY)) return;                                    /* B.1: a giver refuses another key than it stored */
  if (ON(RULEC) && !ON(CANY) && o >= 0 && R[c].label <= R[o].label) return;   /* added rule: labels rise along a line */
  if (NT == MAXT) { puts("too many tasks"); exit(2); }
  tk[NT++] = (Task){o, X, c, key, o >= 0 ? node(X, o) : 0};
}
static void setup(State *s, int argc, char **argv) {
  char *pattern = 0; int src[MAXR];
  strcpy(nm[NA], "a"), strcpy(nm[NB2], "b"), strcpy(nm[NW], "w"); NAMES = 4;
  for (int i = 4; i < argc; i++) {
    char *a = argv[i]; int k;
    for (k = 0; words[k] && strcmp(words[k], a); k++);
    if (words[k]) { on[k] = 1; continue; }
    if (!strncmp(a, "only:", 5) || !strncmp(a, "max:", 4)) continue;
    if (!strncmp(a, "one:", 4)) { if ((unsigned)(a[4] - '0') >= MAXH || (unsigned)(a[5] - '0') >= MAXH) { fputs("bad host\n", stderr); exit(2); } mate[a[4] - '0'] = a[5] - '0' + 1, mate[a[5] - '0'] = a[4] - '0' + 1; continue; }
    if (NR == MAXR) { fputs("too many records\n", stderr); exit(2); }
    Rec *r = &R[NR]; *r = (Rec){0, 0, ZERO, NP, 0, 0, 0, 0, 0, 0}; src[NR] = 0;
    if (*a == 'W' || *a == 'A') { if ((unsigned)(a[1] - '0') >= (unsigned)NR) { fputs("bad record\n", stderr); exit(2); }
      *r = R[a[1] - '0']; src[NR] = src[a[1] - '0'];
      if (*a == 'W') r->twin = 1; else r->forged = 1, r->par = 0, r->depth = 1;
      NR++; continue; }
    if (*a == 'M') { r->label = strtol(a + 1, &a, 10); a++; int bad = *a == '!'; a += bad; src[NR] = *a;
      r->par = bad ? FALSE_REC : *a >= 'a' ? 0 : *a - '0'; if (a[1] == '@') a += 2, r->par = *a - '0';
      if ((r->par != FALSE_REC && (unsigned)r->par >= (unsigned)NR) || (src[NR] != 'a' && src[NR] != 'b' && (unsigned)(src[NR] - '0') >= (unsigned)NR)) { fputs("bad record\n", stderr); exit(2); }
      r->depth = bad ? 1 : R[r->par].depth + 1; a += 2; }
    else if (strchr("KGZ", *a)) { r->root = 1; live_root = *a != 'K'; if (*a == 'Z') r->org = NW, r->par = FALSE_REC; a++; }
    else { printf("unknown word %s\n", a); exit(2); }
    if (NP == MAXP) { fputs("too many records\n", stderr); exit(2); }
    for (; *a && *a != '='; a++) { r->n++; if (*a != 's' && (unsigned)(*a <= '9' ? *a - '0' : *a - 'A' + 10) >= MAXH) { fputs("bad host\n", stderr); exit(2); }
      if (*a == 's') r->strangers++; else { int h = *a <= '9' ? *a - '0' : *a - 'A' + 10; member[NP] |= 1 << h; if (h >= H) H = h + 1; } }
    if (*a == '=') pattern = a + 1;
    first[NP++] = NR++;
  }
  int name0[MAXR] = {0};
  for (int c = 0; c < NR; c++) if (R[c].root) { nd[node(NA, c)].tree = !R[c].twin; node(NB2, c); }
  for (int c = 0; c < NR; c++) if (!R[c].root) {                      /* tasks from records that hosts hold, and their batches */
    R[c].org = src[c] == 'a' ? NA : src[c] == 'b' ? NB2 : name0[src[c] - '0'];
    if (R[c].par >= 0) node(R[c].org, R[c].par);
    int t0 = NT, n0 = NN;
    for (int i = 1; i < n0; i++) if (R[nd[i].rec].pur != R[c].pur && nd[i].rec < c && R[c].par != FALSE_REC && (nd[i].name != NB2 || !pattern || strpbrk(pattern, "bc")))
      for (int key = 1; key >= 0; key--) task(nd[i].rec, nd[i].name, c, key);
    for (int t = t0; t < NT; t++) for (int run = 0; run < RUNS; run++) {
      if (NB == MAXB) { puts("too many batches"); exit(2); }
      sprintf(nm[NAMES], "y%d%.*s", c, NAMES - 4 - (name0[c] ? name0[c] - 4 : NAMES - 4), "'''''''");
      if (!name0[c]) name0[c] = NAMES;
      bt[NB] = (Batch){t, NAMES, node(NAMES, c)}; nd[bt[NB].node].tree = nd[tk[t].src].tree; NB++, NAMES++; }
  }
  for (int c = 0; c < NR; c++) if (!R[c].root) {                      /* strangers pose as the old record and pick any name */
    int t0 = NT; if (!ON(TRUESRC)) task(FALSE_REC, R[c].org, c, 1);
    if (NT > t0) for (int y = 1; y < NAMES; y++) if (y != NB2) node(y, c); }
  for (int t = 0; t < NT; t++) for (int i = 1; i < NN; i++) if (nd[i].rec == tk[t].c) {
    int b = -1; for (int j = 0; j < NB; j++) if (bt[j].task == t && bt[j].node == i) b = j;
    if (b < 0 && tk[t].o >= 0 && !ON(NOTIE) && !ON(OVER) && !ON(OPEN) && R[tk[t].o].strangers <= F) continue;
    if (NQ == MAXQ) { puts("too many proofs"); exit(2); }
    pf[NQ++] = (Proof){t, i, b}; }
  for (int p = 0; p < NP; p++) { int c = first[p];                    /* P1 and P2: the first record and the targets of its line are fit */
    budget[p] = R[c].root || (R[c].par >= 0 && nd[node(R[c].org, R[c].par)].tree && R[c].strangers <= F);
    for (int d = 0; d < NR; d++) if (R[d].forged && R[d].pur == p) budget[p] = 1; }
  memset(s, 0, sizeof *s); int spare = ON(CLEAN) || ON(LATE) ? 0 : -F;
  for (int h = 0; h < H; h++) { group[h] = 0; for (int p = 0; p < NP; p++) group[h] |= IN(p, h) << p | (mate[h] ? (h + 1) << 8 : 0); }
  for (int p = 0; p < NP; p++) { int k = 0; EACH(p, h) { Place *q = &s->h[h].p[p];
    if (!ON(BIRTHS) || (p == 0 && !live_root)) q->m = q->l = 1;
    if (p == 0 && !live_root) { char c = pattern ? pattern[k++] : 'a'; if (!c) { fputs("pattern too short\n", stderr); exit(2); }
      if (c == 'a' || c == 'b' || c == 'c') q->node = node(c == 'a' ? NA : NB2, 0), q->val = c == 'a' ? TRUE_SHARE : OTHER, q->ack = 1u << q->node, q->had = c == 'a';
      q->dep = !!strchr("acnp", c), q->kg = c == 'p', spare += c == 'a' || (c == 'x' && !ON(CLEAN));
      if (c == 'x') q->m = q->l = 2, q->x = q->bad = 1; } } }
  if (!live_root) s->g.covered = spare > F, s->g.kg = 3;              /* more than f holders are left after all reads */
}

/* What the adversary can show, and what a host may do on it. */
#define P(S_, H_, P_) (&(S_)->h[H_].p[P_])
static int keys(State *s, int r) { if (r == FALSE_REC) return 99; int n = R[r].strangers; EACH(R[r].pur, h) n += P(s, h, R[r].pur)->x > 0; return n; }
static int counted(State *s, int p) { int n = R[first[p]].strangers; EACH(p, h) n += P(s, h, p)->x == 1 || (!ON(SPLIT) && P(s, h, p)->bad); return n; }
static int faulty(State *s, int p) { int n = R[first[p]].strangers; EACH(p, h) n += P(s, h, p)->bad; return n; }
static int room(int p) { int n = R[first[p]].n; return n - T < (n - 1) / 2 ? n - T : (n - 1) / 2; }
static int agreed(State *s, int p) {                                 /* holders of the key have given to this purpose */
  for (int b = 0; b < NB; b++) if (s->g.ran >> b & 1 && R[tk[bt[b].task].c].pur == p && nd[tk[bt[b].task].src].tree) return 1;
  return 0;
}
static int bound(State *s, int p) { return (budget[p] && (!ON(OPEN) || R[first[p]].root)) || agreed(s, p); }   /* open: from the first gifts on */
static int valid(State *s, int r) {                                  /* B.1: each link key is signed by its party for this purpose */
  if (r == FALSE_REC) return 1;
  EACH(R[r].pur, h) { Place *q = P(s, h, R[r].pur); if (!q->x && (!q->l || (R[r].forged && !ON(NOLINKSIG)))) return 0; }
  return !R[r].twin || keys(s, r) > 0;
}
static int kit(Place *q, int n) { return q->node == n && q->val != DAMAGED && q->m == 1 && q->l == 1 && (!q->bad); }
static int acknowledgements(State *s, int n) {                               /* B.6: acknowledgements of one name by all newcomers */
  int p = R[nd[n].rec].pur, lack = 0; u32 m = 1u << n;
  if (ON(NORECORD)) for (int i = 1; i < NN; i++) if (nd[i].name == nd[n].name) m |= 1u << i;
  EACH(p, h) { int ok = P(s, h, p)->x || P(s, h, p)->ack & m;
    if (ON(ONEMASTER)) for (int k = 0; k < NP; k++) ok |= !!(P(s, h, k)->ack & m);
    lack += !ok; }
  return lack <= ON(MISSING);
}
static int enough(State *s, int o) { return ON(NOGIVERS) || keys(s, o) > F - ON(FGIVERS); }   /* B.6: f + 1 old members sign the task */
static int exists(State *s, int q) {
  Task *t = &tk[pf[q].task]; int g = enough(s, t->o);
  for (int b = 0; b < NB; b++) g |= s->g.ran >> b & 1 && bt[b].task == pf[q].task && (b == pf[q].batch || ON(NOTIE));
  return g && valid(s, t->o) && valid(s, t->c) && acknowledgements(s, pf[q].node);
}
static int sold(State *s, int n) { return valid(s, nd[n].rec) && (enough(s, nd[n].rec) || s->g.sold >> n & 1); }  /* a proof of a move to strangers */
static int sold_source(State *s, int c) {                            /* such a proof from the source of record c */
  if (ON(NOPARENT) || ON(NOPTEST) || R[c].par == FALSE_REC) return 1;
  for (int n = 1; n < NN; n++) if (nd[n].rec == R[c].par && (nd[n].name == R[c].org || ON(NOORIGIN)) && sold(s, n)) return 1;
  return 0;
}
static int lower(int a, int b) { return ON(ANYORDER) ? R[a].pur != R[b].pur : R[a].label < R[b].label + ON(EQORDER); }
static int may_word(State *s, int h, int c, int next) {              /* B.1: an approval for an erasure; next < 0 is a record of strangers */
  if (ON(CARELESS) || R[c].par == FALSE_REC) return 1;
  if (next >= 0 && s->h[h].noted >> R[next].pur & 1) return 1;
  if (R[c].par < 0) return 0;
  int n = R[R[c].par].strangers, p = R[R[c].par].pur;
  EACH(p, k) n += s->h[k].fell || (P(s, k, p)->x && P(s, k, p)->bad) || (next >= 0 ? s->h[k].noted >> R[next].pur & 1 : !!s->g.sold);
  return n > F;
}
static int kept(State *s, int q) {                                   /* added rule: more newcomers than may fail have signed that they stored the proof */
  int p = R[nd[pf[q].node].rec].pur, n = R[first[p]].strangers;
  if (s->g.full >> q & 1) return 1;
  EACH(p, h) n += P(s, h, p)->x || s->h[h].conf >> q & 1;
  return n > room(p) - ON(KEPTLESS);
}
static u32 line(int q) {                                             /* the proofs of the moves that lead to proof q */
  u32 m = 1u << q;
  for (int n = tk[pf[q].task].src, go = 1; n && go;) { go = 0;
    for (int k = 0; k < NQ && !go; k++) if (pf[k].node == n && pf[k].batch >= 0) m |= 1u << k, n = tk[pf[k].task].src, go = 1; }
  return m;
}
static int chain(u32 have, int q, int c) {                           /* added rule: proof q ends a chain from an ancestor of record c */
  if (R[c].root || R[c].label >= R[tk[pf[q].task].c].label + ON(CEQUAL)) return 0;
  for (int k = q; k >= 0;) { Task *t = &tk[pf[k].task];
    for (int a = c; a >= 0; a = R[a].par) if (R[a].par == t->o && R[a].org == t->X) return 1;
    int n = t->src; k = -1;
    for (int j = 0; j < NQ; j++) if (have >> j & 1 && pf[j].node == n) k = j; }
  return 0;
}
enum { BY_NONE, BY_A, BY_SEED, BY_B, BY_SEED_B, BY_C };
static int reach(State *s, u32 have, int h, int p, int q) {          /* by which rule does proof q take place p of host h? */
  Place *x = P(s, h, p); Task *t = &tk[pf[q].task]; int c = x->node ? nd[x->node].rec : first[p], whole = x->node && x->val != DAMAGED;
  if (!IN(p, h) || x->ended || (x->bad && (x->x || !x->node)) || !x->m || x->half) return 0;
  int wait = ON(KEPT) && x->node && !kept(s, q);
  if (whole && x->node == t->src) return wait ? 0 : BY_A;            /* Rule A; a damaged share matches no proof (B.8) */
  if (whole && ON(BYNAME) && nd[x->node].name == t->X) return BY_A;
  if ((!x->node || ON(ABSENTSEED)) && x->l == 1 && t->o >= 0 && R[t->o].pur == p) return BY_SEED;   /* B.6: a nameless seed whose keys the old record lists */
  if (same_source(c, t->c) && lower(c, t->c) && (R[c].org == t->X || ON(NOORIGIN))) {
    if (whole && (ON(BNOWORD) || (ON(FILED) ? x->ew >> pf[q].task & 1 : may_word(s, h, c, t->c))) && (!wait || ON(KEPTOLD))) return BY_B;
    if (!x->node && ON(SEEDSB)) return BY_SEED_B; }
  if (ON(KEPT) && !x->node && !ON(CBARE)) wait = !kept(s, q);
  return ON(RULEC) && !wait && chain(have, q, c) ? BY_C : 0;
}
static int reach_sold(State *s, int h, int p) {                      /* the same for a proof of a move to strangers */
  Place *x = P(s, h, p); int c = x->node ? nd[x->node].rec : first[p], whole = x->node && x->val != DAMAGED;
  if (whole && (sold(s, x->node) || ON(BYNAME))) return BY_A;
  if ((!x->node || ON(ABSENTSEED)) && x->l == 1) for (int n = 1; n < NN; n++) if (R[nd[n].rec].pur == p && sold(s, n)) return BY_SEED;
  if (sold_source(s, c) && whole && (ON(BNOWORD) || may_word(s, h, c, -1))) return BY_B;
  if (sold_source(s, c) && !x->node && ON(SEEDSB)) return BY_SEED_B;
  if (ON(RULEC)) { if (ON(CZERO)) return BY_C; for (int a = c; a >= 0; a = R[a].par) if (!R[a].root && sold_source(s, a)) return BY_C; }
  return 0;
}
static void wipe(Place *x) {        /* B.6: share, name, record, signature and both seeds go in one step, with processes, links and words */
  Place y = {0}; y.m = y.l = 2, y.ended = 1, y.ack = x->ack, y.had = x->had, y.x = x->x, y.bad = x->bad, y.bak = x->bak;
  if (ON(PROCSTAY) && (x->proc || x->kg)) y.proc = x->proc, y.pnode = x->pnode, y.pval = x->pval, y.kg = x->kg, y.dep = x->dep;
  if (ON(LINKSTAY)) y.link = x->link;
  *x = y;
}
static int secret(Place *x) { return x->m == 1 || x->l == 1 || x->l == 3 || (x->node && x->val != DAMAGED) || x->proc || x->link || x->kg; }
static int holders(State *s, int n, int with_keys) { int p = R[nd[n].rec].pur, k = with_keys ? R[nd[n].rec].strangers : 0;
  EACH(p, h) { Place *x = P(s, h, p); k += (kit(x, n) && x->val == TRUE_SHARE && !(with_keys < 0 && x->x)) || (with_keys > 0 && x->x); }
  return k - (with_keys < 0 ? R[nd[n].rec].strangers : 0); }
static u32 at_hand(State *s) {                                       /* proofs that clean hosts store, or that sound holders can sign full again */
  u32 m = 0, bare = 0; for (int h = 0; h < H; h++) m |= s->h[h].held, bare |= s->h[h].copy;
  for (int q = 0; q < NQ; q++) if (bare >> q & 1) { if (holders(s, pf[q].node, 0) > room(R[nd[pf[q].node].rec].pur)) m |= 1u << q;
    if (ON(KEPTLINE) && !ON(BARE)) m |= line(q) & ~(1u << q); }
  return m;
}
static int proved(State *s, int n, int near) {                       /* a clean host stores, or is sending, a proof of the move that made node n */
  if (R[nd[n].rec].root) return 1;
  if (ON(KEPT)) for (int q = 0; q < NQ; q++) if (pf[q].node == n && holders(s, n, 0) > room(R[nd[n].rec].pur)) EACH(R[nd[n].rec].pur, h) if (s->h[h].copy >> q & 1) return 1;
  int c = nd[n].rec, ask = near && R[c].par >= 0 ? member[R[c].pur] | member[R[R[c].par].pur] : -1;
  for (int q = 0; q < NQ; q++) if (pf[q].node == n) for (int h = 0; h < H; h++) {
    if (s->h[h].held >> q & 1 && ask >> h & 1) return 1;
    for (int p = 0; p < NP; p++) if (P(s, h, p)->phase && P(s, h, p)->pq == q) return 1; }
  return 0;
}
static int bridge(State *s, int c, int d) {                          /* known: a clean host knows the hosts of record c and the line of record d */
  for (int h = 0; h < H; h++) if (!s->h[h].gone && (IN(R[R[c].par].pur, h) || (IN(R[c].pur, h) && IN(R[d].pur, h)))) return 1;
  return !ON(KNOWN);
}
static int movable(State *s, int n) {
  if (ON(CUT) && !R[nd[n].rec].root) { int p = R[nd[n].rec].pur, k = 0;   /* the network leaves T holders that have no proof */
    EACH(p, h) k += kit(P(s, h, p), n) && !s->h[h].copy;
    if (k >= T) return 0; }
  return holders(s, n, -ON(BLOCK)) >= T && (ON(UNPROVED) || proved(s, n, ON(NARROWASK)));
}

/* The claims. */
enum { LOSS, KEY, FROZEN, GONE, NAMES_, LINES, FORK, ST_OLD, ST_SEED, ST_KEY, ST_DAMAGED, ST_WORD, ST_NOWORD, ST_BSEED, ST_OLDER, ST_SIDE, ST_HIGHER, CLAIMS };
static const char *claim[] = {"LOSS", "KEY", "FROZEN", "GONE", "NAMES", "LINES", "FORK", "STALE:old-share", "STALE:old-seed", "STALE:other-key", "STALE:damaged",
  "STALE:lower-share-with-word", "STALE:lower-share-no-word", "STALE:lower-seed", "STALE:older", "STALE:side", "STALE:higher"};
static u32 reached;                                                  /* records that were whole after an erasure, a check that the search gets there */
static u32 broken(State *s) {
  u32 out = 0; int lost = 0, whole = 0, moves = 0, fixed = 0;
  for (int h = 0; h < H; h++) for (int p = 0; p < NP; p++) { Place *x = P(s, h, p);
    lost |= x->had && !x->bad && !(kit(x, x->node) && x->val == TRUE_SHARE);
    if (x->ended && x->x != 1 && secret(x)) out |= 1 << GONE; }
  for (int n = 1; n < NN; n++) { int c = nd[n].rec, p = R[c].pur;
    int all_hold = counted(s, p) <= F && holders(s, n, 0) + faulty(s, p) == R[c].n && holders(s, n, 0) > F;
    whole |= all_hold, reached |= (u32)(all_hold && lost) << c;
    moves |= ON(COPIES) && movable(s, n);
    int points = 0; EACH(p, h) points += !P(s, h, p)->bad && P(s, h, p)->node == n && P(s, h, p)->val == TRUE_SHARE;
    fixed |= points > F;
    for (int k = 1; k < n; k++) if (R[nd[k].rec].pur == p && budget[p] && counted(s, p) <= F) { int a = 0, b = 0;
      if (R[c].root) { a = b = keys(s, c); EACH(p, h) if (!P(s, h, p)->x) a += P(s, h, p)->ack >> n & 1, b += P(s, h, p)->ack >> k & 1;
        a = 2 * a > R[c].n + F, b = 2 * b > R[c].n + F; }
      else for (int q = 0; q < NQ; q++) if (exists(s, q)) a |= pf[q].node == n, b |= pf[q].node == k;
      if (a && b) out |= 1 << NAMES_; } }
  if (lost && !whole) out |= 1 << LOSS;
  if (s->g.covered && !fixed) out |= 1 << KEY;
  if (!ON(COPIES)) return out;
  if (s->g.covered && !moves) out |= 1 << FROZEN;
  u32 all = at_hand(s);
  for (int a = 1; a < NN; a++) for (int b = 1; b < a; b++)           /* two sharings sign, and no stored proof or later move ends one of them */
    if (s->g.covered && holders(s, a, 0) && holders(s, b, 0) && holders(s, a, 1) >= T && holders(s, b, 1) >= T) { int cure = 0;
      for (int q = 0; q < NQ; q++) if (all >> q & 1) for (int i = 0, n = a; i < 2; i++, n = b) { int c = nd[n].rec, d = tk[pf[q].task].c;
        cure |= tk[pf[q].task].src == n || (same_source(c, d) && lower(c, d)) || (ON(RULEC) && chain(all, q, c) && bridge(s, c, d)); }
      for (int n = 1; n < NN; n++) if (movable(s, n)) { int k = 0;
        for (int i = 0, e = a; i < 2; i++, e = b) { int c = nd[e].rec;
          k += e == n || (R[c].par == nd[n].rec && R[c].org == nd[n].name) || (ON(RULEC) && ON(LINE) && R[c].par >= 0 && bridge(s, c, nd[n].rec)); }
        cure |= k == 2; }
      if (!cure) out |= 1 << LINES | (movable(s, a) && movable(s, b)) << FORK; }
  for (int h = 0; h < H; h++) { Host *o = &s->h[h]; int busy = o->due || o->dueA;
    for (int p = 0; p < NP; p++) busy |= o->p[p].phase || o->p[p].half;
    if (!busy) for (int q = 0; q < NQ; q++) if (o->held >> q & 1 && pf[q].batch >= 0 && nd[pf[q].node].tree && !ON(KEPT))
      for (int p = 0; p < NP; p++) { Place *x = &o->p[p]; Task *t = &tk[pf[q].task];
        int c = x->node ? nd[x->node].rec : first[p], named = x->node;
        if (!IN(p, h) || x->x || !secret(x) || p == R[t->c].pur || !(R[c].root ? x->dep : agreed(s, p)) || (!x->l && !named)) continue;
        if (p == R[t->o].pur) out |= 1 << (!named ? ST_SEED : x->val == DAMAGED ? ST_DAMAGED : named == t->src ? ST_OLD : ST_KEY);
        else if (R[c].par == t->o && R[c].org == t->X) out |= 1 << (R[c].label > R[t->c].label ? ST_HIGHER : !named ? ST_BSEED :
          x->val == DAMAGED ? ST_DAMAGED : x->ew >> pf[q].task & 1 ? ST_WORD : ST_NOWORD);
        else if (above(c, t->o)) out |= 1 << ST_OLDER;
        else if (R[c].depth <= R[t->o].depth || (!above(t->c, c) && R[c].label < R[t->c].label)) out |= 1 << ST_SIDE; } }
  return out;
}

/* The steps. */
static void (*emit)(State *); static int telling; static char told[96];
static u32 shown(State *s) { u32 m = 0; for (int q = 0; q < NQ; q++) m |= (u32)exists(s, q) << q; return m; }
static u32 full(State *s) { u32 m = shown(s); if (ON(KEPT)) for (int q = 0; q < NQ; q++) if (!kept(s, q)) m &= ~(1u << q); return m; }
static void tidy(State *s) {
  u32 signed_ = 0; for (int h = 0; h < H; h++) signed_ |= s->h[h].conf;
  for (int q = 0; signed_ >> q; q++) if (signed_ >> q & 1 && kept(s, q)) s->g.full |= 1u << q;
  for (int h = 0; h < H; h++) { Host *o = &s->h[h]; o->conf &= ~s->g.full;
    if (ON(KEPT)) o->due = o->dueA = 0;
    if (ON(VOLATILE)) o->held = 0;
    for (int q = 0; o->copy >> q; q++) if (o->p[R[nd[pf[q].node].rec].pur].node != pf[q].node || o->p[R[nd[pf[q].node].rec].pur].bad) o->copy &= ~(1u << q);
    for (int q = 0; q < NQ; q++) if ((o->due | o->dueA) >> q & 1) { int a = 0, all = 0;
      for (int p = 0; p < NP; p++) { int r = reach(s, o->held, h, p, q); a |= r == BY_A, all |= r; }
      if (!all) o->due &= ~(1u << q);
      if (!a) o->dueA &= ~(1u << q); } }
  if (live_root && !s->g.covered) { int n = keys(s, 0), N = R[0].n;   /* B.6: T + f certificates, or all N */
    EACH(0, h) n += !P(s, h, 0)->x && P(s, h, 0)->ack >> node(NA, 0) & 1;
    s->g.covered = s->g.kg & 1 && n >= (T + F < N ? T + F : N); }
}
#define COPY(n, s) State n; memcpy(&n, s, sizeof(Glob) + H * sizeof(Host))
#define STEP(change, ...) do { COPY(n, s); Host *o = &n.h[h]; Place *x = &o->p[p]; (void)x; change; tidy(&n); \
  if (telling) snprintf(told, sizeof told, __VA_ARGS__); emit(&n); } while (0)
static void restart(Host *o) {      /* B.6: a start ends earlier processes and applies the stored proofs */
  for (int p = 0; p < NP; p++) { Place *x = &o->p[p]; x->proc = x->pnode = x->pval = x->link = x->kg = x->phase = x->pq = x->half = 0; }
  o->due = ON(NOSTART) || ON(NARROWSTART) ? 0 : o->held, o->dueA = ON(NARROWSTART) ? o->held : 0;
}
static void write_share(State *s, int h, int p, int y, int v) {      /* B.1: the store; the signature leaves after it; other key generations end */
  Place *x = P(s, h, p); x->node = y, x->val = v, x->had |= v == TRUE_SHARE, x->ack |= 1u << y, x->kg = 0;
  if (x->proc == 2 && x->pnode == y) x->proc = x->pnode = x->pval = 0, x->half *= x->half != H_STORE;
  if (ON(PAIRALONE) && mate[h] && P(s, mate[h] - 1, p)->node == y) P(s, mate[h] - 1, p)->val = JUNK;
  for (int k = 0; k < NP; k++) if (k != p) { Place *z = P(s, h, k); if (!z->node || z->bad) continue;
    if (ON(STOREOVER) && nd[z->node].name == nd[y].name) z->val = v;
    if (ON(ATSTORE) && same_source(nd[z->node].rec, nd[y].rec) && lower(nd[z->node].rec, nd[y].rec)) wipe(z); }
}
static void store(State *s, int h, int p, int y, int v, const char *how) {   /* B.1: one act tests that the seed is there with no name, and writes */
  Place *z = P(s, h, p); int seed = z->l == 1 || ON(UNSEEDED), room_ = !z->node || ON(TWICE) || ON(ABSENT), c = nd[y].rec;
  const char *w = v == TRUE_SHARE || v == OTHER ? "" : v == JUNK ? " (worthless)" : " (false key)";
  if (seed && room_) {
    STEP(write_share(&n, h, p, y, v), "h%d %s %s under r%d%s", h, how, nm[nd[y].name], c, w);
    if (ON(STOREAPART) && !z->half) STEP((x->half = H_STORE, x->proc = 2, x->pnode = y, x->pval = v), "h%d tests its seed for %s under r%d", h, nm[nd[y].name], c);
    if (ON(STORETORN)) STEP((x->node = y, x->val = DAMAGED, restart(o)), "h%d crashes inside the store of %s under r%d", h, nm[nd[y].name], c);
  } else if (z->proc == 2) STEP((x->ack |= ON(RECFAIL) ? 1u << y : 0, x->proc = x->pnode = x->pval = 0), "h%d fails to store %s under r%d", h, nm[nd[y].name], c);
}
static void erase(State *s, int h, int p, int q, int by) {           /* B.6: the one step; the proof is stored in it */
  static const char *rule[] = {"", "Rule A", "a proof from its record", "Rule B", "Rule B for a seed", "Rule C"};
  Place *z = P(s, h, p); u32 add = q < 0 || !ON(COPIES) ? 0 : (ON(LINE) && !ON(BARE) ? line(q) : 1u << q) & (ON(KEPT) && !ON(KEPTOLD) ? full(s) | s->h[h].held : -1), made = 0; int c = z->node ? nd[z->node].rec : first[p];
  char to[24] = "strangers"; if (telling && q >= 0) sprintf(to, "%s under r%d", nm[nd[pf[q].node].name], nd[pf[q].node].rec);
  u8 seen = q >= 0 && ON(SPLIT) && (!ON(KEPT) || kept(s, q)) ? 1 << R[nd[pf[q].node].rec].pur : 0;
  for (int k = 0; k < NQ; k++) if (z->node && pf[k].node == z->node && !ON(LINE)) made |= 1u << k;
  if (!z->node && ON(SEEDAPART)) { STEP(x->half = H_SEED, "h%d finds no name in r%d", h, c); return; }
  if ((z->node || by == BY_C) && ON(PHASE) && !z->phase) {                           /* no further hello, proof and notices go out */
    STEP((x->phase = by, x->pq = q < 0 ? NOPROOF : q, x->ended = ON(NOTICE), n.g.seen |= seen), "h%d bars r%d and sends notices, proof to %s", h, c, to); return; }
  for (int drop = 0; drop <= !!(made & s->h[h].held); drop++)        /* a caller keeps the proof of a name until this step */
    STEP(({ int name = x->node ? nd[x->node].name : 0; wipe(x); o->held = (o->held & ~(drop ? made : 0)) | add; n.g.seen |= seen;
      if (!ON(NARROWSTART)) o->due |= add;
      if (ON(LABELWIDE) && mate[h]) P(&n, mate[h] - 1, p)->m = 2;
      if (ON(ALONG) && name) for (int k = 0; k < NP; k++) if (o->p[k].node && nd[o->p[k].node].name == name && !o->p[k].bad) wipe(&o->p[k]); }),
      "h%d erases its place in r%d by %s, proof to %s%s", h, c, rule[by], to, drop ? ", and drops the older proof" : "");
  if (ON(PROOFAPART)) STEP((wipe(x), restart(o)), "h%d erases its place in r%d and crashes before it stores the proof", h, c);
  if (ON(ERASETORN) && z->node) { STEP((x->val = DAMAGED, o->held |= add, restart(o)), "h%d crashes in r%d after the share is gone", h, c);
    STEP((x->node = x->val = 0, o->held |= add, restart(o)), "h%d crashes in r%d after share and name are gone", h, c); }
  if (ON(SEEDSFIRST) && z->node) STEP((x->m = 2, o->held |= add, restart(o)), "h%d crashes in r%d after the master seed is gone", h, c);
}
static int joins(State *s, int h, int p, int src, int next) {        /* B.1, B.6: a word to join, and the proof of the move that made the name */
  Place *x = P(s, h, p); if (!kit(x, src) || (x->phase && x->proc != 1)) return 0;
  if (ON(CARELESS) && !ON(COPIES)) return 1;
  if (next >= 0 && !ON(CARELESS) && !(s->h[h].noted >> R[next].pur & 1)) return 0;
  if (R[nd[src].rec].root || ON(UNPROVED) || !nd[src].tree) return 1;
  for (int q = 0; q < NQ; q++) if (pf[q].node == src && (ON(COPIES) && !ON(VOLATILE) ? (s->h[h].held | (ON(BARE) ? s->h[h].copy : 0)) >> q & 1 : exists(s, q) && (!ON(KEPT) || kept(s, q)))) return 1;
  return 0;
}
static int expose(State *s, State *n, int h, int control) {          /* B.8: a read counts for each place between the draw of its master seed and its erasure */
  int any = 0;
  for (int p = 0; p < NP; p++) if (IN(p, h)) { Place *x = P(n, h, p);
    if (x->x == 1 && (x->bad || !control)) continue;
    if (x->ended && !ON(ONEMASTER)) { if (!x->x && (x->m == 1 || x->proc || x->kg || (ON(LATEKEYS) && control && !x->l))) { if (x->proc == 2) x->ack |= 1u << x->pnode; x->x = 2, x->proc = x->kg = 0, any = 1; } continue; }
    if (!x->m && !x->node && !ON(ONEMASTER)) continue;
    if (x->bad && !x->node) continue;
    if (control || (R[first[p]].root ? !x->node : !(s->g.seen >> p & 1))) *x = (Place){0}, x->m = x->l = 2, x->bad = 1;
    x->x = 1, any = 1;
    if (bound(s, p) && (counted(n, p) > F + ON(OVER) || (ON(SPLIT) && faulty(n, p) > room(p)))) return -1; }
  return any;
}
static void steps(State *s) {
  u32 have = shown(s), whole = full(s); int h = 0, p = 0, fine = ON(MEM) || ON(RECFIRST) || ON(RECFAIL) || ON(UNSEEDED) || ON(PROCSTAY);
  for (int b = 0; b < NB; b++) if (!(s->g.ran >> b & 1) && !(b && bt[b - 1].task == bt[b].task && !(s->g.ran >> (b - 1) & 1))) {
    Task *t = &tk[bt[b].task]; int r = R[t->o].pur, k[6] = {0}, all = keys(s, t->o), adv = all;   /* B.6, resharing: T members give */
    if (!valid(s, t->o) || !valid(s, t->c)) continue;
    if (nd[t->src].tree && (counted(s, R[t->c].pur) > F || (ON(SPLIT) && faulty(s, R[t->c].pur) > room(R[t->c].pur))) && !ON(NOP2)) continue;
    EACH(r, i) if (joins(s, i, r, t->src, t->c) && !P(s, i, r)->x) k[P(s, i, r)->val]++, all++;
    for (int v = 1; v < 6; v++) if (k[v] && all >= T && k[v] + adv > 2 * F)
      STEP((n.g.ran |= 1u << b, n.g.vals |= (u32)(v == TRUE_SHARE ? t->key ? 0 : 3 : v == OTHER ? 1 : v == JUNK ? 2 : 3) << 2 * b),
        "holders of %s under r%d give to r%d%s", nm[t->X], t->o, t->c, t->key ? "" : " under a false key"); }
  for (int y = 1; y < NN; y++) if ((ON(NOP2) || (ON(SELL) && !nd[y].tree)) && !(s->g.sold >> y & 1)) { int r = R[nd[y].rec].pur, k = 0;
    EACH(r, i) k += joins(s, i, r, y, -1) && !P(s, i, r)->x;
    if (k && k + keys(s, nd[y].rec) >= T) STEP(n.g.sold |= 1u << y, "holders of %s under r%d give to strangers", nm[nd[y].name], nd[y].rec); }
  if (live_root && valid(s, 0) && (R[0].par == ZERO || ON(NOZEROS))) for (int run = 0; run < RUNS; run++) if (!(s->g.kg >> run & 1))
    for (int m = member[0]; m; m = (m - 1) & member[0]) { int k = keys(s, 0), ok = 1;   /* key generation; a seed with a name joins none */
      EACH(0, i) if (m >> i & 1) { Place *z = P(s, i, 0); ok &= z->m == 1 && z->l == 1 && !z->node && !z->x && !z->bad, k++; }
      if (ok && k >= T && __builtin_popcount(m) <= T + F) STEP(({ n.g.kg |= 1 << run; EACH(0, i) if (m >> i & 1) P(&n, i, 0)->kg |= 1 << run, P(&n, i, 0)->dep |= !run; }),
        "key generation opens %s among hosts %x", nm[run + 1], m); }
  for (h = 0; h < H; h++) { Host *o0 = &s->h[h]; int live = 0, mem = o0->held && !ON(KEPT);
    if (h && group[h] == group[h - 1] && !memcmp(o0, o0 - 1, sizeof *o0)) continue;
    for (p = 0; p < NP; p++) live |= IN(p, h) && !o0->p[p].ended && !o0->p[p].bad && (o0->p[p].m || o0->p[p].node),
      mem |= o0->p[p].proc || o0->p[p].link || o0->p[p].kg || o0->p[p].phase || o0->p[p].half;
    p = 0;
    for (int control = 1; control >= !ON(SPLIT) && !ON(CLEAN) && !(ON(LATE) && live); control--) { COPY(n, s); int any = expose(s, &n, h, control);
      if (mate[h] && any >= 0) { int more = expose(s, &n, mate[h] - 1, control); any = more < 0 ? -1 : any | more; if (control) n.h[mate[h] - 1].held = n.h[mate[h] - 1].due = n.h[mate[h] - 1].dueA = 0; }
      if (any < 0 || !(any || (control && (o0->held || (!ON(CARELESS) && !o0->fell) || (ON(KNOWN) && !o0->gone))))) continue;
      if (control) n.h[h].held = n.h[h].due = n.h[h].dueA = 0, n.h[h].fell = !ON(CARELESS), n.h[h].gone = ON(KNOWN);
      tidy(&n); if (telling) sprintf(told, "h%d is %s%s", h, control ? "controlled" : "read", live ? "" : " (free)"); emit(&n); }
    if (ON(LEAVE) && !live && (o0->held || (ON(KNOWN) && !o0->gone))) STEP((o->held = o->due = o->dueA = 0, o->gone = ON(KNOWN)), "h%d leaves", h);
    if (ON(SPLIT) && live && !ON(CLEAN)) { COPY(n, s); int ok = 1;
      for (int k = 0; k < NP; k++) { Place *x = P(&n, h, k); if (!IN(k, h) || x->ended || x->bad || !x->m) continue;
        Place y = {0}; y.m = y.l = 2, y.bad = 1, y.x = x->x, y.ack = x->ack; *x = y; ok &= !bound(s, k) || faulty(&n, k) <= room(k); }
      n.h[h].held = n.h[h].due = n.h[h].dueA = 0; tidy(&n); if (telling) sprintf(told, "h%d loses its disk", h); if (ok) emit(&n); }
    if (mem && (ON(MEM) || ON(PHASE) || ON(COPIES))) STEP(restart(o), "h%d crashes and starts", h);
    for (int q = 0; q < NQ; q++) { int c = nd[pf[q].node].rec; p = R[c].pur; Place *z = P(s, h, p); u32 add = ON(LINE) ? line(q) : 1u << q;
      if (o0->held >> q & 1 && ON(BADREADS) && !ON(KEEP))              /* at a start, a proof that fails is dropped */
        STEP((o->held &= ~(1u << q), restart(o)), "h%d starts, misreads the proof of %s and drops it", h, nm[nd[pf[q].node].name]);
      if (o0->held >> q & 1 && ON(DROPEARLY)) STEP((o->held &= ~(1u << q), o->due &= o->held, o->dueA &= o->held), "h%d drops the proof of %s", h, nm[nd[pf[q].node].name]);
      if (o0->copy >> q & 1 && ON(KEPTDROP)) STEP((o->copy &= ~(1u << q), restart(o)), "h%d starts, misreads its kept proof of %s and drops it", h, nm[nd[pf[q].node].name]);
      if (!ON(COPIES) || !IN(p, h) || !(have >> q & 1) || z->ended || z->bad) continue;
      if (ON(BARE)) add = 1u << q;
      if (!(o0->held >> q & 1) && whole >> q & 1 && !(add & ~whole)) STEP((o->held |= add, o->due |= add, n.g.seen |= ON(SPLIT) ? 1 << p : 0),
        "the caller of h%d keeps the proof of %s under r%d", h, nm[nd[pf[q].node].name], c);   /* B.6: callers keep it and pass it on */
      add = ON(KEPTLINE) && !ON(BARE) ? line(q) & ~(1u << q) : 0;
      if (!ON(KEPT) || !kit(z, pf[q].node) || o0->copy >> q & 1 || add & ~whole) continue;
      STEP((o->copy |= 1u << q, o->conf |= 1u << q), "h%d writes the proof of %s beside its share and signs", h, nm[nd[pf[q].node].name]);
      if (ON(KEPTFIRST) && !((o0->conf | s->g.full) >> q & 1)) STEP((o->conf |= 1u << q, restart(o)), "h%d signs for the proof of %s and crashes before the write", h, nm[nd[pf[q].node].name]); }
    for (p = 0; p < NP; p++) if (IN(p, h)) { Place *z = P(s, h, p); int c = first[p];
      if (z->bad && (z->x || !z->node)) continue;
      if (!ON(CARELESS)) for (int k = 0; k < NP; k++) if (!(o0->noted >> k & 1) && !R[first[k]].root && !z->ended) { int d = first[k], ok;
        ok = k == p ? z->l == 1 : z->node && R[d].par >= 0 && (nd[z->node].rec == R[d].par || ON(NOPARENT) || ON(NOPTEST)) && (nd[z->node].name == R[d].org || ON(NOORIGIN));
        for (int j = 0; j < NP; j++) if (o0->noted >> j & 1 && k != p && !IN(k, h) && same_source(first[j], d) && R[first[j]].label >= R[d].label) ok = 0;
        if (ok && valid(s, d)) STEP(o->noted |= 1 << k, "the caller of h%d approves a %s r%d", h, k == p ? "take in" : "join toward", d); }   /* B.1: noted for good; labels rise */
      if (z->half == H_STORE) STEP(write_share(&n, h, p, z->pnode, z->pval), "h%d writes %s under r%d after the test", h, nm[nd[z->pnode].name], nd[z->pnode].rec);
      if (z->half == H_GIVE || z->half == H_SEED) STEP(({ Place y = *x; wipe(x); x->node = y.node, x->val = y.val; }), "h%d erases both seeds in r%d after the test", h, c);
      if (z->half == H_DRAW) STEP((x->l = 1, x->half = 0), "h%d writes a link seed in r%d after the test", h, c);
      if (z->proc == 2 && !z->half) store(s, h, p, z->pnode, z->pval, "stores");
      for (int run = 0; run < 2; run++) if (z->kg >> run & 1 && (z->l == 1 || ON(UNSEEDED))) store(s, h, p, node(run + 1, 0), run ? OTHER : TRUE_SHARE, "stores");
      if (ON(RESEND) && z->node && !(z->ack >> z->node & 1)) STEP(x->ack |= 1u << x->node, "h%d sends its stored acknowledgement in r%d", h, c);
      if (ON(RESTORE) && !z->bak && z->ack && (!R[c].root || z->ended)) STEP((x->node = x->val = 0, x->m = x->l = x->bak = 1, restart(o)), "h%d gets back the disk that it had before its store in r%d", h, c);
      if (ON(AGAIN) && z->ended && z->m == 2) STEP(x->m = 1, "h%d draws a second master seed for r%d", h, c);
      if (z->ended && !z->phase) continue;
      if (z->phase) { erase(s, h, p, z->pq == NOPROOF ? -1 : z->pq, z->phase); if (z->node) continue; }
      if (!z->m) { int ok = 1;                                        /* B.1: label and master seed in one step; no lower label for one source */
        for (int k = 0; k < NP; k++) if (k != p && IN(k, h) && !R[c].root && !ON(CARELESS) && same_source(first[k], c) && R[first[k]].label >= R[c].label &&
          (o0->p[k].m || o0->noted >> k & 1)) ok = 0;
        if (ok) STEP(x->m = 1, "h%d draws a master seed for r%d", h, c); }
      if (z->m == 1 && (!z->l || (ON(ABSENTDRAW) && z->l == 1)) && !z->half) { int ok = 1;   /* B.1: the link seed, once all keys are learned */
        EACH(p, i) ok &= P(s, i, p)->m > 0;
        if (ok) STEP(x->l = x->l ? 3 : 1, "h%d draws a link seed for r%d%s", h, c, z->l ? " after a failed read" : "");
        if (ok && ON(DRAWAPART)) STEP(x->half = H_DRAW, "h%d finds its master seed for r%d", h, c); }
      if (ON(MEM) && z->m == 1 && !z->proc) STEP((x->proc = 1, x->link = 1), "h%d starts a process and a link in r%d", h, c);
      if (ON(DAMAGE) && z->node && !z->bad) { COPY(n, s); Place *x = P(&n, h, p); x->val = DAMAGED, x->bad = 1, x->proc = x->link = x->had = 0; tidy(&n);
        if (telling) sprintf(told, "the share of h%d in r%d is damaged", h, c);
        if (!bound(s, p) || (ON(SPLIT) ? faulty(&n, p) <= room(p) : counted(&n, p) <= F)) emit(&n); }
      if (!ON(NOGIVE) && (!z->node || ((ON(GIVENAMED) || ON(ABSENTGIVE)) && !R[c].root))) {                  /* B.1: the give-up tests for a name, notes the label and erases in one step */
        if (ON(GIVEAPART) || (ON(DRAWAPART) && z->half)) { if (!z->half) STEP(x->half = H_GIVE, "h%d finds no name in r%d", h, c);
          else if (z->half == H_DRAW) STEP((wipe(x), x->l = 0, x->half = H_DRAW), "h%d gives r%d up", h, c); }
        else if (!z->half || z->half == H_STORE) STEP(({ Place y = *x; wipe(x); x->node = y.node, x->val = y.val; if (y.half) x->half = y.half, x->proc = 2, x->pnode = y.pnode, x->pval = y.pval;
          if (!y.l) x->l = 0; }), "h%d gives r%d up%s", h, c, z->node && !ON(GIVENAMED) ? " after a failed read" : ""); }
      if (ON(COMMAND) && z->node && !R[c].root) STEP(wipe(x), "h%d erases its place in r%d by command", h, c);
      u32 use = have | o0->held;
      for (int q = 0; q < NQ; q++) if (use >> q & 1 && !z->phase && !(ON(LINE) && line(q) & ~(1u << q) & ~(ON(BARE) ? use : whole | o0->held))) { int by = reach(s, use, h, p, q); if (by) erase(s, h, p, q, by); }
      if (z->m && !z->half && !z->phase) { int by = reach_sold(s, h, p); if (by) erase(s, h, p, -1, by); }
      if (ON(FILED) && z->node) for (int t = 0; t < NT; t++) if (!(z->ew >> t & 1) && R[tk[t].c].pur != p && same_source(nd[z->node].rec, tk[t].c) &&
        lower(nd[z->node].rec, tk[t].c) && tk[t].o >= 0 && may_word(s, h, nd[z->node].rec, tk[t].c))   /* the word is filed with the share */
        STEP((x->ew |= 1u << t, o->due |= ON(WORDAPPLIES) ? o->held : 0), "the caller of h%d files a word to erase r%d for r%d", h, c, tk[t].c);
      if (z->m != 1 || z->l != 1 || z->bad || (z->node && !ON(TWICE) && !ON(ABSENT)) || !(ON(CARELESS) || o0->noted >> p & 1)) continue;
      for (int y = 1; y < NN; y++) if (R[nd[y].rec].pur == p && y != z->node) { int can = 0;   /* B.6: 2f + 1 signed gifts on one approved task */
        for (int t = 0; t < NT; t++) if (tk[t].c == nd[y].rec && valid(s, tk[t].o) && valid(s, tk[t].c)) {
          if (keys(s, tk[t].o) > 2 * F) can |= 1 << JUNK;
          for (int b = 0; b < NB; b++) if (bt[b].task == t && bt[b].node == y && s->g.ran >> b & 1)
            can |= 1 << (int[]){TRUE_SHARE, OTHER, JUNK, FALSEKEY}[s->g.vals >> 2 * b & 3] | (keys(s, tk[t].o) > F) << JUNK; }
        for (int v = 1; v < 6; v++) if (can >> v & 1) { store(s, h, p, y, v, "takes gifts and stores");
          if (fine && z->proc != 2 && !z->half) STEP((x->proc = 2, x->pnode = y, x->pval = v, x->ack |= ON(RECFIRST) ? 1u << y : 0),
            "h%d decodes %s under r%d%s", h, nm[nd[y].name], nd[y].rec, ON(RECFIRST) ? " and sends its acknowledgement" : ""); } }
    }
  }
}

/* Breadth-first search. Hosts with the same records are sorted, and host states are stored once. */
static Host *hosts; static Glob *globs; static u32 nh, ng, *hi, *gi, *tab, *parent, count, now; static u64 cap, most = 60000000; static u16 *arena; static int W;
enum { HB = 1 << 18 };
static u64 mix(const void *v, size_t n) { u64 h = 0x9e3779b97f4a7c15u; const u16 *a = v; for (size_t i = 0; i < n / 2; i++) h = (h ^ a[i]) * 0xff51afd7ed558ccdu, h ^= h >> 29; return h; }
static u32 intern(void *base, u32 *n, u32 *index, const void *v, size_t size) {
  for (u32 i = mix(v, size) & (HB - 1);; i = (i + 1) & (HB - 1)) {
    if (!index[i]) { if (*n == 65535) { puts("not ended: too many host states"); exit(3); } memcpy((char *)base + *n * size, v, size); return (index[i] = ++*n) - 1; }
    if (!memcmp((char *)base + (index[i] - 1) * size, v, size)) return index[i] - 1; }
}
static State *from; static u16 *from_k; static size_t HS;
static void pack(State *s, u16 *k) {
  for (int h = 0; h < H; h++) { u16 v = from && !memcmp(&s->h[h], &from->h[h], HS) ? from_k[h] : intern(hosts, &nh, hi, &s->h[h], HS); int i = h;
    for (; i && group[i - 1] == group[h] && k[i - 1] > v; i--) k[i] = k[i - 1];
    k[i] = v; }
  k[H] = intern(globs, &ng, gi, &s->g, sizeof(Glob));
}
static void unpack(u32 i, State *s) { u16 *k = arena + (u64)i * W; for (int h = 0; h < H; h++) memcpy(&s->h[h], (char *)hosts + k[h] * HS, HS); s->g = globs[k[H]]; }
static void add(State *s) {
  u16 k[MAXH + 1]; pack(s, k); u64 i = mix(k, 2 * W) & (cap - 1);
  for (; tab[i]; i = (i + 1) & (cap - 1)) if (!memcmp(arena + (u64)(tab[i] - 1) * W, k, 2 * W)) return;
  memcpy(arena + (u64)count * W, k, 2 * W); parent[count] = now; tab[i] = ++count;
  if (count * 2 > cap) { free(tab); cap *= 2; tab = calloc(cap, 4); arena = realloc(arena, cap * W + 64); parent = realloc(parent, cap * 2 + 8);
    if (!tab || !arena || !parent) { fputs("out of memory\n", stderr); exit(2); }
    for (u32 j = 0; j < count; j++) { for (i = mix(arena + (u64)j * W, 2 * W) & (cap - 1); tab[i]; i = (i + 1) & (cap - 1)); tab[i] = j + 1; } }
}
static u16 *want; static State found; static int got;
static void match(State *s) { u16 k[MAXH + 1]; if (got) return; pack(s, k); if (!memcmp(k, want, 2 * W)) got = 1, memcpy(&found, s, sizeof(Glob) + H * sizeof(Host)), printf("; %s", told); }
static void trace(State s, u32 i) {
  u32 path[200]; int n = 0; for (; i; i = parent[i]) { if (n == 200) abort(); path[n++] = i; }
  printf("%d steps", n); telling = 1, emit = match, from = 0;
  while (n--) { want = arena + (u64)path[n] * W, got = 0; steps(&s); s = found; }
  telling = 0, emit = add; puts("");
}
int main(int argc, char **argv) {
  State s0, s; u32 only = 0, seen = 0, at[CLAIMS];
  if (argc < 4) { fputs("use: search T f runs RECORD... WORD...\n", stderr); exit(2); }
  T = atoi(argv[1]), F = atoi(argv[2]), RUNS = atoi(argv[3]);
  if (RUNS < 0 || RUNS > 8) { fputs("bad runs\n", stderr); exit(2); } setup(&s0, argc, argv);
  for (int i = 4; i < argc; i++) { if (!strncmp(argv[i], "max:", 4)) most = atol(argv[i] + 4);
    for (int c = 0; c < CLAIMS; c++) if (!strncmp(argv[i], "only:", 5) && !strcmp(argv[i] + 5, claim[c])) only |= 1 << c; }
  HS = 24 + NP * sizeof(Place), W = H + 1, cap = 1 << 16, tab = calloc(cap, 4), arena = malloc(cap * W + 64), parent = malloc(cap * 2 + 8);
  hosts = malloc(65536 * sizeof(Host)), globs = malloc(65536 * sizeof(Glob)), hi = calloc(HB, 4), gi = calloc(HB, 4);
  memset(&s, 0, sizeof s); emit = add; tidy(&s0); add(&s0);
  for (now = 0; now < count && count < most; now++) { unpack(now, &s); u32 b = broken(&s) & ~seen;
    for (int c = 0; c < CLAIMS; c++) if (b >> c & 1) at[c] = now;
    seen |= b; if (only && (seen & only) == only) break;
    u16 k[MAXH + 1]; memcpy(k, arena + (u64)now * W, 2 * W); from = &s, from_k = k; steps(&s); }
  printf("%s %u", now == count ? "ended" : only && (seen & only) == only ? "stopped" : "cut", count);
  for (int c = 1; c < NR; c++) if (reached >> c & 1) printf(" r%d", c);
  puts("");
  for (int c = 0; c < CLAIMS; c++) if (seen >> c & 1 && (!only || only >> c & 1)) printf("%s ", claim[c]), trace(s0, at[c]);
  return 0;
}
