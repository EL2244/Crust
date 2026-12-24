/* Exhaustive search of the rules on old shares of majority, packed and helped Moulin. erasure-majority.py compiles and runs this file.
 *
 * Use: search FORM T f faults runs grain LAYOUT [word ...]
 * FORM is majority or helped. LAYOUT lists the committees by rising order, as in F012,M3456, and digits are hosts.
 * F holds key X with all marks and its file at each of its hosts, E the same for a second key, G generates a key,
 * L has taken X from K0 with all marks, and nobody holds its file yet, M is named for X (or for a key that G makes), N for the second key, and Y for a key of the adversary.
 * A target with fewer than T lines stands for one whose other lines always take part, and it gets no file.
 * "faults" bounds the reads, losses and failed reads in all (9: no bound but f and g), and "runs" the runs that pass toward one committee.
 * Grain 2 plays each step of the text apart and cuts it after each write. Grain 1 joins an approval to its task and
 * erases a place in one step. Grain 0 also joins a store to its echo, a file to its erasures and the dealers' tasks to the run, and cuts no step.
 * A word is a setting, a reading of the text, an added clause or a control. only:CLAIM stops at the first break of CLAIM.
 * Settings. drawn-at-start: all keys stand at the start, so an early loss or read spoils later places too. batches: batches live in memory before a file is signed.
 *   users: a first user takes a generated key on T reports, and FROZEN counts from then. damage: a single share or key is lost for good.
 *   leading-only: g binds only committees whose first file had the highest order. sound-from-file: a read is a fault up to the first file.
 *   approvals-apart: an approval to take and its task are two steps at each grain. limits: give-ups that erase nothing are played too.
 *   batch-needs-hedge: a place whose keys were erased joins no batch. Without it such a place still signs, which only helps the adversary.
 *   hosts-show-no-file: a held file still bars lower places, and FROZEN does not count on reading it.
 * Readings. file-over: a file is written over the held one, and a cut write leaves none, or with torn-file-bars one that refuses all acts on the key.
 *   file-unread, record-unread, binding-unread: a part that fails to read counts as absent. ended-at-give-up: a place counts as ended once a
 *   give-up found no share. stale-after-read: STALE also counts a place that is read later and then dealt to. ledger-takes-old: the free old
 *   description of a word enters the ledger. find-by-run-too: a host also retires where it holds only an approval or a run on the key.
 *   record-before-binding: an approval to take writes the record first.
 * Added clauses. M: operators keep and show a tested file on their committee; a host takes a file, and a first user a key, only after more than g
 *   lines said that they keep one; the file of an approval is not taken. With words-by-link-key a read line speaks for itself, and words-f-more
 *   asks for f more. vouch: a place with its share writes the mark on tags of f + 1 marked places. S2: a give-up also erases keys that are
 *   bound to nothing. S3: a key generation stores only where no record stands. bind-at-draw, record-at-draw, equal-file-not-written
 *   and store-replaces-record do what they say.
 * A control drops, splits or reorders the clause that it names. second-key-known gives the adversary the key of a second key generation.
 * any-key-retires also erases a share of another key, give-up-split tests for a share before it ends runs, and record-at-draw also binds
 * and makes the held test. Under no-take-at-approval, file-needs-share and file-alone-is-dropped a file that the text would store counts as stored.
 * The held test is "none of this key has an order above" in Table B.
 * "11.3" is rule 3 of section 11 of specs/moulin-majority.md. A and B are the tables in section 11 of proofs/moulin-majority.md. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WORDS(W) /* settings */ \
  W(EARLY_DRAW, "drawn-at-start") W(BATCH, "batches") W(LEADING, "leading-only") W(USERS, "users") W(DAMAGE, "damage") W(BY_FILE, "sound-from-file") W(LIMITS, "limits") W(NO_READ, "no-reads") W(APART, "approvals-apart") W(HEDGE, "batch-needs-hedge") W(NO_SHOW, "hosts-show-no-file") \
  /* readings */ \
  W(OVER, "file-over") W(TORN, "torn-file-bars") W(A_FILE, "file-unread") W(A_REC, "record-unread") W(A_BIND, "binding-unread") W(LOOSE, "ended-at-give-up") W(WILL, "stale-after-read") \
  W(POISON, "ledger-takes-old") W(BY_RUN, "find-by-run-too") W(REC_BIND, "record-before-binding") \
  /* added clauses */ \
  W(M, "M") W(LINK, "words-by-link-key") W(MORE, "words-f-more") W(VOUCH, "vouch") W(REC_DRAW, "record-at-draw") \
  W(BIND_DRAW, "bind-at-draw") W(STORE_REC, "S3") W(KEEP_EQ, "equal-file-not-written") W(DRAWN, "S2") W(REC_OVER, "store-replaces-record") \
  /* controls */ \
  W(NO_MARK, "no-mark") W(ECHO_FIRST, "echo-first") W(NO_NAME, "echo-without-name") W(TWICE, "store-replaces-share") W(ANY_ORDER, "any-order-retires") \
  W(EQ_RETIRES, "equal-order-retires") W(ANY_KEY, "any-key-retires") W(GIVE_SHARE, "give-up-erases-share") W(GIVE_SPLIT, "give-up-split") \
  W(GIVE_RUNS, "give-up-keeps-runs") W(GIVE_APPR, "give-up-keeps-approvals") W(AFTER_GIVE, "approve-after-give-up") W(ONCE, "give-up-ends-once") W(GIVE_REC, "give-up-record-first") W(NO_KEY, "store-without-key") \
  W(REC_FIRST, "record-first") W(SHARE_FIRST, "share-first") W(BY_SHARE, "find-by-share") W(NO_REPEAT, "no-repeat-at-start") W(EARLY, "acts-during-start") \
  W(NF_APPR, "no-held-test-at-approval") W(NF_TASK, "no-held-test-at-task") W(NF_WRITE, "no-held-test-at-write") W(KEEP_RUNS, "retire-keeps-runs") \
  W(KEEP_BATCH, "retire-keeps-batches") W(KEEP_APPR, "retire-keeps-approvals") W(THIS_KEY, "retire-ends-this-key-only") W(LOWER, "lower-file-replaces") \
  W(NO_TAKE, "no-take-at-approval") W(REC_STORE, "record-at-store") W(UNTESTED, "source-file-untested") W(EQUAL, "equal-orders") \
  W(NO_HIGHER, "order-untested") W(MIXED, "naming-serves-two-keys") W(OTHER, "other-share-erased") W(REC_ANY, "record-untested") \
  W(REUSE, "keys-reused") W(NO_BIND, "no-binding") W(ALL_KEYS, "erase-unbound-keys") W(LEAVE, "leave-with-share") \
  W(TIMER, "timer-erases-unmarked") W(STORE_SPLIT, "store-split") W(TAKE_SPLIT, "take-split") W(APPR_SPLIT, "approval-split") \
  W(TASK_SPLIT, "task-split") W(DROP_FILE, "file-alone-is-dropped") W(EARLY_SOUND, "early-read-is-sound") W(G_MORE, "one-more-fault") \
  W(G_BY_T, "g-from-T") W(KNOWN, "second-key-known") W(JUNK, "keep-any-file") W(FEWER, "one-word-fewer") W(NEEDS_SHARE, "file-needs-share") W(A_SHARE, "unread-share-is-absent") \
  W(M_TAKES, "approval-takes-without-words")
#define AS_ENUM(a, b) a,
#define AS_TEXT(a, b) b,
enum { WORDS(AS_ENUM) NWORDS };
static const char *words[] = { WORDS(AS_TEXT) };
static char on[NWORDS];
#define ON(x) on[x]

enum { MAXK = 4, MAXH = 9, Y = 3, NONE = 0, UP = 1, CUT = 2, WIPED = 3 };
typedef struct {
  /* disk: ML-KEM key and hedge, binding, record, share (run + 1), a share whose hash fails for good, mark */
  uint64_t keys : 2, bound : 3, rec : 2, share : 2, dmg : 1, mark : 1;
  /* memory: approval to make or take, stage in each run (1 joined, 2 stored, 3 echoed), approval to give, dealing, batch, steps of an erasure */
  uint64_t appr : 1, asrc : 2, aname : 1, akey : 2, live : 4, give : 3, deal : 4, batch : 1, owed : 2, ended : 1, giving : 2, pend : 1;
  /* notes that only the adversary's powers and the claims read */
  uint64_t echo : 2, exposed : 1, faulty : 1, sent : 2, cand : 2, done : 1, said : 2;
} Place;
typedef struct { uint32_t f1 : 4, f2 : 4, fy : 3, had1 : 3, had2 : 3, starting : 1, given : 4, poison : 1, pend : 6; } Disk;
typedef struct { Place p[MAXK]; Disk d; } Host;
typedef struct { uint16_t begun : 1, key : 2, src : 2, name : 1, moved : 1, file : 1, tru : 1; } Run;
typedef struct { Run r[MAXK][2]; uint8_t tr[MAXK], hi[3], used, faults, late, marked; Host h[MAXH]; } State;

enum { LOSS, STALE, GONE, FROZEN, NAMES, LINES, NCLAIMS, GIVEN_SIGNS = NCLAIMS, LATE_STORE, STALLED, UNBOUND, DAMAGED, NALL };
static const char *claims[] = { "LOSS", "STALE", "GONE", "FROZEN", "NAMES", "LINES", "GIVEN-SIGNS", "LATE-STORE", "STALLED", "UNBOUND", "DAMAGED" };
static int event;         /* claims that a step breaks, and limits that it shows */
static int helped, T, F, TP, FAULTS, RUNS, GRAIN, K, H, only = -1;
static int kind[MAXK], member[MAXK], size[MAXK], ord[MAXK], gkey[MAXK][2], slot[MAXH][MAXK], mask[MAXH];
#define IN(k, h) (member[k] >> (h) & 1)
#define EACH(k, h) for (int h = 0; h < H; h++) if (IN(k, h))
#define AT(h, k) for (int k = 0; k < K; k++) if (IN(k, h))
#define P(s, x, k) ((s)->h[x].p[k])
#define KEYS(s, h, k) P(s, h, slot[h][k])          /* the place that holds the keys which k lists for h */
#define LIVE(p, r) ((p).live >> (2 * (r)) & 3)
#define SET(p, r, v) ((p).live = ((p).live & ~(3u << (2 * (r)))) | (unsigned)(v) << (2 * (r)))
static int G(int k) { return size[k] - (ON(G_BY_T) ? T : TP) + ON(G_MORE); }      /* g = N - T+ */

/* A held file of key 1 or 2 is 1 + 2 * committee + name, or 15 if it is torn and bars all orders. Of key Y only the order counts. 0 means none. */
static int code(const State *s, int h, int key) { return key == 1 ? s->h[h].d.f1 : key == 2 ? s->h[h].d.f2 : s->h[h].d.fy; }
static int order(int key, int c) { return key == Y || !c ? c : c == 15 ? 7 : ord[(c - 1) / 2]; }
static int held(const State *s, int h, int key) { return key ? order(key, code(s, h, key)) : 0; }
static int had(const State *s, int h, int key) { return key == 1 ? s->h[h].d.had1 : s->h[h].d.had2; }
static void put(State *s, int h, int key, int c) { if (key == 1) s->h[h].d.f1 = c; else if (key == 2) s->h[h].d.f2 = c; else s->h[h].d.fy = c; }
static void note(State *s, int h, int key, int o) {     /* section 11 of the proof file: a host holds a file once it has stored it */
  if (key == Y) return;
  if (o > had(s, h, key)) { if (key == 1) s->h[h].d.had1 = o; else s->h[h].d.had2 = o; }
  if (o > s->hi[key]) s->hi[key] = o;
}
static int sharekey(const State *s, int h, int k) { return P(s, h, k).share ? s->r[k][P(s, h, k).share - 1].key : 0; }
static int haskeys(const State *s, int h, int k) { int x = KEYS(s, h, k).keys; return x == UP || x == CUT; }
static int secret(const State *s, int h, int k) { Place p = P(s, h, k); return haskeys(s, h, k) || p.share || p.live || p.deal || p.batch || (p.pend && ON(STORE_SPLIT)); }
static int above(const State *s, int h, int key, int k) { return held(s, h, key) > ord[k]; }      /* B, each approval, task and write on a key */
static int filed(const State *s, int k) { return s->r[k][0].file || s->r[k][1].file; }
static int covered(const State *s, int k) { return s->tr[k] != Y; }
static int count(const State *s, int k, int faulty) { int n = 0; EACH(k, h) n += faulty ? P(s, h, k).faulty : P(s, h, k).exposed; return n; }
static int top(const State *s, int key) { int o = 0; for (int k = 0; k < K; k++) for (int r = 0; r < 2; r++) if (s->r[k][r].file && s->r[k][r].key == key && ord[k] > o) o = ord[k]; return o; }
/* At most g places of a committee are faulty once it has a file or its key is in use. Under leading-only this binds the committees whose first file led. */
static int bounded(const State *s, int k) {
  if (kind[k] == 'G' && s->used & (1 << gkey[k][0] | 1 << gkey[k][1])) return 1;
  return filed(s, k) && !(s->late >> k & 1);
}
static int within(const State *s) {
  for (int k = 0; k < K; k++) {
    if (covered(s, k) && count(s, k, 0) > F) return 0;
    if (bounded(s, k) && count(s, k, 1) > G(k)) return 0;
  }
  return 1;
}

static void emit(State *n, const char *fmt, ...);
static const char *kn(int key) { return key == 1 ? "X" : key == 2 ? "X'" : "Y"; }
static const char *fn(int key, int c) { static char b[24]; if (key == Y) sprintf(b, "of Y at order %d", c); else sprintf(b, "on K%d%s", (c - 1) / 2, (c - 1) % 2 ? "b" : ""); return b; }
static int spend(State *n) { if (FAULTS == 9) return 1; if (n->faults >= FAULTS) return 0; n->faults++; return 1; }
static int busy(const State *s, int h) { return s->h[h].d.starting && !ON(EARLY); }       /* B, start: it retires before any other step */
static int readable(const State *s, int h, int k) { return P(s, h, k).share && !P(s, h, k).dmg; }
static int shared(int a, int b) { for (int h = 0; h < H; h++) if (IN(a, h) && IN(b, h) && slot[h][a] == slot[h][b]) return 1; return 0; }
static int barred(const State *s, int h, int k) { return s->h[h].d.given >> k & 1 && !ON(AFTER_GIVE); }   /* A, approve a resharing: not given up */

/* The rule M: operators of more than g lines of c say that they keep a file on c. A faulty line may lie. */
static int heard(const State *s, int c) {
  int n = 0;
  EACH(c, j) n += P(s, j, c).said || P(s, j, c).faulty || (ON(LINK) && P(s, j, c).exposed);
  return n > G(c) + (ON(MORE) ? F : 0) - ON(FEWER);
}
/* 11.3: approvals, runs, batches and phases on a description end. key 0 means of any key. */
static void end(State *n, int h, int k, int key, int appr, int runs, int batch) {
  Place *p = &P(n, h, k);
  int mine = !key || sharekey(n, h, k) == key;
  if (appr && (!key || p->akey == key) && !p->pend) p->appr = p->asrc = p->aname = p->akey = 0;
  if (appr && mine) p->give = 0;
  if (runs) for (int r = 0; r < 2; r++) if (!key || n->r[k][r].key == key) SET(*p, r, 0);
  if (runs && mine) p->deal = 0;
  if (batch && mine) p->batch = 0;
}
static int holds_run(const State *s, int h, int k, int key) {
  Place p = P(s, h, k);
  if (p.appr && p.akey == key) return 1;
  for (int r = 0; r < 2; r++) if (LIVE(p, r) && s->r[k][r].key == key) return 1;
  return 0;
}
/* B, take a key file: descriptions to retire. 11.3 finds them by the record. */
static int found(const State *s, int h, int k, int key, int c, int norec) {
  Place p = P(s, h, k);
  int o = order(key, c), other = key == Y || (c - 1) / 2 != k;
  if (!c || c == 15 || !(ord[k] < o || (other && ((ON(ANY_ORDER) && p.share) || (ON(EQ_RETIRES) && ord[k] == o))))) return 0;
  if (ON(BY_SHARE)) return readable(s, h, k) && sharekey(s, h, k) == key;
  if (ON(BY_RUN) && holds_run(s, h, k, key)) return 1;
  return k != norec && p.rec && (p.rec == key || ON(ANY_KEY));
}
static void look(State *n, int h, int key, int norec) { AT(h, k) if (found(n, h, k, key, code(n, h, key), norec)) P(n, h, k).owed = key; }
/* A crash clears memory. 11.3: a party repeats this rule first at each start. */
static void crash(State *n, int h, int nofile, int norec) {
  AT(h, k) { Place *p = &P(n, h, k); p->pend = 0; end(n, h, k, 0, 1, 1, 1); p->owed = p->ended = p->giving = 0; }
  n->h[h].d.pend = 0;
  if (!ON(NO_REPEAT)) for (int key = 1; key <= Y; key++) if (key != nofile) look(n, h, key, norec);
  n->h[h].d.starting = 1;
}
/* One step of an erasure, in the order keys, share, record. Gives what it did. */
static int nobind, noshare;     /* the binding or the share fails to read in this act, and reads as absent */
static int mykeys(const State *s, int h, int k) { return haskeys(s, h, k) && !nobind && (KEYS(s, h, k).bound == k + 1 || ON(ALL_KEYS) || ON(NO_BIND)); }
static int foreign(const State *s, int h, int k) { return readable(s, h, k) && sharekey(s, h, k) != P(s, h, k).owed && !ON(OTHER) && !ON(ANY_KEY); }
static const char *erase(State *n, int h, int k, int cut, int unread) {
  Place *p = &P(n, h, k);
  if (foreign(n, h, k) && !unread) {                       /* 11.3: a share of another key stays. A damaged share is erased too. */
    if (cut) return 0;
    end(n, h, k, p->owed, 1, 1, 1); p->owed = p->ended = 0; return "keeps the share of another key";
  }
  if (!p->ended) { end(n, h, k, ON(THIS_KEY) ? p->owed : 0, !ON(KEEP_APPR), !ON(KEEP_RUNS), !ON(KEEP_BATCH)); p->ended = 1; return "ends runs"; }
  const char *did = 0, *seq = ON(REC_FIRST) ? "rks" : ON(SHARE_FIRST) ? "skr" : "ksr";
  for (; *seq && !did; seq++)
    if (*seq == 'k' && mykeys(n, h, k)) { KEYS(n, h, k).keys = cut ? CUT : WIPED; did = "erases the keys"; }
    else if (cut && ((*seq == 's' && p->share) || (*seq == 'r' && p->rec))) return 0;
    else if (*seq == 's' && p->share) { p->share = p->mark = p->dmg = 0; did = "erases the share"; }
    else if (*seq == 'r' && p->rec) { p->rec = 0; did = "erases the record"; }
  if (cut) return did;
  if (!mykeys(n, h, k) && !p->share && !p->rec) { p->owed = p->ended = 0; p->done = 1; }   /* 11.3: the place is retired */
  return did ? did : "finds nothing";
}
static void settle(State *n, int h) { if (GRAIN == 0) AT(h, k) while (P(n, h, k).owed && erase(n, h, k, 0, 0)); }
/* B, take a key file. Gives 0 if the file is not stored. lower: the held file reads as absent. */
static int knows(const State *s, int h, int key, int whole) {     /* its key is that of a share, record, approval, run or held file */
  AT(h, k) if ((readable(s, h, k) && sharekey(s, h, k) == key) || ((whole || !ON(NEEDS_SHARE)) && (P(s, h, k).rec == key || holds_run(s, h, k, key)))) return 1;
  return code(s, h, key) && (whole || !(ON(DROP_FILE) || ON(NEEDS_SHARE)));
}
static int admits(const State *s, int h, int key, int c, int lower) {
  int o = order(key, c), old = held(s, h, key);
  if (!lower && !ON(LOWER) && (old > o || (old == o && ON(KEEP_EQ)))) return 0;             /* stored unless one of higher order is held */
  return 1;
}
static void write_file(State *n, int h, int key, int c, int norec) {
  put(n, h, key, c); note(n, h, key, order(key, c));
  look(n, h, key, norec); settle(n, h);
}
/* The write of a file ends whole or cut. A cut write beside the held file is a crash before it. */
static void file_ends(const State *s, int h, int key, int c, const char *what) {
  State n = *s; write_file(&n, h, key, c, -1); emit(&n, "h%d %s %s", h, what, fn(key, c));
  if (ON(A_REC)) AT(h, k) if (found(s, h, k, key, c, -1)) { n = *s; if (spend(&n)) { write_file(&n, h, key, c, k); emit(&n, "h%d %s %s, and the record of K%d fails to read", h, what, fn(key, c), k); } }
  if (ON(OVER) && GRAIN && code(s, h, key)) { n = *s; put(&n, h, key, ON(TORN) && key != Y ? 15 : 0); crash(&n, h, 0, -1); emit(&n, "h%d %s %s, and a crash cuts the write over the held file", h, what, fn(key, c)); }
}
static void take(const State *s, int h) {
  State n;
  if (s->h[h].d.pend) { int c = s->h[h].d.pend; n = *s; n.h[h].d.pend = 0; file_ends(&n, h, c >> 4, c & 15, "writes the file"); }
  for (int key = 1; key <= Y; key++) if (knows(s, h, key, 1)) for (int c = 1; c <= (key == Y ? K + 1 : 2 * K); c++) {
    if (key == Y ? c == 1 : !(s->r[(c - 1) / 2][(c - 1) % 2].file && s->r[(c - 1) / 2][(c - 1) % 2].key == key)) continue;
    if (ON(M) && key != Y && !heard(s, (c - 1) / 2)) continue;
    if (!knows(s, h, key, 0)) { n = *s; note(&n, h, key, order(key, c)); emit(&n, "h%d drops the file %s", h, fn(key, c)); }
    else if (admits(s, h, key, c, 0)) {
      if (ON(TAKE_SPLIT) && !s->h[h].d.pend) { n = *s; n.h[h].d.pend = key << 4 | c; emit(&n, "h%d tests the file %s", h, fn(key, c)); }
      file_ends(s, h, key, c, "takes the file");
    } else if (ON(A_FILE) && admits(s, h, key, c, 1)) { n = *s; if (spend(&n)) file_ends(&n, h, key, c, "fails to read its held file and takes the file"); }
  }
}
static void end_toward(State *n, int h, int t) {          /* B, give up: runs and approvals toward it end */
  if (IN(t, h)) { Place *p = &P(n, h, t); if (!ON(GIVE_APPR) && !p->pend) p->appr = p->asrc = p->aname = p->akey = 0; if (!ON(GIVE_RUNS)) p->live = 0; }
  AT(h, k) { Place *p = &P(n, h, k); if (p->give == t + 1 && !ON(GIVE_APPR)) p->give = 0; if (p->deal && (p->deal - 1) / 2 == t && !ON(GIVE_RUNS)) p->deal = 0; }
}
static const char *give_step(State *n, int h, int k, int cut) {
  Place *p = &P(n, h, k), *q = &KEYS(n, h, k);
  if (p->giving == 1) {                                   /* 11.3: one step tests for a share, ends runs again and erases the keys */
    if (p->share && !noshare && !ON(GIVE_SHARE) && !ON(GIVE_SPLIT)) {
      p->giving = 0;
      if (kind[k] == 'G' && !cut) EACH(k, j) if (P(n, j, k).done && !P(n, j, k).exposed) event |= 1 << STALLED;
      if (p->dmg && !cut) event |= 1 << DAMAGED;
      return cut ? 0 : "finds a share and keeps all";
    }
    if (!ON(ONCE)) end_toward(n, h, k);
    int mine = haskeys(n, h, k) && (mykeys(n, h, k) || (ON(DRAWN) && (!q->bound || nobind)));    /* B: the keys that are bound to it */
    if (cut && !mine) return 0;
    if (mine) q->keys = cut ? CUT : WIPED;
    if (ON(GIVE_SHARE) && !cut) p->share = p->mark = p->dmg = 0;
    p->giving = 2;
    if (p->rec || cut) return mine ? "erases the keys" : "has no bound keys";
  }
  if (cut) return 0;
  int rec = p->rec;
  p->rec = p->giving = 0;
  if (!haskeys(n, h, k) || (ON(LOOSE) && !p->share)) p->done = 1;                       /* 11.3: counts until keys and record are so erased */
  if (haskeys(n, h, k)) event |= 1 << UNBOUND;
  return rec ? "erases the record" : haskeys(n, h, k) ? "finds no bound keys and no record" : "erases the keys";
}

/* Section 2, Admit, at a new party. Gives 0 if the task is refused. */
static int joins(State *n, int h, int k, int r, int tested) {
  Place *p = &P(n, h, k); Run *u = &n->r[k][r];
  if (!p->appr || u->moved || LIVE(*p, r) || KEYS(n, h, k).keys != UP) return 0;
  if (!tested && ((p->share && !ON(TWICE)) || (above(n, h, p->akey, k) && !ON(NF_TASK)))) return 0;      /* Admit 2 and 4; 11.3 */
  int key = p->akey ? p->akey : gkey[k][r];
  if (!key) return 0;
  if (u->begun && (u->key != key || u->src != p->asrc || u->name != p->aname)) return 0;
  u->begun = 1; u->key = key; u->src = p->asrc; u->name = p->aname;
  p->appr = p->asrc = p->aname = p->akey = 0; SET(*p, r, 1);                              /* Admit 5: it spends the approval */
  return 1;
}
static int deals(State *n, int h, int k, int r) {          /* Admit 4 at an old party */
  Place *p = &P(n, h, k); int t = p->give - 1, key = sharekey(n, h, k); Run *u = &n->r[t][r];
  if (u->moved || p->deal || !readable(n, h, k) || KEYS(n, h, k).keys != UP || (above(n, h, key, k) && !ON(NF_TASK))) return 0;
  if (u->begun && (u->key != key || u->src != k || u->name != p->share - 1)) return 0;
  u->begun = 1; u->key = key; u->src = k; u->name = p->share - 1;
  p->give = 0; p->deal = 1 + 2 * t + r;
  return 1;
}
static int played(const State *s, int h, int k) { return P(s, h, k).exposed && P(s, h, k).faulty; }      /* the adversary alone runs such a place */
static void approved(const State *s, int h, int k, const char *what) {
  if (played(s, h, k)) { State n = *s; end(&n, h, k, 0, 1, 0, 0); emit(&n, "h%d %s", h, what); return; }
  if (GRAIN == 2 || ON(APART)) { State n = *s; emit(&n, "h%d %s", h, what); return; }
  for (int r = 0; r < RUNS; r++) { State n = *s; if (joins(&n, h, k, r, 0)) emit(&n, "h%d %s and joins K%d%s", h, what, k, r ? "b" : ""); }
}
/* B, approval to make or to take. Its writes are the binding, the record and the file, in this order. src = k means no source of a covered key. */
static void approve(const State *s, int h, int k, int key, int src, int name, int tested) {
  Place p = P(s, h, k), q = KEYS(s, h, k); State n; char what[128];
  int c = key && key != Y ? 1 + 2 * src + name : 0, other = q.bound && q.bound != k + 1 && !ON(NO_BIND);
  if (key) sprintf(what, key == Y ? "approves to take Y into K%d" : "approves to take %2$s into K%1$d from K%3$d%4$s", k, kn(key), src, name ? "b" : "");
  else sprintf(what, "approves to make a key in K%d", k);
  if (!tested) {
    if (q.keys != UP || (other && !ON(A_BIND)) || (p.share && !ON(TWICE))) return;       /* B: it is bound to no other description; no share stands */
    if (p.rec && (p.rec != key || !key) && !ON(REC_ANY)) return;                          /* B, record: none stands, or it names this key */
    if (c && !s->r[src][name].file && !ON(UNTESTED)) return;                              /* B, key file: valid, and its key gives tr */
    if (c && ((ord[src] >= ord[k] && !ON(NO_HIGHER)) || shared(src, k))) return;   /* B, both approvals of a resharing */
  }
  n = *s;
  if (other) { if (!spend(&n)) return; q.bound = 0; strcat(what, ", and the binding fails to read"); }
  if (!tested && above(s, h, key, k) && !ON(NF_APPR)) { if (!ON(A_FILE) || !spend(&n)) return; strcat(what, ", and its held file fails to read"); }
  if (ON(APPR_SPLIT) && !tested) { Place *m = &P(&n, h, k); m->pend = 1; m->akey = key; m->asrc = src; m->aname = name; emit(&n, "h%d tests, then %s", h, what); return; }
  if (key && !n.tr[k] && kind[k] != 'G') n.tr[k] = key;
  P(&n, h, k).pend = 0;
  if (ON(REC_BIND) && key && !q.bound && !p.rec) { State m = n; P(&m, h, k).rec = key; crash(&m, h, 0, -1); emit(&m, "h%d %s, and crashes after the record and before the binding", h, what); }
  if (!q.bound && !ON(NO_BIND)) { KEYS(&n, h, k).bound = k + 1; if (GRAIN == 2 && key && !ON(REC_BIND)) { State m = n; crash(&m, h, 0, -1); emit(&m, "h%d %s, and crashes after the binding", h, what); } }
  if (key && !p.rec && !ON(REC_STORE)) { P(&n, h, k).rec = key; if (GRAIN == 2) { State m = n; crash(&m, h, 0, -1); emit(&m, "h%d %s, and crashes after the record", h, what); } }
  Place *m = &P(&n, h, k); m->appr = 1; m->akey = key; m->asrc = src; m->aname = name;
  if (c && s->r[src][name].file && ON(NO_TAKE)) note(&n, h, key, ord[src]);
  else if (c && s->r[src][name].file && (!ON(M) || ON(M_TAKES)) && admits(&n, h, key, c, 0)) {                       /* B: the file is also taken as below */
    if (ON(OVER) && GRAIN && code(&n, h, key)) { State m = n; put(&m, h, key, ON(TORN) ? 15 : 0); crash(&m, h, 0, -1); emit(&m, "h%d %s, and a crash cuts the write over the held file", h, what); }
    write_file(&n, h, key, c, -1);
  }
  approved(&n, h, k, what);
}
static int exists(const State *s, int key) { for (int k = 0; k < K; k++) for (int r = 0; r < 2; r++) if (s->r[k][r].moved && s->r[k][r].key == key) return 1; return key == Y; }
static int gives(const State *s, int h, int k, int t) {     /* B, approval to give, and both approvals of a resharing */
  int key = sharekey(s, h, k);
  if (!readable(s, h, k) || key == Y || s->h[h].d.poison || (above(s, h, key, k) && !ON(NF_APPR))) return 0;
  if (t == k || kind[t] == 'F' || kind[t] == 'E' || kind[t] == 'L' || barred(s, h, t) || s->tr[t] == Y) return 0;
  EACH(t, j) if (KEYS(s, j, t).keys == NONE) return 0;
  if (!ON(MIXED) && (kind[t] == 'G' || (s->tr[t] && s->tr[t] != key))) return 0;          /* A: tr is that of the naming */
  return !(ord[t] <= ord[k] && !ON(NO_HIGHER)) && !shared(k, t);
}
static void words_of_operator(const State *s, int h, int k) {
  Place p = P(s, h, k); State n;
  int drawn = 1, target = kind[k] != 'F' && kind[k] != 'E' && kind[k] != 'L';
  EACH(k, j) drawn &= KEYS(s, j, k).keys != NONE;
  if (target && KEYS(s, h, k).keys == NONE && !barred(s, h, k))                           /* B, draw keys */
    for (int key = 0; key <= Y; key++) {
      int named = ON(REC_DRAW) && kind[k] != 'G';
      if (named ? !key || (s->tr[k] ? key != s->tr[k] : key == Y || !exists(s, key)) || above(s, h, key, k) : key) continue;
      n = *s;
      if (named) { n.tr[k] = key; P(&n, h, k).rec = key; }
      KEYS(&n, h, k).keys = UP; if (ON(REC_DRAW) || ON(BIND_DRAW)) KEYS(&n, h, k).bound = k + 1;
      emit(&n, "h%d draws keys for K%d", h, k);
    }
  if (p.pend && ON(APPR_SPLIT)) approve(s, h, k, p.akey, p.asrc, p.aname, 1);
  else if (target && drawn && !barred(s, h, k) && !p.appr) {
    if (kind[k] == 'G') approve(s, h, k, 0, k, 0, 0);                                     /* A: to make only on a naming with an empty tr */
    for (int key = 1; key <= Y; key++) {
      if (!ON(MIXED) && (kind[k] == 'G' || (s->tr[k] ? key != s->tr[k] : key == Y))) continue;   /* A: a naming serves one key */
      if (key == Y) approve(s, h, k, key, k, 0, 0);
      else for (int src = 0; src < K; src++) for (int r = 0; r < 2; r++)
        if (src != k && s->r[src][r].moved && s->r[src][r].key == key) approve(s, h, k, key, src, r, 0);
    }
  }
  int key = sharekey(s, h, k);
  if (GRAIN && !p.give && !p.deal && !played(s, h, k))
    for (int t = 0; t < K; t++) if (gives(s, h, k, t)) {
      n = *s; P(&n, h, k).give = t + 1; if (!n.tr[t] && kind[t] != 'G') n.tr[t] = key;
      if (GRAIN == 2) emit(&n, "h%d approves to give from K%d to K%d", h, k, t);
      else for (int r = 0; r < RUNS; r++) { State m = n; if (deals(&m, h, k, r)) emit(&m, "h%d approves to give from K%d and joins K%d%s", h, k, t, r ? "b" : ""); }
    }
  if (target && !p.giving && !p.done && !p.owed && (mykeys(s, h, k) || p.rec || (haskeys(s, h, k) && (ON(DRAWN) || ON(LOOSE) || ON(LIMITS))))
      && (!p.share || ON(GIVE_SHARE) || ON(LEAVE) || ON(LIMITS) || ON(A_SHARE))) {                      /* B, give up, where it can erase anything */
    n = *s; n.h[h].d.given |= 1 << k; P(&n, h, k).giving = 1;
    if (!ON(GIVE_SPLIT)) end_toward(&n, h, k);
    if (ON(GIVE_REC) && p.rec && !p.share) { State m = n; P(&m, h, k).rec = 0; crash(&m, h, 0, -1); emit(&m, "h%d gives K%d up, erases the record and crashes", h, k); }
    for (int part = 0; part < 2; part++) if (part ? ON(A_SHARE) && p.share : ON(A_BIND) && haskeys(s, h, k) && KEYS(s, h, k).bound) {
      State m = n; nobind = !part; noshare = part;
      if (spend(&m)) { while (P(&m, h, k).giving) give_step(&m, h, k, 0); event = 0; nobind = noshare = 0; emit(&m, "h%d gives K%d up, and the %s fails to read", h, k, part ? "share" : "binding"); }
      nobind = noshare = 0;
    }
    if (GRAIN < 2 && !ON(GIVE_SPLIT)) while (P(&n, h, k).giving) give_step(&n, h, k, 0);
    emit(&n, "h%d gives K%d up", h, k);
  }
  if (ON(POISON) && !s->h[h].d.poison) { n = *s; n.h[h].d.poison = 1; emit(&n, "the operator of h%d enters an old description of the largest order", h); }
}
/* B, store, echo and mark. */
static int echoed(const State *s, int h, int k, int r) {
  if (P(s, h, k).exposed) return 1;
  EACH(k, j) if (j != h && !P(s, j, k).exposed && !(ON(NO_NAME) ? P(s, j, k).echo : P(s, j, k).echo >> r & 1)) return 0;
  return 1;
}
static void run_steps(const State *s, int h, int k, int r) {
  Place p = P(s, h, k); Run u = s->r[k][r]; State n = *s; Place *m = &P(&n, h, k);
  int stage = LIVE(p, r), made = u.src == k && (u.key != Y || kind[k] == 'G') && u.key == gkey[k][r]; const char *b = r ? "b" : "";
  if ((GRAIN == 2 || ON(APART)) && p.appr && !p.pend) {
    if (joins(&n, h, k, r, 0)) { if (ON(TASK_SPLIT)) { n = *s; m->pend = 1; emit(&n, "h%d tests a task for K%d", h, k); } else emit(&n, "h%d joins K%d%s", h, k, b); }
    n = *s;
  }
  if (ON(TASK_SPLIT) && p.appr && p.pend) { m->pend = 0; if (joins(&n, h, k, r, 1)) emit(&n, "h%d joins K%d%s", h, k, b); n = *s; }
  if (ON(ECHO_FIRST) && stage == 1 && u.moved && !(p.echo >> r & 1)) { m->echo |= 1 << r; emit(&n, "h%d echoes K%d%s", h, k, b); n = *s; }
  int late = ON(STORE_SPLIT) && p.pend && u.moved && !p.share;
  if ((stage == 1 && u.moved && !p.pend) || late) {
    int unread = 0, ok = late || ((KEYS(s, h, k).keys == UP || ON(NO_KEY)) && (!p.share || ON(TWICE)) && !(made && p.rec && ON(STORE_REC)));
    if (ok && !late && above(s, h, u.key, k) && !ON(NF_WRITE)) ok = unread = ON(A_FILE) && spend(&n);
    if (ok && ON(STORE_SPLIT) && !late) { m->pend = 1; SET(*m, r, 0); emit(&n, "h%d tests its store of K%d%s", h, k, b); }
    else if (ok) {
      m->pend = 0; m->share = r + 1; m->mark = m->dmg = 0; SET(*m, r, 2);
      if ((made || ON(REC_STORE)) && (!p.rec || ON(REC_OVER))) m->rec = u.key;            /* 11.3: in one write with the share in a key generation */
      if (GRAIN == 0 || ON(ECHO_FIRST)) { m->echo |= 1 << r; SET(*m, r, 3); }
      int all = s->hi[u.key == Y ? 0 : u.key] > ord[k];
      EACH(k, j) all &= P(&n, j, k).share == r + 1;
      if (all) event |= 1 << LATE_STORE;
      emit(&n, GRAIN == 0 ? "h%d stores and echoes K%d%s%s" : "h%d stores K%d%s%s", h, k, b, unread ? ", and its held file fails to read" : "");
    }
    n = *s;
  }
  if (stage == 2) { m->echo |= 1 << r; SET(*m, r, 3); emit(&n, "h%d echoes K%d%s", h, k, b); n = *s; }     /* B: after the write is durable */
  if (stage == 3 && p.share == r + 1 && echoed(s, h, k, r) && !(above(s, h, u.key, k) && !ON(NF_WRITE))) {    /* 11.2; B, mark */
    m->mark = 1; SET(*m, r, 0); if (!p.exposed && !ON(BY_FILE)) n.marked |= 1 << k;
    emit(&n, "h%d marks K%d%s", h, k, b);
  }
}

/* Rounds 3 to 6 of Algorithm 14, or a key generation up to its last test: all new parties and T old ones take part or are played. */
static void move(const State *s, int k, int r) {
  Run u = s->r[k][r]; State n = *s; int dealers = 0, honest = 0;
  if (!u.begun || u.moved) return;
  EACH(k, h) if (LIVE(P(s, h, k), r) != 1 && !P(s, h, k).exposed) return;
  if (u.src != k) {
    EACH(u.src, h) {
      Place *p = &P(&n, h, u.src);
      if (!GRAIN && !busy(s, h) && p->share == u.name + 1 && gives(s, h, u.src, k)) { p->give = k + 1; if (!deals(&n, h, u.src, r)) p->give = 0; }
      if (p->deal == 1 + 2 * k + r) { p->deal = 0; honest += !p->exposed; dealers++; } else dealers += p->exposed;
    }
    if (dealers < T) return;                                                              /* Admit 1; helped Moulin deals from T too */
  }
  n.r[k][r].moved = 1; n.r[k][r].tru = u.src == k || (honest && s->r[u.src][u.name].tru);
  if (u.key != Y) EACH(k, h) { if (P(s, h, k).cand >> (u.key - 1) & 1) event |= 1 << STALE; P(&n, h, k).sent |= 1 << (u.key - 1); }
  emit(&n, "K%d%s passes its last test with key %s", k, r ? "b" : "", kn(u.key));
}
static int hedge(const State *s, int h, int k) { return !ON(HEDGE) || KEYS(s, h, k).keys == UP || P(s, h, k).faulty; }     /* section 12: each draw passes through the hedge */
/* 11.2; B, sign a key file. T signers, each played or with its mark, and in helped Moulin T+ holders, who need no mark. */
static void sign(const State *s, int k, int r) {
  Run u = s->r[k][r]; State n = *s; int signers = 0, holders = 0, given = 1;
  if (!u.moved || u.file || u.key == Y || !u.tru) return;
  EACH(k, h) {
    Place p = P(s, h, k);
    int in = readable(s, h, k) && p.share == r + 1 && (ON(BATCH) ? p.batch : !busy(s, h) && hedge(s, h, k) && !(above(s, h, u.key, k) && !ON(NF_TASK)));
    holders += p.exposed || in; signers += p.exposed || (in && (p.mark || ON(NO_MARK)));
    given &= s->h[h].d.given >> k & 1;
  }
  if (signers < T || holders < TP) return;
  if (!filed(s, k) && ON(LEADING) && top(s, u.key) > ord[k]) n.late |= 1 << k;
  if (given) event |= 1 << GIVEN_SIGNS;
  n.r[k][r].file = 1; emit(&n, "the file on K%d%s is signed", k, r ? "b" : "");
}
static void use(const State *s, int k, int r) {            /* A, a first user: T lines on one report. B: a report needs the mark. */
  Run u = s->r[k][r]; State n = *s; int lines = 0;
  if (kind[k] != 'G' || !u.moved || u.key == Y || u.src != k || s->used >> u.key & 1) return;
  EACH(k, h) lines += P(s, h, k).exposed || (P(s, h, k).mark && P(s, h, k).share == r + 1);
  if (lines < T || (ON(M) && !(u.file && heard(s, k)))) return;
  n.used |= 1 << u.key; emit(&n, "a user takes key %s on %d reports", kn(u.key), T);
}
static void faults(const State *s, int h) {
  State n = *s; int any = 0, cost = 0;
  AT(h, k) if (secret(s, h, k) && !P(s, h, k).exposed && !P(s, h, k).done) {             /* a read exposes each live place; before the first mark it is a fault too */
    P(&n, h, k).exposed = any = 1;
    if (!ON(EARLY_SOUND) && !(ON(BY_FILE) ? filed(s, k) : s->marked >> k & 1)) P(&n, h, k).faulty = 1;
  }
  if (any && !ON(NO_READ) && spend(&n)) emit(&n, "h%d is read", h);
  n = *s; any = s->h[h].d.f1 || s->h[h].d.f2 || s->h[h].d.fy;
  AT(h, k) {                                               /* 11.3: a host where a share stands stays. Else it may leave. */
    Place *p = &P(&n, h, k); int live = secret(s, h, k) || p->rec, free = ON(LEAVE) && s->h[h].d.given >> k & 1;
    any |= live; cost |= p->share && !p->faulty && !free;
    if (live && !p->done && !free) p->faulty = 1;
    Place z = { .keys = p->keys ? WIPED : NONE, .echo = p->echo, .exposed = p->exposed, .faulty = p->faulty, .done = p->done, .said = p->said };
    *p = z;
  }
  Disk d = { .given = s->h[h].d.given, .poison = s->h[h].d.poison }; n.h[h].d = d;
  if (any && (!cost || spend(&n))) emit(&n, cost ? "h%d loses its disk" : "h%d leaves", h);
  if (ON(DAMAGE)) AT(h, k) if (readable(s, h, k)) {
    n = *s; P(&n, h, k).dmg = P(&n, h, k).faulty = 1; if (spend(&n)) emit(&n, "the share of h%d in K%d is damaged", h, k);
    n = *s; KEYS(&n, h, k).keys = WIPED; P(&n, h, k).faulty = 1; if (haskeys(s, h, k) && spend(&n)) emit(&n, "h%d loses its keys for K%d", h, k);
  }
}
static void crashes(const State *s, int h) {
  State n; int memory = s->h[h].d.pend;
  AT(h, k) { Place p = P(s, h, k); memory |= p.appr | p.live | p.give | p.deal | p.batch | p.owed | p.giving | p.pend | (p.rec && above(s, h, p.rec, k)); }
  if (memory) { n = *s; crash(&n, h, 0, -1); emit(&n, "h%d crashes", h); }
  if (ON(A_FILE)) for (int key = 1; key <= Y; key++) if (code(s, h, key)) { n = *s; if (spend(&n)) { crash(&n, h, key, -1); emit(&n, "h%d crashes, and at its start the file of %s fails to read", h, kn(key)); } }
  if (ON(A_REC)) AT(h, k) if (P(s, h, k).rec) { n = *s; if (spend(&n)) { crash(&n, h, 0, k); emit(&n, "h%d crashes, and at its start the record of K%d fails to read", h, k); } }
}
static void steps(const State *s) {
  State n; const char *did;
  for (int k = 0; k < K; k++) for (int r = 0; r < RUNS; r++) { move(s, k, r); sign(s, k, r); if (ON(USERS)) use(s, k, r); }
  for (int h = 0; h < H; h++) {
    faults(s, h); crashes(s, h);
    AT(h, k) {
      Place p = P(s, h, k);
      if (p.owed) {
        n = *s;
        if (foreign(s, h, k) && spend(&n)) { while (P(&n, h, k).owed && erase(&n, h, k, 0, 1)); emit(&n, "h%d fails to read its share of K%d and retires K%d", h, k, k); }
        n = *s;
        if (ON(A_BIND) && mykeys(s, h, k) && spend(&n)) { nobind = 1; while (P(&n, h, k).owed && erase(&n, h, k, 0, 0)); nobind = 0; emit(&n, "h%d retires K%d, and the binding fails to read", h, k); }
        n = *s;
        if (GRAIN == 2) {
          if ((did = erase(&n, h, k, 0, 0))) emit(&n, "h%d retires K%d: %s", h, k, did);
          n = *s; if (p.ended && erase(&n, h, k, 1, 0)) { crash(&n, h, 0, -1); emit(&n, "h%d retires K%d: a crash cuts the erasure of the keys", h, k); }
        } else { while (P(&n, h, k).owed && erase(&n, h, k, 0, 0)); emit(&n, "h%d retires K%d", h, k); }
      }
      if (ON(M) && !p.said && !p.done && !p.faulty && filed(s, k) && !heard(s, k)) { n = *s; P(&n, h, k).said = 1; emit(&n, "the operator of h%d keeps the file on K%d", h, k); }
      if (ON(JUNK) && !p.said && !p.done && !p.faulty && filed(s, k)) { n = *s; P(&n, h, k).said = 2; emit(&n, "the operator of h%d keeps a file of Y on K%d", h, k); }
      if (busy(s, h)) continue;
      if (p.giving) {
        n = *s; if ((did = give_step(&n, h, k, 0))) emit(&n, "h%d gives K%d up: %s", h, k, did);
        n = *s; if (p.giving == 1 && GRAIN == 2 && give_step(&n, h, k, 1)) { crash(&n, h, 0, -1); emit(&n, "h%d gives K%d up: a crash cuts the erasure of the keys", h, k); }
      }
      words_of_operator(s, h, k);
      if (played(s, h, k)) continue;
      for (int r = 0; r < RUNS; r++) {
        run_steps(s, h, k, r);
        n = *s; if (p.give && GRAIN == 2 && deals(&n, h, k, r)) emit(&n, "h%d joins K%d%s as a dealer from K%d", h, p.give - 1, r ? "b" : "", k);
      }
      if (!readable(s, h, k)) continue;
      int key = sharekey(s, h, k), low = above(s, h, key, k), tags = 0;
      if (ON(BATCH) && !p.batch && key != Y && hedge(s, h, k) && !(low && !ON(NF_TASK))) { n = *s; P(&n, h, k).batch = 1; emit(&n, "h%d joins a batch of K%d", h, k); }    /* Admit 3 */
      if (ON(TIMER) && !p.mark && !p.live) { n = *s; P(&n, h, k).share = 0; emit(&n, "h%d erases its unmarked share of K%d", h, k); }
      EACH(k, j) tags += j != h && (P(s, j, k).exposed || (P(s, j, k).mark && P(s, j, k).share == p.share));
      if (ON(VOUCH) && !p.mark && !low && tags > F - ON(FEWER)) { n = *s; P(&n, h, k).mark = 1; emit(&n, "h%d marks K%d on the tags of %d marked parties", h, k, tags); }
    }
    if (!busy(s, h)) take(s, h);
  }
}
/* The claims. */
static int sound(const State *s, int h, int k, int r) {    /* a sound place with a true share of this name and its keys */
  Place p = P(s, h, k);
  return !p.faulty && p.share == r + 1 && !p.dmg && s->r[k][r].tru && KEYS(s, h, k).keys == UP;
}
static int can_move(const State *s, int key) {
  for (int k = 0; k < K; k++) for (int r = 0; r < 2; r++) if (s->r[k][r].moved && s->r[k][r].key == key) {
    int dealers = 0, able = 0, marks = 0, file = 0;
    EACH(k, h) if (sound(s, h, k, r) && !above(s, h, key, k)) { able++; dealers += !s->h[h].d.poison; marks += P(s, h, k).mark; }
    EACH(k, h) file |= s->r[k][r].file && P(s, h, k).said == 1 && !P(s, h, k).faulty && !P(s, h, k).done;
    for (int h = 0; h < H; h++) file |= !ON(NO_SHOW) && code(s, h, key) == 1 + 2 * k + r;                 /* B, show a key file */
    if (ON(VOUCH) && marks > F) marks = able;
    if (dealers >= T && (file || (marks >= T && able >= TP))) return 1;
  }
  return 0;
}
static int broken(const State *s) {
  int out = 0, missing = 0, whole = 0;
  for (int k = 0; k < K; k++) {
    if (s->r[k][0].file && s->r[k][1].file) out |= 1 << NAMES;
    for (int r = 0; r < 2; r++) {
      int key = s->r[k][r].key, n = 0;
      if (!s->r[k][r].moved || key == Y) continue;
      EACH(k, h) { Place p = P(s, h, k); n += sound(s, h, k, r); if (!p.faulty && p.echo >> r & 1 && !sound(s, h, k, r)) missing |= 1 << key; }
      if (s->r[k][r].file && ord[k] >= s->hi[key] && n >= TP) whole |= 1 << key;
    }
    EACH(k, h) {
      Place p = P(s, h, k);
      if (p.done && secret(s, h, k)) out |= 1 << GONE;
      if (s->h[h].d.starting || p.owed) continue;
      for (int key = 1; key <= 2; key++) {
        int mine = sharekey(s, h, k) == key, c = code(s, h, key);
        if (had(s, h, key) > ord[k] && !p.exposed && secret(s, h, k) && (mine || p.sent >> (key - 1) & 1)) out |= 1 << STALE;
        if (mine && (had(s, h, key) > ord[k] || (c && (c - 1) / 2 != k && held(s, h, key) == ord[k] && filed(s, k)))) out |= 1 << LINES;
      }
    }
  }
  if (missing & ~whole) out |= 1 << LOSS;
  for (int key = 1; key <= 2; key++) if ((s->used >> key & 1 || (!ON(USERS) && s->hi[key])) && !can_move(s, key)) out |= 1 << FROZEN;
  return out;
}

/* The search: breadth first over whole states, with hosts of equal membership sorted. */
#include <stdarg.h>
enum { CHUNK = 1 << 18, CAP = 40000000 };
static int L, tracing, want, reads;
static uint8_t *arena[CAP / CHUNK + 2], goal[256], last[NALL][256];
static uint64_t *table, tag;
static uint32_t *parent[CAP / CHUNK + 2], slots, total, now, from[NALL];
static int seen, by_step, matched; static State next; static char label[160];
#define AT_(i) (arena[(i) / CHUNK] + (size_t)((i) % CHUNK) * L)
static int width(int h) { return 4 + 6 * __builtin_popcount(mask[h]); }
static void pack(const State *s, uint8_t *b) {
  uint8_t *start[MAXH], t[32];
  memcpy(b, s->r, 4 * K); b += 4 * K;
  *b++ = s->tr[0] | s->tr[1] << 2 | s->tr[2] << 4 | s->tr[3] << 6; *b++ = s->hi[1] | s->hi[2] << 4; *b++ = s->used | s->faults << 4; *b++ = s->late | s->marked << 4;
  for (int h = 0; h < H; h++) {
    start[h] = b; memcpy(b, &s->h[h].d, 4); b += 4;
    AT(h, k) { memcpy(b, &s->h[h].p[k], 6); b += 6; }
    for (int i = h, j = h - 1; j >= 0; j--) if (mask[j] == mask[h]) {
      if (memcmp(start[j], start[i], width(h)) <= 0) break;
      memcpy(t, start[j], width(h)); memcpy(start[j], start[i], width(h)); memcpy(start[i], t, width(h)); i = j;
    }
  }
}
static void unpack(const uint8_t *b, State *s) {
  memset(s, 0, sizeof *s); memcpy(s->r, b, 4 * K); b += 4 * K;
  for (int k = 0; k < 4; k++) s->tr[k] = *b >> 2 * k & 3;
  b++; s->hi[1] = *b & 15; s->hi[2] = *b++ >> 4; s->used = *b & 15; s->faults = *b++ >> 4; s->late = *b & 15; s->marked = *b++ >> 4;
  for (int h = 0; h < H; h++) { memcpy(&s->h[h].d, b, 4); b += 4; AT(h, k) { memcpy(&s->h[h].p[k], b, 6); b += 6; } }
}
static uint64_t *find(const uint8_t *b) {
  uint64_t x = 0x9E3779B97F4A7C15u;
  for (int i = 0; i < L; i += 8) { uint64_t w = 0; memcpy(&w, b + i, L - i < 8 ? L - i : 8); x = (x ^ w) * 0xFF51AFD7ED558CCDu; x ^= x >> 32; }
  x *= 0xC4CEB9FE1A85EC53u; x ^= x >> 29;
  tag = x >> 32 << 32;
  for (uint32_t i = x & (slots - 1);; i = (i + 1) & (slots - 1)) if (!table[i] || (table[i] >> 32 << 32 == tag && !memcmp(AT_((uint32_t)table[i] - 1), b, L))) return &table[i];
}
static int add(const uint8_t *b) {
  uint64_t *e = find(b);
  if (*e) return 0;
  if (total >= CAP) { printf("not ended after %u states\n", total); exit(2); }
  if (total % CHUNK == 0) { arena[total / CHUNK] = malloc((size_t)CHUNK * L); parent[total / CHUNK] = malloc(CHUNK * 4); if (!parent[total / CHUNK] || !arena[total / CHUNK]) { printf("not ended: no memory\n"); exit(2); } }
  memcpy(AT_(total), b, L); parent[total / CHUNK][total % CHUNK] = now; *e = tag | ++total;
  if (total > slots / 4 * 3) { free(table); slots *= 2; table = calloc(slots, 8); for (uint32_t i = 0; i < total; i++) { e = find(AT_(i)); *e = tag | (i + 1); } }
  return 1;
}
static void tidy(State *n) {                               /* drops notes that nothing reads any more, and notes places that a higher file left behind */
  for (int h = 0; h < H; h++) {
    int left = 0;
    AT(h, k) left |= P(n, h, k).owed;
    if (!left) n->h[h].d.starting = 0;
    AT(h, k) {
      Place *p = &P(n, h, k); int has = secret(n, h, k);
      if (p->exposed || (!has && KEYS(n, h, k).keys != NONE && !p->pend)) p->sent = 0;
      if (!has && !p->exposed) p->cand = 0;
      if (!has && p->keys == WIPED && !p->rec && !p->pend && !p->appr && !p->giving && !p->owed && !ON(REUSE)) {
        p->done = 1; p->bound = 0;
        if (!ON(LIMITS) && !ON(LEAVE)) n->h[h].d.given &= ~(1u << k);
        if (!p->echo && !p->exposed && !filed(n, k) && !ON(NO_MARK) && !ON(FEWER)) p->faulty = 0;                       /* k can get no mark any more */
      }
      if (ON(WILL) && has && !p->exposed && !p->owed && !left) for (int key = 1; key <= 2; key++) if (had(n, h, key) > ord[k] && (n->tr[k] == key || !n->tr[k] || ON(MIXED))) p->cand |= 1 << (key - 1);
    }
  }
  for (int k = 0; k < K; k++) for (int r = 0; r < 2; r++) if (n->r[k][r].begun && !n->r[k][r].moved) {
    int in = 0;
    for (int h = 0; h < H; h++) AT(h, j) in |= (j == k && LIVE(P(n, h, k), r)) || P(n, h, j).deal == 1 + 2 * k + r;
    if (!in) memset(&n->r[k][r], 0, sizeof(Run));
  }
}
static void emit(State *n, const char *fmt, ...) {
  uint8_t b[256]; int ev = event; event = 0;
  tidy(n);
  if (!within(n)) return;
  pack(n, b);
  if (tracing) {
    if (matched || memcmp(b, goal, L) || (want && !(ev & want))) return;
    va_list a; va_start(a, fmt); vsnprintf(label, sizeof label, fmt, a); va_end(a); next = *n; matched = 1; return;
  }
  int fresh = add(b), bad = (ev | (fresh ? broken(n) : 0)) & ~seen;
  for (int c = 0; c < NALL; c++) if (bad >> c & 1) { seen |= 1 << c; from[c] = now; memcpy(last[c], b, L); if (ev >> c & 1) by_step |= 1 << c; }
}
static void trace(State s, int c) {
  uint32_t path[256]; int n = 0;
  for (uint32_t i = from[c]; i; i = parent[i / CHUNK][i % CHUNK]) { if (n == 256) abort(); path[n++] = i; }
  char text[257 * (sizeof label + 2)] = ""; reads = 0; tracing = 1; int len = n + 1;
  for (int i = n - 1; i >= -1; i--) {
    memcpy(goal, i < 0 ? last[c] : AT_(path[i]), L); want = i < 0 && by_step >> c & 1 ? 1 << c : 0; matched = 0;
    steps(&s); s = next; reads += strstr(label, "is read") != 0; strcat(text, label); strcat(text, i < 0 ? "." : "; ");
  }
  printf("    %s in %d step%s, %d read: %s\n", claims[c], len, len > 1 ? "s" : "", reads, text);
}
int main(int argc, char **argv) {
  State s; memset(&s, 0, sizeof s);
  if (argc < 8) { fprintf(stderr, "use: search FORM T f faults runs grain LAYOUT [word ...]\n"); return 2; }
  helped = !strcmp(argv[1], "helped"); T = atoi(argv[2]); F = atoi(argv[3]); FAULTS = atoi(argv[4]); RUNS = atoi(argv[5]); GRAIN = atoi(argv[6]);
  if (RUNS < 0 || RUNS > 2 || FAULTS < 0 || FAULTS > 15) { fprintf(stderr, "bad runs or faults\n"); return 2; }
  for (int i = 8; i < argc; i++) {
    int known = 0;
    for (int w = 0; w < NWORDS; w++) if (!strcmp(argv[i], words[w])) on[w] = known = 1;
    for (int c = 0; c < NALL; c++) if (!strncmp(argv[i], "only:", 5) && !strcmp(argv[i] + 5, claims[c])) only = c, known = 1;
    if (!known) { printf("unknown word %s\n", argv[i]); return 2; }
  }
  int bound = helped ? F : (T - 1) / 2, second = strchr(argv[7], 'E') != 0;
  TP = T > 2 * bound + 1 ? T : 2 * bound + 1;              /* T+ = max(T, 2f + 1), which is T in majority Moulin */
  for (char *c = argv[7]; *c; c++)
    if (*c >= 'A') { if (K == MAXK) { fprintf(stderr, "too many committees\n"); return 2; } kind[K++] = *c; }
    else if (*c != ',') { int h = *c - '0'; if (!K || h < 0 || h >= MAXH) { fprintf(stderr, "bad layout\n"); return 2; } member[K - 1] |= 1 << h; size[K - 1]++; mask[h] |= 1 << (K - 1); if (h >= H) H = h + 1; }
  for (int k = 0; k < K; k++) {
    ord[k] = k + 1 - (ON(EQUAL) && k == K - 1);            /* A: the number lies above all that were named for this key */
    int key = kind[k] == 'F' || kind[k] == 'L' ? 1 : kind[k] == 'E' || kind[k] == 'N' ? 2 : kind[k] == 'Y' ? Y : kind[k] == 'M' && kind[0] != 'G' ? 1 : 0;
    s.tr[k] = key; if (kind[k] == 'G') { gkey[k][0] = kind[0] == 'F' ? 2 : 1; gkey[k][1] = ON(KNOWN) ? Y : second || kind[0] == 'F' ? 0 : 2; }
    EACH(k, h) {
      slot[h][k] = ON(REUSE) && k == K - 1 ? __builtin_ctz(mask[h]) : k;                  /* A: new keys for each naming */
      Place *p = &P(&s, h, k);
      if (kind[k] == 'F' || kind[k] == 'E') { p->keys = UP; p->bound = k + 1; p->rec = key; p->share = p->mark = p->echo = 1; p->sent = 1 << (key - 1); p->said = ON(M); put(&s, h, key, 1 + 2 * k); note(&s, h, key, ord[k]); }
      else if (kind[k] == 'L') { p->keys = UP; p->bound = k + 1; p->rec = p->share = p->mark = p->echo = p->sent = 1; if (!ON(M)) { put(&s, h, 1, 1); note(&s, h, 1, ord[0]); } }
      else if (ON(EARLY_DRAW) && slot[h][k] == k) { p->keys = UP; if (ON(BIND_DRAW) || ON(REC_DRAW)) p->bound = k + 1; if (ON(REC_DRAW)) p->rec = key; }
    }
    if (kind[k] == 'F' || kind[k] == 'E') { Run u = { 1, key, k, 0, 1, 1, 1 }; s.r[k][0] = u; s.used |= 1 << key; if (!ON(BY_FILE)) s.marked |= 1 << k; }
    if (kind[k] == 'L') { Run u = { 1, 1, 0, 0, 1, 1, 1 }; s.r[k][0] = u; if (!ON(BY_FILE)) s.marked |= 1 << k; }
  }
  L = 4 * K + 4; for (int h = 0; h < H; h++) L += width(h);
  if (L > 256) { fprintf(stderr, "layout too large\n"); return 2; }
  slots = 1 << 16; table = calloc(slots, 8);
  uint8_t b[256]; pack(&s, b); add(b);
  if (broken(&s)) { printf("the start breaks a claim\n"); return 2; }
  for (State c; now < total && !(only >= 0 && seen >> only & 1); now++) { unpack(AT_(now), &c); steps(&c); }
  if (only >= 0) { printf("%s %s, %u states\n", claims[only], seen >> only & 1 ? (only < NCLAIMS ? "broken" : "reached") : (only < NCLAIMS ? "kept" : "not reached"), total); if (seen >> only & 1) trace(s, only); return 0; }
  for (int c = 0; c < NCLAIMS; c++) printf("%s %s, ", claims[c], seen >> c & 1 ? "broken" : "kept");
  printf("%u states\n", total);
  for (int c = 0; c < NCLAIMS; c++) if (seen >> c & 1) trace(s, c);
  return 0;
}
