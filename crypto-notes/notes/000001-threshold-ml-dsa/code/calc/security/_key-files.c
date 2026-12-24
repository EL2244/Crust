/* Exhaustive search of the rule for key files. key-files.py compiles and runs this file.
 *
 * Use: search T f over faults runs grain LAYOUT [change or setting ...]
 * LAYOUT lists the committees, as in G012,M345: G generates a key, F starts with a key and its file,
 * D gets a key from a dealer, M receives a key, and digits are hosts.
 * Each committee has up to "runs" runs. At most f of its places are exposed and N - T + over are
 * faulty, and "faults" bounds the number of such events in all (99: no bound). Grain 2 plays each write as a step of its own,
 * grain 1 erases a place in one step, and grain 0 also joins that step to the taking of the file.
 * A change takes one part of the rule out (the list is below), and only:WORD,WORD limits the checks to the words named.
 * The settings additions, failed-writes and bad-files add writes of (I2), writes and reads that fail, and files that
 * go bad, under passing-files only until the next start. Under dead-targets operators ask as in (D2), and a new committee
 * may lose any number of places until its file has closed a record. Under dealer-word a dealer writes the marks.
 * Under marks the mark, and under late-births each birth, is an act of its own. Under equal-numbers a committee may
 * take the last number again. Under source-file dealers need the file of the source, and under publish-first operators
 * keep a file before they hand it on. Under many-faults the checks LOST and FROZEN are off.
 * Under all-join a resharing deals only once each new place has begun, as (I3) asks, and all places make a key.
 * Under due-test a begin closes an open record that is due. Under final a share counts as lost
 * only once it is wiped or damaged and no open place can still store it. Under all-files two lines count only at
 * hosts that were handed each file.
 * The settings log and bars play two ways to end a stalled move that the rule does not hold.
 * Under log a committee is cancelled before it has a file, and then gets none. Under bars a stored place may bar
 * its own mark, a give-up counts as a bar, and stored places give up on N - T + 1 + f bars. Under lasting-keys the key
 * that forms an echo outlives its place, against (I1), and a read of it counts toward f; theft-is-free does not count it.
 *
 * The adversary is the coordinator and the network, and it also picks when operators act and
 * when hosts crash. The model gives it the union of what both Moulins, Graupel and Gyre allow: T places make a
 * key, dealers need no word from new places, a dealer may deal in each run, and an echo counts as sent once its
 * share is stored. Shares, echoes and signatures are sound but for exposed places. A file or a dealing needs T places,
 * or under the setting one-approval a single place that is not exposed. T places also sign and deal, so T+ is T.
 * The first committee of a key has number 0, a retired host counts as destroyed, and step 2 bounds a rise in number by WINDOW. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { UNBORN, OPEN, STORED, CLOSED, GONE, BROKEN };
typedef struct {          /* one place: disk, memory, and notes that only the checks read */
  unsigned word : 3, key : 2, secrets : 1, share : 2, damaged : 1, mark : 1;      /* disk */
  unsigned live : 2, batch : 1, ended : 1, todo : 1, tested : 1;                  /* memory */
  unsigned echo : 2, joined : 2, exposed : 1, faulty : 1, gone : 1, barred : 1;
  unsigned added : 1, soft : 1, asleep : 1, hidden : 1, ghost : 1, tenant : 1, pad : 2;   /* an added part; "stored" is not on disk; the head failed
                                                             at the start; a secret reads as removed and is on disk;
                                                             so does a closed head; this place took its space */
} Place;
typedef struct { unsigned key : 2, from : 2, fromrun : 1, moved : 1, file : 1, cancelled : 1; } __attribute__((packed)) Run;
typedef struct { uint8_t known : 1, passed : 1, closed : 1, key, order, source; Run run[2]; } Committee;
enum { MAXH = 12, MAXK = 4, ANY = 99 };
typedef struct { Place p[MAXK]; uint8_t held, handed, pad[2]; } Host;   /* sets of committees */
typedef struct { Committee c[MAXK]; uint8_t faults, claimed, pad[2]; Host h[MAXH]; } State;
enum { NEW = 1, BAD = 2, PASSING = 4, UNREAD = 8, WINDOW = MAXK + 1 };  /* pad[0] of a host, on its file; the bound of step 2 on numbers */

static const char *changes[] = {
  "no-mark", "echo-first", "echo-without-name", "old-places-approve", "early-read-is-sound", "store-twice",
  "any-order-erases", "any-key-erases", "give-up-stored", "give-up-in-two-steps", "give-up-keys-only",
  "store-without-test", "bind-at-begin", "bind-at-store", "bind-generation-early", "no-first-file",
  "end-this-key-only", "share-first", "no-repeat-at-start", "find-by-share", "begin-when-closed",
  "no-floor-at-birth", "drop-without-place", "no-tie-break", "equal-erases", "siblings-only", "reuse-committee",
  "mark-among-members", "deal-needs-mark", "birth-in-two-steps", "begin-in-two-steps", "mark-in-two-steps",
  "take-in-two-steps", "retire-in-two-steps", "one-bar-short", "word-before-share",
  "birth-at-equal-number", "cancel-after-file", "deal-to-other-key", "lost-counts-as-bar",
  "note-before-closed", "barred-does-not-serve", "head-lost-unseen", "file-write-cut",
  "order-by-low-byte", "theft-is-free", "dealer-marks", "dealer-key-unnamed",
  "mark-on-damage", "sessions-survive-start", "additions-in-check", "additions-outside-body", "no-rewrite-at-start",
  "late-read-serves", "rewrite-untested", "take-while-bad", "bad-file-stays", "hand-untested", "ask-below-last-only",
  "said-to-stand", "birth-takes-highest", "claims-count", "dealer-deals-later", "ask-skips-failed-heads",
  "old-answers", "echoes-on-bad-read", "read-at-take", "wipe-what-reads", "space-without-head", "acts-during-start",
  "store-any-key", "wipe-without-test", "echo-without-body", "low-byte-everywhere",
  "source-file", "publish-first", "all-join", "late-births", "marks", "equal-numbers", "log", "bars", "one-approval",   /* settings */
  "lasting-keys", "many-faults", "additions", "failed-writes", "bad-files", "dead-targets", "dealer-word",
  "all-files", "due-test", "final", "passing-files", 0};
enum { NO_MARK, ECHO_FIRST, ECHO_NO_NAME, OLD_APPROVE, EARLY_SOUND, STORE_TWICE, ANY_ORDER, ANY_KEY, GIVE_STORED,
  GIVE_TWO, GIVE_KEYS, NO_TEST, BIND_BEGIN, BIND_STORE, BIND_EARLY, NO_FIRST, END_THIS, SHARE_FIRST, NO_REPEAT,
  BY_SHARE, BEGIN_CLOSED, NO_FLOOR, DROP, NO_TIE, EQUAL_ERASES, SIBLINGS, REUSE, MEMBERS, DEAL_MARK, BIRTH_TWO,
  BEGIN_TWO, MARK_TWO, TAKE_TWO, RETIRE_TWO, BAR_SHORT, WORD_FIRST, BIRTH_EQUAL, LATE_CANCEL, OTHER_KEY, LOST_BAR, NOTE_FIRST, BAR_WORD, HEAD_LOST, FILE_CUT,
  LOW_BYTE, THEFT_FREE, DEALER_MARKS, DEALER_UNNAMED, MARK_DAMAGED, SURVIVE, ADD_CHECK, ADD_OUTSIDE, NO_REWRITE,
  LATE_READ, REWRITE_ALL, TAKE_BAD, BAD_STAYS, UNTESTED, BELOW_LAST, STANDS, HIGHEST, CLAIMS, DEAL_LATER, SKIP_FAILED,
  OLD_ANSWERS, BAD_READ, READ_TAKE, WIPE_SEEN, NO_WIPED, EARLY_ACTS, STORE_ANY, WIPE_ANY, ECHO_BODY, LOW_ALL,
  SOURCE_FILE, PUBLISH, ALL_JOIN, LATE, MARKS, EQUAL, LOG, BARS, ONE, LASTING, MANY, ADDS, FAILS, BADS, DEAD, WORD,
  ALL_FILES, GUARD, FINAL, PASSING_ONLY };
static char on[PASSING_ONLY + 1], checking;
#define ON(x) ((int)on[x])
static int T, F, G, FAULTS, RUNS, GRAIN, K, H, dealt, gen[MAXK], member[MAXK], size[MAXK], keyof[MAXK][2];
#define IN(k, h) (member[k] >> (h) & 1)
#define EACH(k, h) for (int h = 0; h < H; h++) if (IN(k, h))

static int material(Place p) { return p.secrets || p.share || p.live || p.batch || p.added; }
static int record(Place p) { return p.word == OPEN || p.word == STORED || p.word == CLOSED; }
static int filekey(const State *s, int k) { return s->c[k].run[0].file ? s->c[k].run[0].key : s->c[k].run[1].file ? s->c[k].run[1].key : 0; }
enum { CHECK, HOST };                                     /* the checks read the order of the rule, and hosts that of the change */
static int rank(const State *s, int k, int by) {          /* the number, then the hash, for which the index stands */
  return 4 * s->c[k].order + (by == HOST && ON(NO_TIE) ? 0 : k);
}
static int top(const State *s, int set, int key, int by) {   /* the highest rank in a set of files, or -1 */
  int o = -1;
  for (int k = 0; k < K; k++) if (set >> k & 1 && filekey(s, k) == key && rank(s, k, by) > o) o = rank(s, k, by);
  return o;
}
static int add(const State *s, int set, int k, int by) {  /* keep the highest file of each key */
  if (by == HOST ? ON(SIBLINGS) : ON(ALL_FILES)) return set | 1 << k;
  if (top(s, set, filekey(s, k), by) >= rank(s, k, by)) return set;
  for (int j = 0; j < K; j++) if (filekey(s, j) == filekey(s, k)) set &= ~(1 << j);
  return set | 1 << k;
}
static int bears(const State *s, int k, int key) { return s->c[k].run[0].key == key || s->c[k].run[1].key == key; }
static int names(const State *s, int h, int k, int key) { /* step 6 finds a place by its record */
  Place p = s->h[h].p[k];
  if (!record(p) || (p.asleep && !checking)) return 0;
  if (ON(BY_SHARE)) return p.word == OPEN ? p.key == key : p.share && !p.damaged && p.key == key;
  return p.key == key || (ON(ANY_KEY) && p.key);
}
#define BYTES_FIRST(n) ((n) % 2 * 8 + (n))                /* 1 and 2 stand for 255 and 256, compared by the low byte first */
static int due(const State *s, int h, int k, int files) { /* a file in the set erases this place */
  for (int j = 0; j < K; j++) {
    if (!(files >> j & 1) || j == k || !s->c[j].order || !names(s, h, k, filekey(s, j))) continue;
    if (ON(LOW_ALL) || (ON(LOW_BYTE) && IN(K - 1, h))) { if (BYTES_FIRST(s->c[k].order) < BYTES_FIRST(s->c[j].order)) return 1; continue; }
    if (ON(SIBLINGS) ? s->c[j].source == k || (!gen[k] && s->c[j].source == s->c[k].source && s->c[k].order < s->c[j].order)
                     : ON(ANY_ORDER) || (ON(EQUAL_ERASES) ? s->c[k].order <= s->c[j].order : rank(s, k, HOST) < rank(s, j, HOST))) return 1;
  }
  return 0;
}
static int busy(const State *s, int h) {
  if (s->h[h].pad[0] & UNREAD) return 1;
  for (int k = 0; k < K; k++) if (IN(k, h)) {
    Place p = s->h[h].p[k];
    if (p.todo || p.word == CLOSED || p.asleep || (s->h[h].pad[0] & BAD && due(s, h, k, s->h[h].held))) return 1;
  }
  return 0;
}
static void end(State *s, int h, int k) {
  Place *p = &s->h[h].p[k];
  for (int r = 0; r < 2; r++) if (!ON(END_THIS) || !gen[k] || !p->key || s->c[k].run[r].key == p->key) p->live &= ~(1 << r);
  p->batch = 0; p->ended = 1;
}
static void drop(Place *p) { p->word = GONE; p->key = p->mark = p->ended = p->todo = p->soft = p->asleep = 0; p->gone = 1; p->tested &= ON(BEGIN_TWO) | ON(MARK_TWO); }
static void shut(State *s, int h, int k) {                /* the write "closed"; a batch is taken to be live */
  Place *p = &s->h[h].p[k];
  p->batch = p->share && !p->damaged && !p->asleep; p->todo = p->soft = p->asleep = 0; p->word = CLOSED; p->ended = !p->live && !p->batch;
  if (GRAIN < 2) { end(s, h, k); p->secrets = p->share = p->damaged = 0; p->added &= ON(ADD_OUTSIDE); p->hidden &= ON(WIPE_SEEN); drop(p); }
}
static void list(State *s, int h, int files) {            /* the places that step 6 has still to close */
  if (s->h[h].pad[0] & BAD) return;
  for (int k = 0; k < K; k++) if (IN(k, h) && s->h[h].p[k].word != CLOSED && due(s, h, k, files)) {
    if (GRAIN) s->h[h].p[k].todo = 1; else shut(s, h, k);
  }
}
static void start(State *s, int h, int skip) {            /* memory is lost; the head of "skip" fails to read */
  s->h[h].pad[1] = 0;
  s->h[h].pad[0] &= s->h[h].pad[0] & PASSING ? NEW : ~UNREAD;
  for (int j = 0; j < K; j++) if (IN(j, h)) {
    Place *q = &s->h[h].p[j];
    if (!ON(SURVIVE)) q->live = q->batch = 0;
    q->todo = q->tested = 0; q->ended = q->word == CLOSED; q->asleep = j == skip;
    if (q->soft && !q->asleep) q->echo |= 1 << q->share >> 1, q->soft = ON(NO_REWRITE);
  }
}
static int closes(const State *s, int h, int k) {         /* the file of k would close a record on this host */
  for (int j = 0; j < K; j++) if (IN(j, h) && s->h[h].p[j].word != CLOSED && (due(s, h, j, 1 << k) || (s->h[h].p[j].asleep && !ON(SKIP_FAILED)))) return 1;
  return 0;
}
static int readable(State *s, int h) {                    /* no take and no birth while the file is bad */
  if ((s->h[h].pad[0] & BAD && ON(TAKE_BAD)) || s->h[h].pad[0] & UNREAD) s->h[h].held = 0, s->h[h].pad[0] &= NEW;
  return !(s->h[h].pad[0] & BAD);
}
static void hand(State *s, int h, int k) {
  if (ON(DEAD) && closes(s, h, k)) s->c[k].passed = s->c[k].closed = 1;
  int known = top(s, s->h[h].held, filekey(s, k), HOST) >= 0;
  for (int j = 0; j < K; j++) known |= IN(j, h) && names(s, h, j, filekey(s, k));
  s->h[h].handed = add(s, s->h[h].handed, k, CHECK);
  if (ON(DROP) && !known) return;
  s->h[h].held = add(s, s->h[h].held, k, HOST);
  list(s, h, s->h[h].held);
}
static int born(State *s, int h, int k) {
  int first = -1;                                         /* the operator brings the lowest file; others come by hand() */
  for (int j = K - 1; j >= 0; j--) if (filekey(s, j) == s->c[k].key && (first < 0 || (s->c[j].order < s->c[first].order) != ON(HIGHEST))) first = j;
  if (!readable(s, h)) return 0;
  if (!ON(NO_FIRST)) {
    if (first < 0) return 0;
    if (ON(HIGHEST)) hand(s, h, first);
    s->h[h].held = add(s, s->h[h].held, first, HOST); s->h[h].handed = add(s, s->h[h].handed, first, CHECK);
  }
  if (top(s, s->h[h].held, s->c[k].key, HOST) >= 4 * (s->c[k].order + ON(BIRTH_EQUAL)) && !ON(NO_FLOOR) && !s->h[h].p[k].tested) return 0;
  Place *p = &s->h[h].p[k];
  for (int j = 0; j < K; j++) p->tenant |= s->h[h].p[j].ghost && s->h[h].p[j].word == GONE;
  p->word = OPEN; p->secrets = 1; p->tested = 0; p->key = ON(BIND_BEGIN) || ON(BIND_STORE) ? 0 : s->c[k].key;
  return 1;
}
static int holds(Place p, int r) { return p.share == r + 1 && !p.damaged && p.word != BROKEN; }
static int echoed(const State *s, int k, int r) {         /* the test for the mark */
  EACH(k, j) {
    Place q = s->h[j].p[k];
    if (ON(MEMBERS) && gen[k] && !(q.joined >> r & 1)) continue;
    if (!q.exposed && !(ON(ECHO_NO_NAME) ? q.echo : q.echo >> r & 1)) return 0;
  }
  return 1;
}
static int marked(const State *s, int h, int k, int r) { return ON(MARKS) ? s->h[h].p[k].mark : echoed(s, k, r); }
static int dealers(const State *s, int k, int r) {        /* places that can sign or deal on a sharing */
  int n = 0;
  EACH(k, h) {
    Place p = s->h[h].p[k];
    if (!p.exposed && !p.asleep && holds(p, r) && (p.word == STORED || p.batch) && (!ON(DEAL_MARK) || p.mark)) n += ON(ONE) ? T : 1;
    else n += p.exposed;
  }
  return n;
}
static int kept(const State *s, int k) { for (int h = 0; h < H; h++) if (s->h[h].held >> k & 1 && !(s->h[h].pad[0] & BAD)) return 1; return s->c[k].known; }
static int last(const State *s, int key) {                /* the highest number that counts */
  int o = s->claimed;
  for (int j = 0; j < K; j++) if ((bears(s, j, key) || s->c[j].key == key) && s->c[j].order > o) o = s->c[j].order;
  return o;
}

enum { NAME, BIRTH, BEGIN, MAKE, DEAL, ECHO, STORE, MARK, FILE_, HAND, CLOSE, STEP, TEST, GIVE, CRASH, CONTROL, READ, DAMAGE, LOSE, CANCEL, BAR, SPOIL, CUT,
  ADD, FAIL, POWER, MISREAD, WAKE, BADFILE, REMOVE, ASK, CLAIM, KINDS };
static const char *kinds[] = {"name", "birth", "begin", "make-key", "deal", "echo", "store", "mark", "sign-file", "hand",
  "close", "wipe", "test", "give-up", "crash", "control", "read", "damage", "lose-disk", "cancel", "bar", "spoil-record", "cut-store",
  "add-part", "fail-store", "lose-power", "misread", "read-again", "spoil-file", "remove-file", "ask", "claim-number"};
typedef struct { unsigned kind : 6, h : 4, k : 2, r : 1, j : 2, q : 1, x : 2; } Act;
static size_t BYTES;
static int count(const State *s, int k, int exposed) {
  int n = 0;
  EACH(k, h) n += exposed ? s->h[h].p[k].exposed : s->h[h].p[k].faulty;
  return n;
}
static int fault(State *s, int h, int k) {                /* one more faulty place, if the bound allows it */
  int free = ON(DEAD) && s->c[k].order && !s->c[k].closed;      /* a target may die until its file has closed a record */
  if (!s->h[h].p[k].faulty && count(s, k, 0) >= size[k] - T + G && !free) return 0;
  if (free && !ON(OLD_ANSWERS)) s->c[k].passed = 0;             /* operators ask anew */
  s->h[h].p[k].faulty = 1; return 1;
}
#define NEED(x) if (!(x)) return 0
#define KEY_FITS (!c.key || c.key == run.key || ON(STORE_ANY))
#define COPY memcpy(t, s, BYTES); p = &t->h[h].p[k]; u = &t->c[k].run[r]
static int apply(const State *s, Act a, State *t) {       /* one move, or 0 if it is not allowed */
  int h = a.h, k = a.k, r = a.r, n = 0, bit = 1 << r, o = 0;
  Place c = s->h[h].p[k], *p;
  Run run = s->c[k].run[r], *u;
  int early = gen[k] || ON(ALL_JOIN);                     /* places join this run before anything is dealt */
  if (c.asleep && (a.kind == BEGIN || a.kind == MARK || a.kind == GIVE || a.kind == STEP || a.kind == ADD)) return 0;
  switch (a.kind) {
  case NAME:                                              /* x: the key; q: the last order again; j: the source */
    NEED(!s->c[k].key && (!gen[k] || (ON(REUSE) && !filekey(s, k))) && a.x && (!a.q || ON(EQUAL)) && (!a.j || ON(SIBLINGS)));
    for (int j = 0; j < K; j++) if (bears(s, j, a.x) || s->c[j].key == a.x) n = 1;
    o = last(s, a.x);
    NEED(n && !bears(s, k, a.x) && (!a.q || o) && (!ON(SIBLINGS) || bears(s, a.j, a.x)));
    COPY; t->c[k].key = a.x; t->c[k].order = o + !a.q; t->c[k].source = ON(SIBLINGS) ? a.j : MAXK;
    if (!gen[k] && !ON(LATE)) { EACH(k, i) NEED(born(t, i, k)); }
    return 1;
  case BIRTH: NEED(ON(LATE) && s->c[k].key && c.word == UNBORN && (c.tested || !ON(BIRTH_TWO))); COPY; return born(t, h, k);
  case BEGIN:
    if (c.word == CLOSED && ON(BEGIN_CLOSED) && c.share && !c.batch && !r) { COPY; p->batch = 1; return 1; }
    if (ON(GUARD) && c.word == OPEN && !(s->h[h].pad[0] & (BAD | UNREAD)) && due(s, h, k, s->h[h].held)) { COPY; shut(t, h, k); return 1; }
    NEED(c.secrets && !(c.live & bit) && (ON(BEGIN_TWO) ? c.tested : c.word == OPEN || (c.word == STORED && ON(STORE_TWICE)) || (c.word == CLOSED && ON(BEGIN_CLOSED))));
    NEED(early ? !run.key && !(c.joined & bit) : run.key == s->c[k].key);
    COPY; p->live |= bit; p->tested &= !ON(BEGIN_TWO); if (early) p->joined |= bit;
    if (ON(BIND_BEGIN)) p->key = s->c[k].key;
    return 1;
  case MAKE:
    if (dealt >> k & 1) { NEED(!run.key); COPY; u->key = s->c[k].key; return 1; }
    if (ON(DEAL_LATER) && !gen[k]) { NEED(!run.key && s->c[k].key && dealt & 1 && s->c[k].key == s->c[0].key); COPY; u->key = s->c[k].key; return 1; }
    NEED(gen[k] && !run.key);
    EACH(k, i) n += s->h[i].p[k].exposed || s->h[i].p[k].joined & bit;
    NEED(n >= (ON(ALL_JOIN) ? size[k] : T));
    COPY; u->key = keyof[k][r];
    if (!ON(MEMBERS)) EACH(k, i) t->h[i].p[k].joined &= ~bit;
    if (ON(BIND_EARLY)) EACH(k, i) if (t->h[i].p[k].live & bit && !t->h[i].p[k].key) t->h[i].p[k].key = u->key;
    return 1;
  case DEAL:
    o = s->c[a.j].run[a.q].key;
    NEED(s->c[k].key && !run.key && o && (o == s->c[k].key || ON(OTHER_KEY)) && s->c[a.j].order < s->c[k].order);
    NEED(s->c[k].order < s->c[a.j].order + WINDOW);
    NEED((early || !r || s->c[k].run[0].key) && (!ON(SIBLINGS) || a.j == s->c[k].source));
    NEED((!ON(SOURCE_FILE) || s->c[a.j].run[a.q].file) && dealers(s, a.j, a.q) >= T);
    EACH(k, i) { Place q = s->h[i].p[k]; NEED(q.word != UNBORN && (!ON(ALL_JOIN) || q.exposed || q.joined & bit)); }
    COPY; u->key = o; u->moved = 1;
    EACH(k, i) t->h[i].p[k].joined &= ~bit;
    if (ON(OLD_APPROVE)) u->from = a.j, u->fromrun = a.q;
    return 1;
  case ECHO: NEED(ON(ECHO_FIRST) && c.live & bit && run.key && !(c.echo & bit)); COPY; p->echo |= bit; return 1;
  case STORE:
    NEED(c.live & bit && run.key && KEY_FITS);
    NEED(c.word == OPEN || (c.word == STORED && ON(STORE_TWICE)) || (c.word != STORED && ON(NO_TEST)));
    COPY; if (c.word != CLOSED || !ON(WIPE_ANY)) p->word = STORED, p->ended = p->batch = 0;   /* step 7 stops at a head that is not closed, but for this change */
    p->share = r + 1; p->damaged = p->mark = 0; p->echo |= bit; p->live &= ~bit;
    if (!p->key) p->key = run.key;
    return 1;
  case MARK:
    if (ON(BAD_READ) && c.word == STORED && holds(c, r) && !c.mark) { COPY; p->mark = 1; return 1; }
    if (ON(MARK_DAMAGED) && c.word == STORED && c.damaged && !r) { COPY; p->mark = 1; p->damaged = 0; return 1; }
    if (ON(MARK_TWO)) { NEED(c.tested && c.echo & bit); COPY; p->tested = p->ended = p->batch = 0; p->word = STORED; p->key = run.key; p->mark = 1; return 1; }
    NEED(ON(MARKS) && c.word == STORED && holds(c, r) && !c.mark && (!c.barred || c.tested) && echoed(s, k, r)); COPY; p->mark = 1; p->soft = 0; return 1;
  case FILE_:
    NEED(!run.file && !s->c[k].run[0].cancelled);
    for (int j = 0; j < K; j++) o |= s->c[k].key && bears(s, j, s->c[k].key) && count(s, j, 1) >= T;   /* the key has fallen */
    EACH(k, i) {
      Place q = s->h[i].p[k];
      int word = (ON(DEALER_MARKS) && dealt >> k & 1) || (ON(WORD) && !gen[k] && !run.moved);   /* a dealer writes the marks */
      if (!q.exposed && !q.asleep && holds(q, r) && (q.word == STORED || q.batch) && (ON(NO_MARK) || word || marked(s, i, k, r))) n += ON(ONE) ? T : 1;
      else n += q.exposed;
    }
    NEED(o || (run.key && (n >= T || (ON(OLD_APPROVE) && run.moved && dealers(s, run.from, run.fromrun) >= T))));
    COPY; u->file = 1; if (!u->key) u->key = s->c[k].key;
    if (!ON(MARKS) && !ON(ECHO_NO_NAME)) EACH(k, i) t->h[i].p[k].echo &= ~bit;          /* no step reads them again */
    return 1;
  case HAND:
    for (int j = 0; j < K; j++) n |= IN(j, h) && j != k && (s->h[h].p[j].word == UNBORN || material(s->h[h].p[j]) || record(s->h[h].p[j]));
    NEED(filekey(s, k) && !(s->h[h].handed >> k & 1) && (n || ON(SOURCE_FILE) || ON(TAKE_TWO)));        /* else it changes nothing */
    NEED(!ON(DEAD) || s->c[k].passed || !closes(s, h, k) || ON(UNTESTED) || (ON(BELOW_LAST) && s->c[k].order == last(s, filekey(s, k))));
    COPY; NEED(readable(t, h));
    if (ON(TAKE_TWO) && s->h[h].pad[1] == k + 1) t->h[h].held = 0, t->h[h].pad[1] = 0;  /* the late write replaces the file */
    if (a.q) { NEED(IN(a.j, h)); t->h[h].p[a.j].asleep = 1; hand(t, h, k); t->h[h].p[a.j].asleep = 0; return 1; }   /* a head misreads once */
    NEED(!a.j); t->c[k].known = ON(PUBLISH); hand(t, h, k); return memcmp(s, t, BYTES);
  case CLOSE: NEED(c.todo && !ON(SHARE_FIRST)); COPY; shut(t, h, k); return 1;
  case STEP:
    NEED(c.word == CLOSED || (c.todo && ON(SHARE_FIRST))); COPY;
    if (c.ghost) {                                        /* a closed head has returned, and wipes its old space */
      for (int j = 0; j < K; j++) { Place *q = &t->h[h].p[j]; if (q->tenant) q->secrets = q->share = q->damaged = q->added = q->tenant = 0; }
      p->ghost = 0; drop(p);
    } else if (a.q && c.ended && !material(c) && !c.hidden) {   /* the last write fails; a birth writes over the head */
      drop(p); p->ghost = ON(NO_WIPED); start(t, h, -1); list(t, h, t->h[h].held);
    } else if (a.q) {                                     /* the wipe fails and reads as done */
      NEED(c.ended && (c.secrets || c.share));
      p->secrets = p->share = p->damaged = p->added = 0; p->hidden = 1; start(t, h, -1); list(t, h, t->h[h].held);
    } else if (!c.ended) end(t, h, k);
    else if (c.secrets && !(c.todo && c.share)) p->secrets = 0;
    else if (c.share) p->share = p->damaged = 0;
    else if (c.added && !ON(ADD_OUTSIDE)) p->added = 0;
    else if (c.hidden && !ON(WIPE_SEEN)) p->hidden = 0;
    else drop(p);
    return 1;
  case TEST:                                              /* a test that is made apart from its write */
    if (ON(FILE_CUT)) {                                   /* a cut write loses the old file with the new one */
      NEED(filekey(s, k) && s->h[h].held && top(s, s->h[h].held, filekey(s, k), HOST) < rank(s, k, HOST));
      COPY; t->h[h].held = 0; return 1;
    }
    if (ON(TAKE_TWO) || ON(RETIRE_TWO)) {
      for (int j = 0; j < K; j++) n |= IN(j, h) && record(s->h[h].p[j]);
      NEED(!s->h[h].pad[1] && (ON(TAKE_TWO) ? filekey(s, k) && top(s, s->h[h].held, filekey(s, k), HOST) < rank(s, k, HOST) : !n && !k));
      COPY; t->h[h].pad[1] = k + 1; return 1;
    }
    NEED(IN(k, h) && !c.tested);
    NEED(((ON(GIVE_TWO) || ON(BEGIN_TWO)) && c.word == OPEN) || (ON(MARK_TWO) && c.word == STORED && c.share && !c.mark && echoed(s, k, c.share - 1)) ||
         (ON(BIRTH_TWO) && c.word == UNBORN && s->c[k].key && top(s, s->h[h].held, s->c[k].key, HOST) < 4 * s->c[k].order));
    COPY; p->tested = 1; return 1;
  case GIVE:
    EACH(k, i) n += s->h[i].p[k].barred || s->h[i].p[k].exposed;
    o = s->c[k].run[0].cancelled || (ON(BARS) && n >= size[k] - T + 1 + F - ON(BAR_SHORT));
    NEED(ON(GIVE_TWO) ? c.tested : c.word == OPEN || (c.word == STORED && ((ON(GIVE_STORED) && !c.mark) || o)));
    COPY; p->tested &= ON(BEGIN_TWO); p->barred |= ON(BARS) && c.word == OPEN;
    if (ON(GIVE_KEYS)) p->secrets = 0, drop(p); else if (ON(SHARE_FIRST)) { NEED(!c.todo); p->todo = 1; } else shut(t, h, k);
    return 1;
  case CRASH:                                             /* memory is lost, and the start repeats steps 6 and 7 */
    for (int j = 0; j < K; j++) { Place q = s->h[h].p[j]; n |= q.live | q.batch | q.todo | q.tested | q.soft | q.asleep | due(s, h, j, s->h[h].held); }
    if (a.q) { NEED(!(s->h[h].pad[0] & UNREAD)); COPY; start(t, h, -1); t->h[h].pad[0] |= UNREAD; return 1; }   /* nothing is read yet */
    NEED(n || s->h[h].pad[0] & (PASSING | UNREAD)); COPY; start(t, h, -1);
    if (!ON(NO_REPEAT)) list(t, h, t->h[h].held);
    return memcmp(s, t, BYTES);
  case CONTROL:
    NEED(s->faults < FAULTS && (material(c) || (c.word == UNBORN && s->c[k].key)) && (c.exposed || count(s, k, 1) < F));
    COPY; NEED(fault(t, h, k)); t->faults += FAULTS < ANY;
    *p = (Place){.word = BROKEN, .exposed = 1, .faulty = 1};
    return 1;
  case READ:
    if (ON(THEFT_FREE) && c.word == GONE) { NEED(c.echo != 3 && !filekey(s, k)); COPY; p->echo = 3; return 1; }
    NEED(s->faults < FAULTS && (material(c) || (ON(LASTING) && c.word == GONE)) && !c.exposed && count(s, k, 1) < F);
    COPY; t->faults += FAULTS < ANY; p->exposed = 1;
    return filekey(s, k) || ON(EARLY_SOUND) || fault(t, h, k);
  case DAMAGE:
    NEED(s->faults < FAULTS && c.word == STORED && c.share && !c.damaged && !c.soft);
    COPY; t->faults += FAULTS < ANY; p->damaged = 1; return fault(t, h, k);
  case LOSE:                                              /* a disk is lost, or a host with no record is retired */
    COPY;
    for (int j = 0; j < K; j++) if (IN(j, h) && record(s->h[h].p[j])) {
      Place *q = &t->h[h].p[j];
      if (!(ON(RETIRE_TWO) && s->h[h].pad[1]) && !(s->h[h].pad[0] & UNREAD)) { NEED(fault(t, h, j)); n = 1; }
      q->secrets = q->share = q->damaged = q->live = q->batch = q->added = q->hidden = 0; drop(q); q->barred |= ON(LOST_BAR);
    }
    if (n) { NEED(s->faults < FAULTS); t->faults += FAULTS < ANY; }
    else NEED(s->h[h].pad[0] & UNREAD || ((ON(SOURCE_FILE) || ON(LATE)) && s->h[h].held && (!ON(RETIRE_TWO) || s->h[h].pad[1])));
    t->h[h].held = t->h[h].handed = t->h[h].pad[1] = 0; t->h[h].pad[0] = NEW;
    return 1;
  case SPOIL:                                             /* an operator closes a damaged record */
    NEED(s->faults < FAULTS && (c.word == OPEN || c.word == STORED));
    COPY; NEED(fault(t, h, k)); t->faults += FAULTS < ANY;
    if (ON(HEAD_LOST)) drop(p); else shut(t, h, k);
    return 1;
  case CUT:                                               /* a crash cuts the write of a share */
    NEED(GRAIN == 2 && c.live & bit && run.key && c.word == OPEN && KEY_FITS);
    COPY; p->share = r + 1; p->damaged = 1;
    if (ON(WORD_FIRST)) p->word = STORED, p->key = run.key, p->echo |= ON(ECHO_BODY) ? bit : 0;
    for (int j = 0; j < K; j++) { Place *q = &t->h[h].p[j]; q->live = q->batch = q->todo = 0; q->ended = q->word == CLOSED; }
    if (ON(FAILS) || ON(BADS)) start(t, h, -1);
    list(t, h, t->h[h].held);
    return 1;
  case ADD:                                               /* a write of (I2), such as a registration, or a removal that fails */
    if (ON(FAILS) && c.word == STORED && c.added) { COPY; p->added = 0; p->hidden = 1; start(t, h, -1); list(t, h, t->h[h].held); return 1; }
    NEED(c.word == STORED && c.share && !c.damaged && !c.added); COPY; p->added = 1; p->damaged = ON(ADD_CHECK); return 1;
  case FAIL:                                              /* "stored" reads as written and is not on disk; q: the start misreads it */
    NEED(c.live & bit && run.key && c.word == OPEN && KEY_FITS);
    COPY; p->word = STORED; p->share = r + 1; p->damaged = 0; p->key = run.key; p->soft = 1;
    start(t, h, a.q ? k : -1); list(t, h, t->h[h].held); return 1;
  case POWER:                                             /* what is not on disk is gone */
    COPY;
    for (int j = 0; j < K; j++) {
      Place *q = &t->h[h].p[j];
      if (q->soft) n = 1, q->word = OPEN, q->damaged = 1, q->soft = 0, q->key = s->c[j].key;
      if (q->hidden) n = 1, q->added = 1, q->hidden = 0;
      if (q->ghost && q->word == GONE) n = 1, q->word = CLOSED;
    }
    NEED(n); start(t, h, -1); list(t, h, t->h[h].held); return 1;
  case MISREAD:                                           /* a start at which a sound head fails to read */
    NEED(record(c)); COPY; start(t, h, ON(REWRITE_ALL) ? -1 : k);
    if (ON(REWRITE_ALL)) p->damaged = c.share != 0;
    list(t, h, t->h[h].held); return memcmp(s, t, BYTES);
  case WAKE:
    NEED(c.asleep); COPY; p->asleep = 0; if (c.soft) p->echo |= 1 << (c.share - 1);
    list(t, h, t->h[h].held); return 1;
  case BADFILE:                                           /* q: a passing fault at a start */
    NEED(s->h[h].held && !(s->h[h].pad[0] & BAD) && s->faults < FAULTS && (a.q || !ON(PASSING_ONLY)));
    COPY; t->faults += FAULTS < ANY; if (a.q) start(t, h, -1);
    t->h[h].pad[0] |= BAD | (a.q ? PASSING : 0); return 1;
  case REMOVE: NEED(s->h[h].pad[0] & BAD && !ON(BAD_STAYS)); COPY; t->h[h].held = t->h[h].handed = 0; t->h[h].pad[0] = NEW; return 1;
  case ASK:                                               /* (D2): T operators say that the share of the file reads whole */
    NEED(run.file && !s->c[k].passed);
    EACH(k, i) { Place q = s->h[i].p[k]; n += q.word == BROKEN || (q.word == STORED && q.share == r + 1 && !q.asleep && (!q.damaged || ON(STANDS))); }
    NEED(n >= T); COPY; t->c[k].passed = 1; return 1;
  case CLAIM: NEED(last(s, 1) < WINDOW); COPY; t->claimed = last(s, 1) + 1; return 1;
  case BAR:
    if (ON(NOTE_FIRST) && c.word == OPEN && !c.barred) { COPY; p->barred = p->tested = 1; p->live = 0; return 1; }
    NEED(ON(BARS) && c.word == STORED && !c.mark && !c.barred); COPY; p->barred = 1; return 1;
  case CANCEL: NEED(ON(LOG) && (!filekey(s, k) || ON(LATE_CANCEL)) && !run.cancelled && (gen[k] || s->c[k].key)); COPY; u->cancelled = 1; return 1;
  }
  return 0;
}

static const char *only;
#define FOUND(w) if (!only || strstr(only, w)) return w
static int stuck(const State *s, int h) {                 /* a host with a bad file cannot erase by its own steps */
  static State a, b;
  int files = 0;                                          /* under (D2), the files that have passed */
  for (int k = 0; k < K; k++) files |= (!ON(DEAD) || s->c[k].passed) << k;
  memcpy(&a, s, BYTES); checking = 0;
  if (apply(&a, (Act){.kind = CRASH, .h = h}, &b)) a = b;
  if (apply(&a, (Act){.kind = REMOVE, .h = h}, &b)) a = b;
  for (int k = 0; k < K; k++) if (apply(&a, (Act){.kind = HAND, .h = h, .k = k}, &b)) a = b;
  for (int n = 0; n < 6; n++) for (int k = 0; k < K; k++) if (IN(k, h)) {
    if (apply(&a, (Act){.kind = CLOSE, .h = h, .k = k}, &b)) a = b;
    if (apply(&a, (Act){.kind = STEP, .h = h, .k = k}, &b)) a = b;
  }
  checking = 1;
  for (int k = 0; k < K; k++) if (IN(k, h) && material(a.h[h].p[k]) && top(&a, files, a.h[h].p[k].key, CHECK) > rank(&a, k, CHECK)) return 1;
  return 0;
}
static int reach(const State *s, int k, int key) {        /* step 2 lets k deal to the next number, or to places that are open */
  for (int j = 0; j < K; j++) if (s->c[j].key == key && s->c[j].order > s->c[k].order && s->c[j].order < s->c[k].order + WINDOW) {
    int open = 1;
    EACH(j, h) open &= s->h[h].p[j].word <= OPEN;
    if (open) return 1;
  }
  return last(s, key) + 1 < s->c[k].order + WINDOW;
}
static const char *check(const State *s) {
  for (int h = 0; h < H; h++) if (s->h[h].pad[0] & BAD && stuck(s, h)) FOUND("STUCK");
  for (int x = 1; x <= 3; x++) {
    int best = top(s, 15, x, CHECK), shares = 0, moves = 0;
    if (best < 0) continue;                               /* the claims speak of keys with a key file */
    if (ON(WORD) && dealt >> best % 4 & 1) shares = moves = 1;   /* and leave out a committee marked on a dealer's word */
    for (int k = 0; k < K; k++) for (int r = 0; r < RUNS; r++) {
      if (s->c[k].run[r].key != x) continue;
      int n = 0, m = 0, marks = 0, all = 1;
      EACH(k, h) all &= s->h[h].p[k].echo >> r & 1;
      EACH(k, h) {
        Place p = s->h[h].p[k];
        int stays = !p.faulty && holds(p, r) && p.word == STORED && !p.todo && !(p.asleep && (p.soft || due(s, h, k, s->h[h].held)));
        int could = ON(FINAL) && !p.faulty && (holds(p, r) || (p.word == OPEN && (p.live >> r & 1 || (p.secrets && !gen[k] && !ON(ALL_JOIN)))));
        n += stays || could;                              /* who may deal is a test of the hosts, so m reads the two changes on it */
        m += stays && p.secrets && !(ON(BAR_WORD) && p.barred) && (!ON(DEAL_MARK) || p.mark || all);
        marks += stays && (p.mark || all);
        if (s->c[k].run[r].file && !p.faulty && !(stays && p.secrets) && !(ON(WORD) && dealt >> k & 1) &&
            (rank(s, k, CHECK) == best || (!(s->h[h].pad[0] & NEW) && top(s, s->h[h].held, x, CHECK) <= rank(s, k, CHECK)))) FOUND("NOT-WHOLE");
        if (p.exposed || !material(p)) continue;
        if (p.key != x && !p.faulty) FOUND("NOT-BOUND");
        if (!busy(s, h) && top(s, s->h[h].handed, x, CHECK) > rank(s, k, CHECK)) {
          if (p.word == STORED && p.key != x) FOUND("ORPHAN");
          if (p.word != STORED || p.key == x) FOUND("STALE");
        }
      }
      shares |= n >= T;
      moves |= m >= T && (!ON(SOURCE_FILE) || gen[k] || kept(s, k) || marks >= T) && reach(s, k, x);
    }
    if (!shares && !ON(MANY)) FOUND("LOST");             /* these two rest on at most N - T faulty places */
    if (!moves && !ON(MANY)) FOUND("FROZEN");
  }
  int left[MAXK] = {0}, all = 0;                          /* files that a live place of the committee has outlived */
  for (int k = 0; k < K; k++) all |= (ON(ALL_FILES) && filekey(s, k)) << k;
  for (int k = 0; k < K; k++) {
    if (s->c[k].run[0].file && s->c[k].run[1].file && !(ON(WORD) && dealt >> k & 1)) {
      if (s->c[k].run[0].key != s->c[k].run[1].key) FOUND("TWO-KEYS");
      FOUND("TWO-NAMES");
    }
    EACH(k, h) {
      Place p = s->h[h].p[k];
      if (p.exposed || !material(p)) continue;
      if (p.gone) FOUND("UNDEAD");
      if (!busy(s, h) && !(all & ~(s->h[h].handed | 1 << k))) left[k] |= s->h[h].handed;
    }
  }
  for (int k = 0; k < K; k++) for (int j = 0; j < k; j++)
    if (left[k] >> j & 1 && left[j] >> k & 1 && filekey(s, k) == filekey(s, j)) FOUND("TWO-LINES");
  return 0;
}

static int group[MAXH];
static void canon(State *s, int *name) {                  /* hosts with the same committees are alike */
  for (int i = 1; i < H; i++) for (int j = i, l = i - 1; l >= 0; l--) {
    if (group[l] != group[i]) continue;
    if (memcmp(&s->h[l], &s->h[j], sizeof(Host)) <= 0) break;
    Host x = s->h[l]; s->h[l] = s->h[j]; s->h[j] = x;
    if (name) { int y = name[l]; name[l] = name[j]; name[j] = y; }
    j = l;
  }
}
static size_t PACKED, WIDE = 3;
static void pack(const State *s, uint8_t *b, int out) {
  State *t = (State *)s;
#define MOVE(x, n) (out ? memcpy(b, x, n) : memcpy(x, b, n), b += n)
  MOVE(t->c, sizeof(Committee) * K); MOVE(&t->faults, 1 + ON(CLAIMS));
  for (int h = 0; h < H; h++) { for (int k = 0; k < K; k++) if (IN(k, h)) MOVE(&t->h[h].p[k], WIDE); MOVE(&t->h[h].held, 4); }
}
static uint64_t print(const uint8_t *b) {
  uint64_t x = 0x9e3779b97f4a7c15u, w;
  for (size_t i = 0; i < PACKED; i += 8) { memcpy(&w, b + i, 8); x = (x ^ w) * 0xff51afd7ed558ccdu; x ^= x >> 32; x *= 0xc4ceb9fe1a85ec53u; x ^= x >> 29; }
  return x | 1;
}
static void *grow(void *p, size_t n) { p = realloc(p, n); if (!p) { puts("NOT FINISHED (memory)"); exit(2); } return p; }

int main(int argc, char **argv) {
  if (argc < 8) return fprintf(stderr, "usage: search T f over faults runs grain LAYOUT ...\n"), 2;
  T = atoi(argv[1]); F = atoi(argv[2]); G = atoi(argv[3]); FAULTS = atoi(argv[4]); RUNS = atoi(argv[5]); GRAIN = atoi(argv[6]);
  if (RUNS < 1 || RUNS > 2) return fprintf(stderr, "runs must be 1 or 2\n"), 2;
  static State s, t, first;
  int keys = 0, made = 0;
  for (char *c = argv[7]; *c; c++)
    if (strchr("GFMD", *c) && K == MAXK) return fprintf(stderr, "too many committees\n"), 2;
    else if (strchr("GFMD", *c)) made |= (*c == 'F') << K, dealt |= (*c == 'D') << K, gen[K++] = *c == 'G' || *c == 'F';
    else if (*c != ',') { int h = *c <= '9' ? *c - '0' : *c - 'a' + 10; if (!K || h < 0 || h >= MAXH) return fprintf(stderr, "bad host %c\n", *c), 2; member[K - 1] |= 1 << h; size[K - 1]++; if (h >= H) H = h + 1; }
  size_t limit = 400000000;
  for (int i = 8; i < argc; i++) {
    int j = 0;
    if (!strncmp(argv[i], "only:", 5)) { only = argv[i] + 5; continue; }
    if (!strncmp(argv[i], "limit:", 6)) { limit = atol(argv[i] + 6); continue; }
    while (changes[j] && strcmp(changes[j], argv[i])) j++;
    if (!changes[j]) return printf("no change named %s\n", argv[i]), 2;
    on[j] = 1;
  }
  WIDE += ON(ADDS) || ON(FAILS);
  for (int k = 0; k < K; k++) {
    first.c[k].source = MAXK;
    EACH(k, h) { group[h] |= 1 << k; if (gen[k]) first.h[h].p[k].word = OPEN, first.h[h].p[k].secrets = 1; }
    for (int r = 0; r < (made >> k & 1 ? 1 : RUNS); r++) if (gen[k] && keys < 3) keyof[k][r] = ++keys;
    if (dealt >> k & 1) {
      first.c[k].key = keyof[k][0] = keyof[k][1] = ++keys;
      EACH(k, h) first.h[h].p[k] = (Place){.word = OPEN, .secrets = 1, .key = ON(DEALER_UNNAMED) ? 0 : keys};
    }
    if (!(made >> k & 1)) continue;
    first.c[k].run[0].key = keys; first.c[k].run[0].file = 1;
    EACH(k, h) { Place *p = &first.h[h].p[k]; p->word = STORED; p->share = 1; p->key = keys; p->mark = p->echo = ON(MARKS); }
  }
  if (keys > 3) return fprintf(stderr, "too many keys\n"), 2;
  BYTES = sizeof(State) - sizeof(Host) * (MAXH - H);
  PACKED = sizeof(Committee) * K + 1 + ON(CLAIMS) + 4 * H;
  for (int k = 0; k < K; k++) PACKED += WIDE * size[k];
  PACKED = (PACKED + 7) & ~7;
  static Act acts[4096];
  int n = 0;
  for (int kind = 0; kind < KINDS; kind++) for (int h = 0; h < H; h++) for (int k = 0; k < K; k++) for (int r = 0; r < RUNS; r++)
    for (int j = 0; j < K; j++) for (int q = 0; q < 2; q++) for (int x = 0; x <= keys; x++) {
      int whole = kind == NAME || kind == MAKE || kind == DEAL || kind == FILE_ || kind == CANCEL || kind == ASK || kind == CLAIM;
      int host = kind == CRASH || kind == LOSE || kind == POWER || kind == BADFILE || kind == REMOVE;
      int byrun = kind == BEGIN || kind == MAKE || kind == DEAL || kind == ECHO || kind == STORE || kind == MARK || kind == FILE_ || kind == CUT || kind == FAIL || kind == ASK;
      int off = kind == ADD ? !ON(ADDS) : kind == WAKE ? !ON(LATE_READ) : kind == ASK ? !ON(DEAD) : kind == CLAIM ? !ON(CLAIMS) || k
              : kind == BADFILE || kind == REMOVE ? !ON(BADS) : kind > ADD && !ON(FAILS);
      if (off || (whole && h) || (host && k) || (!byrun && r) || (kind != NAME && x)) continue;
      int two = kind == FAIL || kind == BADFILE || (kind == STEP && ON(FAILS)) || (kind == CRASH && ON(EARLY_ACTS));
      if (kind != NAME && kind != DEAL && !(kind == HAND && ON(READ_TAKE)) && (j || (q && !two))) continue;
      if ((!whole && !host && kind != HAND && kind != TEST && !IN(k, h)) || (kind == MAKE && !keyof[k][r] && !ON(DEAL_LATER))) continue;
      if (n == 4096) return fprintf(stderr, "too many moves\n"), 2;
      acts[n++] = (Act){kind, h, k, r, j, q, x};
    }
  size_t slots = 1 << 20, seen = 1, room = 1 << 16, now = 1, next = 0, base = 0, roomnow = 1 << 10, roomnext = 1 << 10;
  uint64_t *table = calloc(slots, 8);
  uint32_t *parent = malloc(room * 4);
  uint16_t *move = malloc(room * 2);
  uint8_t *here = calloc(roomnow, PACKED), *there = calloc(roomnext, PACKED), b[512] = {0};
  pack(&first, here, 1); table[print(here) & (slots - 1)] = print(here);
  for (; now; ) {                                         /* breadth first, level by level */
    for (size_t i = 0; i < now; i++) {
      pack(&s, here + i * PACKED, 0);
      checking = 1;
      const char *bad = check(&s);
      checking = 0;
      if (bad) {
        static int path[256], name[MAXH];
        int d = 0;
        for (size_t e = base + i; e; e = parent[e]) { if (d == 256) abort(); path[d++] = move[e]; }
        printf("%s after %zu states\n   ", bad, seen);
        for (int h = 0; h < H; h++) name[h] = h;
        for (s = first; d--; s = t) {
          Act a = acts[path[d]];
          apply(&s, a, &t);
          printf(" %s", kinds[a.kind]);
          if (a.kind == NAME) printf("(K%d,key%d,order%d)", a.k, a.x, t.c[a.k].order);
          else if (a.kind == DEAL) printf("(K%d%c>K%d%c)", a.j, 'a' + a.q, a.k, 'a' + a.r);
          else if (a.kind == MAKE || a.kind == FILE_ || a.kind == CANCEL || a.kind == ASK) printf("(K%d%c)", a.k, 'a' + a.r);
          else if (a.kind == CLAIM) printf("(%d)", t.claimed);
          else if (a.kind == FAIL) printf("(h%d,K%d%c%s)", name[a.h], a.k, 'a' + a.r, a.q ? ",misread" : "");
          else if (a.kind == CRASH || a.kind == LOSE || a.kind == POWER || a.kind == BADFILE || a.kind == REMOVE) printf("(h%d%s)", name[a.h], !a.q ? "" : a.kind == CRASH ? ",unread" : ",passing");
          else if (a.kind == BEGIN || a.kind == STORE || a.kind == ECHO || a.kind == CUT) printf("(h%d,K%d%c)", name[a.h], a.k, 'a' + a.r);
          else printf("(h%d,K%d%s)", name[a.h], a.k, a.q ? ",fails" : "");
          canon(&t, name);
        }
        return puts(""), 1;
      }
      for (int a = 0; a < n; a++) {
        if (!apply(&s, acts[a], &t)) continue;
        canon(&t, 0); pack(&t, b, 1);
        uint64_t x = print(b), at = x & (slots - 1);
        while (table[at] && table[at] != x) at = (at + 1) & (slots - 1);
        if (table[at]) continue;
        table[at] = x;
        if (seen == room) { room *= 2; parent = grow(parent, room * 4); move = grow(move, room * 2); }
        parent[seen] = base + i; move[seen++] = a;
        if (next == roomnext) there = grow(there, (roomnext *= 2) * PACKED);
        memcpy(there + next++ * PACKED, b, PACKED);
        if (seen * 10 > slots * 7) {
          uint64_t *wide = grow(0, slots * 16);
          memset(wide, 0, slots * 16);
          for (size_t e = 0; e < slots; e++) if (table[e]) {
            for (at = table[e] & (2 * slots - 1); wide[at]; ) at = (at + 1) & (2 * slots - 1);
            wide[at] = table[e];
          }
          free(table); table = wide; slots *= 2;
        }
        if (seen > limit) return printf("NOT FINISHED after %zu states\n", seen), 2;
      }
    }
    uint8_t *x = here; here = there; there = x;
    size_t y = roomnow; roomnow = roomnext; roomnext = y;
    base += now; now = next; next = 0;
  }
  printf("kept after %zu states\n", seen);
  return 0;
}
