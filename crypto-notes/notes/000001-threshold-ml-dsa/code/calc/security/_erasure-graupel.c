/* Exhaustive search on Graupel's rules for hosts, key files and erasure. erasure-graupel.py compiles and runs it,
 * and states the model. K is specs/graupel-keygen.md, G specs/graupel.md, A, B and C are the tables of section 13 of
 * proofs/graupel-keygen.md, S is Table 4a of proofs/second-committees.md and D Table A of proofs/graupel.md.
 *
 * Use: search T runs crashes fails events LAYOUT [word ...]
 * LAYOUT lists committees, as in G012,M345@2: digits are hosts, and @ gives the order (else the position).
 * G generates a key, F holds one with marks and its file, W holds one with no file, D takes one from an honest dealer,
 * M receives the first key, A takes a key from a dealer of the adversary, and N receives the second key.
 * crashes, fails and events cap crashes, failed reads, and reads, takeovers and losses (9: no cap but the bounds). */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
enum { MAXK = 4, MAXH = 8, MAXP = 12, ADV = 4, ANY = 9, NO = 0, OK = 1, BAD = 2, FALSE_SOURCE = 7 };
typedef struct {
  u64 bind : 2, bkey : 2, keys : 2, note : 1, link : 1, share : 2, srun : 1, strue : 1, tags : 2, mark : 1,           /* disk */
      live : 2, old : 8, batch : 1, tested : 2,                                                                      /* memory */
      drawn : 1, had : 1, echo : 2, last : 2, after : 1, said : 1, given : 1, exposed : 1, faulty : 1, missed : 1, pad : 24;             /* history */
} Place;
typedef struct {
  u64 up : 1, ctrl : 1, gone : 1, files : 5, torn : 3, table : 6,            /* files by committee; torn and table by key */
      ever : 5, seen : 5, bad : 1, left : 1, named : 4, led : 5, pub : 1, pad : 25;  /* history; then the operator */
} Host;
typedef struct { uint32_t src : 3, srun : 1, S : 4, dealt : 4, jold : 4, jnew : 4, ready : 1, file : 1, pad : 10; } Run;
typedef struct { u64 entered : 4, taken : 4, ckey : 8, deal : 2, dread : 1, marked : 4, over : 4, crashes : 4, fails : 4, events : 4, ever : 5, listed : 1, pad : 19; } Global;
typedef struct { Global g; Run run[MAXK][2]; Host h[MAXH]; Place p[MAXP]; } State;

static const char *words[] = {
  /* one clause dropped or split */
  "table-rewritten", "no-table-again", "table-after-share", "bind-at-tell", "no-floor-at-draw", "file-in-place", "no-bar",
  "failed-file-gives-way", "erase-before-file", "no-repeat-at-start", "lower-file-stays", "key-not-from-share", "share-first",
  "runs-stay", "batches-stay", "keys-stay", "link-stays", "tags-stay", "equal-erases", "any-key-erases", "any-order-erases",
  "no-mark", "mark-some-tags", "echo-first", "store-twice", "no-file-test-at-write", "no-keys-test-at-write", "key-after-share",
  "no-note", "no-file-test-at-start", "give-up-keys-of-stored", "give-up-stored", "give-up-unread", "give-up-split", "give-up-keeps-runs",
  "give-up-keeps-tags", "missing-share-is-gone", "retire-stored", "no-order-at-tell", "source-only", "one-word-enters",
  "no-hand-on", "retired-operators-taken", "dealer-keeps", "publish-unreported", "loss-keeps-batch",
  "write-split", "find-by-share", "tags-from-cut", "bind-at-store", "no-order-at-naming", "over-bound", "plain",
  /* added rules */
  "table-beside", "file-whole", "bind-before-last", "source-file", "state-with-runs", "operators-keep-file", "void-key-ends",
  "operators-stay", "erase-on-word", "finish-where-keys-gone", "refuse-on-failure", "refuse-start-too", "file-names-order", "file-leads-at-once", "key-apart", "words-above-n-less-t",
  /* settings and readings */
  "reads", "takeovers", "losses", "silent", "release", "cuts", "tables", "same-table", "false-source", "remove-row", "wide",
  "own-ledgers", "dead-targets", "sound-from-mark", "bar-covers-batch", "marks-tear", "give-ups", "handed", "dealt-table-on-offer", "found-by-committee", "one-run-of-moves", 0};
enum { TABLE_REWRITTEN, NO_AGAIN, TABLE_AFTER, BIND_TELL, NO_FLOOR, FILE_IN_PLACE, NO_BAR, GIVES_WAY, ERASE_FIRST, NO_REPEAT,
  LOWER_STAYS, NOT_FROM_SHARE, SHARE_FIRST, RUNS_STAY, BATCH_STAY, KEYS_STAY, LINK_STAYS, TAGS_STAY, EQUAL_ERASES, ANY_KEY,
  ANY_ORDER, NO_MARK, SOME_TAGS, ECHO_FIRST, STORE_TWICE, NO_FILE_WRITE, NO_KEYS_WRITE, KEY_AFTER, NO_NOTE, NO_FILE_START,
  GIVE_KEYS, GIVE_STORED, GIVE_UNREAD, GIVE_SPLIT, GIVE_RUNS, GIVE_TAGS, MISSING_GONE, RETIRE_STORED, NO_ORDER_TELL, SOURCE_ONLY,
  ONE_WORD, NO_HAND, RETIRED_TAKEN, DEALER_KEEPS, UNREPORTED, LOSS_BATCH, WRITE_SPLIT, BY_SHARE, TAGS_CUT, BIND_STORE, NO_ORDER_NAME, OVER, PLAIN,
  M_TABLE, M_FILE, M_BIND, N2, M_STATE, M_KEPT, M_VOID, M_STAY, M_WORD, M_FINISH, REFUSE, REFUSE_START, N3, LEADS_ONCE, KEY_APART, WIDE_G,
  READS, TAKEOVERS, LOSSES, SILENT, RELEASE, CUTS, TABLES, SAME_TABLE, FALSE_SRC, REMOVE_ROW, WIDE,
  OWN_LED, DEAD, FROM_MARK, BAR_BATCH, MARKS_TEAR, GIVE_UPS, HANDED, ON_OFFER, BY_COM, ONE_MOVE, NWORDS };
static char on[NWORDS];
#define ON(x) on[x]
static const char *claims[] = {"LOST", "ENDED", "TABLE", "STALE", "STALE-UNBOUND", "STALE-UNREAD", "STALE-FLOOR", "STUCK", "GONE", "FROZEN-BAR", "FROZEN-WORDS",
  "FROZEN-FILE", "NAMES", "LINES", 0};
enum { LOST, ENDED, TABLE, STALE, UNBOUND, UNREAD, FLOOR, STUCK, GONE, F_BAR, F_WORDS, F_FILE, NAMES, LINES, NCLAIMS };
static int T, RUNS, CRASHES, FAILS, EVENTS, K, H, P, SZ, advkey, equal;
static int kind[MAXK], order[MAXK], N[MAXK], first[MAXK], base[MAXK], com[MAXP], pos[MAXP], host[MAXP];
#define EACH(k, q) for (int q = first[k]; q < first[k] + N[k]; q++)
#define AT(h, q) for (int q = 0; q < P; q++) if (host[q] == (h))
#define BIT(x) (1u << (x))
static int pc(unsigned x) { return __builtin_popcount(x); }
static int moved(int k) { return kind[k] == 'M' || kind[k] == 'N'; }
static int dealtk(int k) { return kind[k] == 'D' || kind[k] == 'A'; }
static int keyof(const State *s, int k, int r) {                       /* the key of a run: 1 to 3, 0 if not yet named */
  return kind[k] == 'M' ? (int)(s->g.ckey >> 2 * k & 3) : kind[k] == 'G' && base[k] == 1 && r ? 3 : base[k];
}
static int fkey(const State *s, int f) { return f == ADV ? advkey : keyof(s, f, s->run[f][0].file ? 0 : 1); }
static int ford(int f) { return f == ADV ? 7 : order[f]; }
static int exists(const State *s, int f) { return f == ADV ? advkey > 0 : f < K && (s->run[f][0].file || s->run[f][1].file); }
static int single, highest[32];                                         /* one key in all; the highest order in a set of files */
static unsigned ofkey(const State *s, unsigned set, int key) {
  unsigned o = 0;
  if (single || !set) return key == 1 ? set : 0;
  for (int f = 0; f <= ADV; f++) if (set >> f & 1 && fkey(s, f) == key) o |= BIT(f);
  return o;
}
static int top(const State *s, unsigned set, int key) { return highest[ofkey(s, set, key)]; }   /* -1 if no file of this key */
static unsigned all_files(const State *s) { unsigned o = 0; for (int f = 0; f <= ADV; f++) if (exists(s, f)) o |= BIT(f); return o; }
static int tid(int key) { return ON(SAME_TABLE) && key == 2 ? 1 : key; }     /* tables lie under their hash (K.7) */
static int table(const State *s, int h, int key) { return ON(TABLES) ? (int)(s->h[h].table >> 2 * (tid(key) - 1) & 3) : OK; }
static void set_table(State *s, int h, int key, int v) {
  int b = 2 * (tid(key) - 1);
  if (ON(TABLES)) s->h[h].table = (s->h[h].table & ~(3u << b)) | (unsigned)v << b;
}
static int clean(const State *s, int h) { return !s->h[h].ctrl && !s->h[h].gone; }
static int acts(const State *s, int h) { return clean(s, h) && s->h[h].up; }
static int secret(Place p) { return p.keys || p.share || p.tags || p.link || p.mark || p.live || p.old || p.batch; }
static int stands(Place p) { return p.share || (!ON(MISSING_GONE) && (p.tags || p.mark)); }   /* K.9 last lines; A start */
static unsigned exposed(const State *s, int k) { unsigned m = 0; EACH(k, q) m |= (unsigned)s->p[q].exposed << pos[q]; return m; }
static int faults(const State *s, int k) { int n = 0; EACH(k, q) n += s->p[q].faulty; return n; }
static int most(int k) { int g = N[k] - T; return ON(M_KEPT) && !ON(WIDE_G) && g > (N[k] - 1) / 2 ? (N[k] - 1) / 2 : g; }   /* g */
static unsigned full(int k) { return BIT(N[k]) - 1; }
static int kept_words(const State *s, int k);
static int anchored(const State *s, int k) {                            /* the bound g binds from here on */
  if (kind[k] == 'D') return s->g.deal == 1;
  if (ON(DEAD) && ON(M_KEPT)) return exists(s, k) && kept_words(s, k);
  return !ON(DEAD) || (exists(s, k) && !(s->g.over >> k & 1));
}
static int late(const State *s, int k) {                                /* a read is no fault from here on */
  return exists(s, k) || (kind[k] == 'D' && s->g.deal == 1) || (ON(FROM_MARK) && (s->g.marked >> k & 1));
}
static int operators_keep(const State *s, int h, int taken);
static int within(const State *s) {                                     /* f = T - 1 exposed and g = N - T faulty places */
  for (int k = 0; k < K; k++) {
    if (kind[k] == 'A' || (advkey && keyof(s, k, 0) == advkey)) continue;
    if (pc(exposed(s, k)) > T - 1) return 0;
    if (anchored(s, k) && faults(s, k) > most(k) + ON(OVER)) return 0;
  }
  return !(ON(M_STAY) || ON(TAKEOVERS)) || operators_keep(s, -1, 0);
}
static int honest_key(const State *s, int key) { return key && key != advkey && !(key == 1 && kind[0] == 'D' && s->g.deal != 1); }
/* A take: the key of a place, by its binding, or by its share if the binding fails; -1 if neither loads */
static int place_key(const State *s, int q, int fb, int fs) {
  Place p = s->p[q];
  if (p.bind == OK && !fb && !(ON(BY_SHARE) && p.had) && !(ON(KEY_AFTER) && !p.bkey && p.share == OK && !fs)) return p.bkey;
  if (p.share == OK && !fs && !ON(NOT_FROM_SHARE)) return keyof(s, com[q], p.srun);
  return (p.bind == NO && !p.share && (ON(BIND_TELL) || ON(BIND_STORE))) || (ON(BY_SHARE) && p.bind == OK && !fb) ? 0 : -1;
}
static int unread(const State *s, int h) {                              /* a place whose key and order fail for good */
  AT(h, q) if (secret(s->p[q]) && place_key(s, q, 0, 0) < 0) return 1;
  return 0;
}
static int barred(const State *s, int h, int key, unsigned fail) {      /* A start: files of the key stand and none loads */
  unsigned f = ofkey(s, s->h[h].files, key);
  return !ON(NO_BAR) && (((f || (s->h[h].torn >> (key - 1) & 1)) && !(f & ~fail)) || ((ON(REFUSE) || ON(N3)) && (f & fail)) ||
    (ON(N3) && top(s, s->h[h].ever, key) > top(s, f, key)));
}
static int floor_ok(const State *s, int h, int key, int o, unsigned fail) {   /* no held file of this key has a higher order */
  return !barred(s, h, key, fail) && top(s, s->h[h].files & ~fail, key) <= o;
}
static void down(State *s, int h) {                                     /* a crash clears memory */
  s->h[h].up = 0;
  if (CRASHES < ANY) s->g.crashes++;
  AT(h, q) s->p[q].live = s->p[q].old = s->p[q].batch = s->p[q].tested = 0;
}
static int may_crash(const State *s) { return CRASHES == ANY || (int)s->g.crashes < CRASHES; }
static int may_fail(const State *s, int n) { return FAILS == ANY || (int)s->g.fails + n <= FAILS; }
static void failed(State *s, int n) { if (FAILS < ANY) s->g.fails += n; }
static int event(State *s) { if (EVENTS == ANY) return 1; if ((int)s->g.events >= EVENTS) return 0; s->g.events++; return 1; }
static int lead(const State *s, unsigned led, int key) {                /* B: the committee of the highest file, or the first */
  int o = top(s, led, key);
  for (int k = 0; k < K; k++) if (o >= 0 ? (led >> k & 1 && fkey(s, k) == key && order[k] == o) : (!moved(k) && (keyof(s, k, 0) == key || keyof(s, k, 1) == key))) return k;
  return 0;
}
static int operator_ok(const State *s, int h) { return !s->h[h].bad && !s->h[h].left; }
static int can_name(const State *s, int h, int k) {                     /* B name: an order above all in the ledger */
  if (!equal || ON(NO_ORDER_NAME) || (s->h[h].named >> k & 1)) return 1;
  for (int j = 0; j < K; j++) if (j != k && (s->h[h].named >> j & 1) && order[j] == order[k] && keyof(s, j, 0) == keyof(s, k, 0)) return 0;
  return 1;
}
static void name(State *s, int h, int k) { if (equal && !ON(NO_ORDER_NAME) && !s->h[h].bad) s->h[h].named |= BIT(k); }
static int may_tell(const State *s, int h, int k) {                     /* B tell: approved, entered, none equal or higher entered */
  if (!operator_ok(s, h)) return 0;
  if (!moved(k)) { EACH(k, q) if (!s->p[q].drawn) return 0; return 1; }
  if (!(s->g.entered >> k & 1) || !can_name(s, h, k)) return 0;
  if (ON(NO_ORDER_TELL)) return 1;
  for (int j = 0; j < K; j++) if (j != k && (s->g.entered >> j & 1) && keyof(s, j, 0) == keyof(s, k, 0) && order[j] >= order[k]) return 0;
  return 1;
}
static int kept_words(const State *s, int k) {                          /* M: operators of more than g lines keep a file on k */
  int n = 0;
  EACH(k, q) n += s->p[q].said || s->h[host[q]].bad;
  return n > most(k);
}

#include <stdarg.h>
static void (*sink)(const State *, const char *);
static int labels;
static void tidy(State *s) {                                            /* forms history, and clears what no step reads */
  for (int k = 0; k < K; k++) if (!moved(k) && kind[k] != 'A')
    for (int r = 0; r < (kind[k] == 'G' ? RUNS : 1); r++) {             /* C: a key is taken on T reports, or on the dealer's string */
      int n = 0, own = 0;
      EACH(k, q) { int st = s->p[q].echo == r + 1 || (s->p[q].share == OK && s->p[q].srun == r); n += st || s->p[q].exposed; own += st && !s->p[q].exposed; }
      int take = kind[k] == 'D' ? s->g.deal == 1 : n >= T && own;
      if (take && (!ON(N2) || kind[k] == 'D' || exists(s, k)) && (!ON(M_KEPT) || kept_words(s, k))) s->g.taken |= BIT(keyof(s, k, r));
    }
  for (int q = 0; q < P; q++) {
    Place *p = &s->p[q];
    if (p->exposed && p->faulty) { Place z = {0}; z.drawn = z.exposed = z.faulty = 1; z.said = p->said;
      if (!s->h[host[q]].ctrl) { z.bind = p->bind; z.bkey = p->bkey; } *p = z; }
    if (!secret(*p) && !p->tested) p->missed = p->after = p->given = 0;
    if (!p->share) p->srun = p->strue = 0;
  }
  for (int k = 0; k < K; k++) if (moved(k)) for (int r = 0; r < RUNS; r++) {
    Run *u = &s->run[k][r];
    if (u->ready) u->S = u->jold = u->dealt = 15; else if (u->S) u->jold &= u->S;
  }
  for (int h = 0; h < H; h++) {
    Host *x = &s->h[h];
    for (int key = 1; key <= 3; key++) if (ofkey(s, x->files, key)) x->torn &= ~BIT(key - 1);
    if (!clean(s, h)) { x->up = x->files = x->torn = x->table = x->ever = x->seen = 0; }
    if (!x->up) x->seen = 0;
    if (x->bad) x->named = x->pub = x->left = 0;
    if (ON(OWN_LED) && (x->bad || x->left)) x->led = 0;
  }
}
static void emit(State *s, const char *fmt, ...) {
  char text[200] = "";
  if (!within(s)) return;
  tidy(s);
  if (labels) { va_list a; va_start(a, fmt); vsnprintf(text, sizeof text, fmt, a); va_end(a); }
  sink(s, text);
}
#define COPY State n; memcpy(&n, s, SZ)
static const char *fname(int f) { static const char *t[] = {"file K0", "file K1", "file K2", "file K3", "file of the adversary's key"}; return t[f]; }
static const char *failtext(unsigned ff, unsigned fb, unsigned fs) {
  static char t[400]; t[0] = 0;
  if (!labels) return t;
  for (int f = 0; f <= ADV; f++) if (ff >> f & 1) sprintf(t + strlen(t), ";%s fails", fname(f));
  for (int q = 0; q < P; q++) { if (fb >> q & 1) sprintf(t + strlen(t), ";binding K%d fails", com[q]); if (fs >> q & 1) sprintf(t + strlen(t), ";%s K%d fails", ON(BY_COM) ? "committee" : "share", com[q]); }
  return t;
}
static int due(const State *s, int q, unsigned held, int key) {         /* K.9 step 3: places of this key below the file */
  int k = com[q];
  for (int f = 0; f <= ADV; f++) if (held >> f & 1 && key > 0 && (fkey(s, f) == key || ON(ANY_KEY))) {
    if (ON(SOURCE_ONLY)) { if (f < K && (int)s->run[f][s->run[f][0].file ? 0 : 1].src == k + 1) return 1; continue; }
    if (ON(ANY_ORDER) ? f != k : order[k] < ford(f) + (ON(EQUAL_ERASES) && f != k)) return 1;
  }
  return 0;
}
/* Step 3 on the files that load. It stops after "cut" writes, and gives the number of writes that it made. */
static int step3(State *s, int h, unsigned held, unsigned fb, unsigned fs, int cut) {
  int w = 0;
#define WRITE(cond, act) if (cond) { if (w == cut) return w; act; w++; }
  unsigned list = 0;
  AT(h, q) {
    int key = place_key(s, q, fb >> q & 1, fs >> q & 1);
    Place *p = &s->p[q];
    if (key < 0) p->missed = secret(*p);                                /* A start: no key or order loads, so it counts as live */
    else if (ofkey(s, held, key)) p->missed = 0;
    if (!due(s, q, held, key) && !(ON(M_FINISH) && !p->keys && secret(*p))) continue;
    list |= BIT(q);
    p->batch = ON(BATCH_STAY) && s->h[h].up && (p->batch || p->share == OK);
    if (!ON(RUNS_STAY)) p->live = p->old = 0;                           /* runs, batches, sessions, approvals, leaves */
  }
  AT(h, q) if (list >> q & 1) {
    Place *p = &s->p[q];
    if (ON(BY_COM) && fs >> q & 1) { WRITE(p->keys, p->keys = NO) WRITE(p->link, p->link = 0) p->missed = 1; continue; }   /* G.12.1: record and mark lie under the place */
    if (ON(SHARE_FIRST)) { WRITE(p->share, p->share = NO) }
    WRITE(p->keys && !ON(KEYS_STAY), p->keys = NO)                      /* ML-KEM key and hk */
    WRITE(p->share == OK, p->share = BAD)                               /* pair keys and coin key lie in the record */
    WRITE(p->mark, p->mark = 0)
    WRITE(p->tags && !ON(TAGS_STAY), p->tags = NO)
    WRITE(p->link && !ON(LINK_STAYS), p->link = 0)
    WRITE(p->share, p->share = NO)                                      /* shares last */
  }
  return w;
}
static void finish(const State *s, int h, unsigned held, unsigned ff, unsigned fb, unsigned fs, const char *act) {
  COPY;
  int total = step3(&n, h, held, fb, fs, -1);
  n.h[h].up = 1; n.h[h].seen |= held;
  emit(&n, "%s%s)", act, failtext(ff, fb, fs));
  if (ON(CUTS) && may_crash(s)) for (int c = 0; c < total; c++) {
    memcpy(&n, s, SZ); step3(&n, h, held, fb, fs, c); down(&n, h);
    emit(&n, "%s%s;crash after %d writes of step 3)", act, failtext(ff, fb, fs), c);
  }
}
/* Each choice of failed reads that changes step 3: the binding of a due place, with its share if this loads */
static void with_failures(const State *s, int h, unsigned held, unsigned ff, const char *act) {
  unsigned can = 0;
  if (!ON(s->h[h].up ? REFUSE : REFUSE_START)) AT(h, q) if (secret(s->p[q]) && !s->p[q].exposed && due(s, q, held, place_key(s, q, 0, 0))) can |= BIT(q);
  for (unsigned m = can;; m = (m - 1) & can) {
    unsigned fb = 0, fs = 0;
    for (int q = 0; q < P; q++) if (m >> q & 1) {
      if (s->p[q].bind == OK && !(ON(BY_SHARE) && s->p[q].had) && !(ON(BY_COM) && s->p[q].share == OK)) fb |= BIT(q);
      if (s->p[q].share == OK && !ON(NOT_FROM_SHARE)) fs |= BIT(q);
    }
    if (may_fail(s, pc(fb) + pc(fs))) { COPY; failed(&n, pc(fb) + pc(fs)); finish(&n, h, held, ff, fb, fs, act); }
    if (!m) break;
  }
}
static void start(const State *s, int h) {                              /* A: a start */
  unsigned all = ON(REFUSE_START) ? 0 : s->h[h].files;
  char act[40]; sprintf(act, "start(h%d", h);
  if (ON(REFUSE_START) && unread(s, h)) return;
  for (unsigned ff = all;; ff = (ff - 1) & all) {
    if (may_fail(s, pc(ff))) {
      COPY; failed(&n, pc(ff));
      unsigned held = s->h[h].files & ~ff;
      if (!ON(LOWER_STAYS)) for (int f = 0; f <= ADV; f++)              /* a file goes where a higher one of its key loads */
        if (held >> f & 1 && top(s, held, fkey(s, f)) > ford(f)) { held &= ~BIT(f); n.h[h].files &= ~BIT(f); }
      if (ON(NO_REPEAT)) { n.h[h].up = 1; n.h[h].seen = held; emit(&n, "%s%s)", act, failtext(ff, 0, 0)); }
      else with_failures(&n, h, held, ff, act);                         /* step 3 again before any other act */
    }
    if (!ff) break;
  }
}
static void take(const State *s, int h, int f) {                        /* A: take a file */
  int key = fkey(s, f), mine = 0, word = operator_ok(s, h) && (s->h[h].led >> f & 1);
  AT(h, q) { int pk = place_key(s, q, 0, 0); mine |= pk == key || (ON(ANY_KEY) && pk > 0); }
  if ((!mine || (ON(REFUSE) && unread(s, h))) && ON(HANDED) && key != advkey && top(s, s->h[h].seen, key) < ford(f)) {   /* K.9 step 2: it drops a file of a key that none of its places has */
    COPY; n.h[h].ever |= BIT(f); n.h[h].seen |= BIT(f); emit(&n, "drop(h%d,%s)", h, fname(f));
  }
  if (!mine || (ON(M_WORD) && !word && key != advkey) || (ON(REFUSE) && unread(s, h))) return;
  if (ON(M_KEPT) && key != advkey) { if (!operator_ok(s, h) || !kept_words(s, f)) return; word = 1; }
  unsigned all = ofkey(s, s->h[h].files, key);
  char act[60];
  for (unsigned ff = all;; ff = (ff - 1) & all) {
    int need = !ON(NO_BAR) && !ON(GIVES_WAY) && (all || (s->h[h].torn >> (key - 1) & 1)) && !(all & ~ff);
    if (may_fail(s, pc(ff)) && (!need || word || key == advkey) && !(ff && ON(REFUSE))) {      /* where none loads, a file comes only as a word */
      COPY; failed(&n, pc(ff));
      int o = top(s, all & ~ff, key), write = o < ford(f) || (o == ford(f) && ON(FILE_IN_PLACE)) || (ON(ANY_ORDER) && !(all >> f & 1));
      unsigned held = write ? BIT(f) : all & ~ff;
      sprintf(act, "%s(h%d,%s", need ? "hand" : "take", h, fname(f));
      if (write) {
        if (ON(CUTS) && may_crash(s)) {                                 /* the write of the file is cut */
          State c; memcpy(&c, &n, SZ);
          if (ON(ERASE_FIRST)) step3(&c, h, held, 0, 0, 1);
          if (ON(FILE_IN_PLACE)) c.h[h].files &= ~all;
          else c.h[h].files &= ~BIT(f);                                 /* over a copy of itself that failed */
          if (!ON(M_FILE)) c.h[h].torn |= BIT(key - 1); else c.h[h].files = n.h[h].files;
          down(&c, h); emit(&c, "%s%s;crash in the write of the file)", act, failtext(ff, 0, 0));
        }
        if (ON(FILE_IN_PLACE)) n.h[h].files &= ~all;
        n.h[h].files |= BIT(f); n.h[h].ever |= BIT(f); n.g.ever |= BIT(f);
        if (ON(CUTS) && may_crash(s) && (all & ~ff & ~BIT(f)) && !ON(FILE_IN_PLACE)) {
          State c; memcpy(&c, &n, SZ); down(&c, h); emit(&c, "%s%s;crash before the lower file goes)", act, failtext(ff, 0, 0));
        }
        if (!ON(ANY_ORDER)) n.h[h].files &= ~(all & ~ff & ~BIT(f));     /* the held file goes once the new one is durable */
      }
      n.h[h].seen &= ~ofkey(s, 31, key);
      with_failures(&n, h, held, ff, act);
    }
    if (!ff) break;
  }
}

#define FILE_FAILS(h, key, ff) for (unsigned all_ = ofkey(s, s->h[h].files, key), ff = all_, go_ = 1; go_; go_ = ff != 0, ff = (ff - 1) & all_) if (may_fail(s, pc(ff)))
static int write_table(State *n, int h, int key, int fail, const char *act) {   /* K.7 step 3; A write. Gives 0 if no such act */
  int t = table(n, h, key);
  if (!ON(TABLES) || (t == OK && !fail && !ON(TABLE_REWRITTEN))) return !fail;  /* a copy that reads whole is not written again */
  if (fail && (t != OK || ON(TABLE_REWRITTEN) || !may_fail(n, 1))) return 0;
  failed(n, fail);
  if (ON(CUTS) && may_crash(n)) {
    State c; memcpy(&c, n, SZ);
    if (!ON(M_TABLE)) set_table(&c, h, key, BAD);
    down(&c, h); emit(&c, "%s%s;crash in the write of the table)", act, fail ? ";table fails" : "");
  }
  set_table(n, h, key, OK);
  return 1;
}
static int write_tests(const State *s, int q, int key, unsigned ff) {   /* K.10 round 32; A write */
  Place p = s->p[q];
  if (stands(p) && !ON(STORE_TWICE)) return 0;
  if (p.bind == BAD || (p.bind == NO && !ON(BIND_STORE) && !(ON(BIND_TELL) && !moved(com[q]))) || (p.bkey && p.bkey != key)) return 0;
  if (!ON(NO_FILE_WRITE) && !floor_ok(s, host[q], key, order[com[q]], ff)) return 0;
  return p.keys == OK || ON(NO_KEYS_WRITE);
}
static void write_share(const State *s, int q, int r, int truth, const char *act) {   /* binding, record, tags, in this order */
  int k = com[q], h = host[q], key = keyof(s, k, r), cut = ON(CUTS) && may_crash(s), tags = !dealtk(k);
  COPY; State c; Place *p = &n.p[q];
  if (p->tested < 3) p->tested = 0;
  if (ON(ECHO_FIRST) && tags) p->echo = r + 1;
#define CUT(change, text) if (cut) { memcpy(&c, &n, SZ); change; down(&c, h); emit(&c, "%s;crash " text ")", act); }
  if (!p->bkey && !ON(KEY_AFTER)) { CUT(c.p[q].bind = ON(KEY_APART) ? p->bind : BAD, "in the write of the key into the binding") p->bind = OK; p->bkey = key; CUT(, "before the share") }
  p->had = 1; p->mark = 0;
  CUT((c.p[q].share = BAD, c.p[q].tags = NO, c.p[q].echo = ON(TAGS_CUT) && tags ? r + 1 : c.p[q].echo), "in the write of the share")
  p->share = OK; p->srun = r; p->strue = truth;
  if (tags) { CUT(c.p[q].tags = NO, "before the tags") CUT(c.p[q].tags = BAD, "in the write of the tags") p->tags = OK; p->echo = r + 1; }
  if (!p->bkey) { p->bind = OK; p->bkey = key; }
  if (ON(TABLE_AFTER) && table(&n, h, key) != OK) { CUT(, "before the table") set_table(&n, h, key, OK); }
  p->live = ON(STORE_TWICE) ? p->live & ~BIT(r) : 0;                    /* the session and all other runs of the place end */
  emit(&n, "%s%s)", act, truth ? "" : ";false share");
}
static void store(const State *s, int q, int r) {
  int k = com[q], h = host[q], key = keyof(s, k, r), over = pc(exposed(s, k)) > N[k] - T;
  char act[60]; sprintf(act, "%s(h%d,K%d%c", dealtk(k) ? "record" : "store", h, k, 'a' + r);
  for (int fail = 0; fail < 2; fail++) {
    State t; memcpy(&t, s, SZ);
    int later = ON(TABLE_AFTER) || (dealtk(k) && !ON(TABLE_REWRITTEN));    /* D take: the record may come before its table */
    if (later ? fail : !write_table(&t, h, key, fail, act)) continue;
    FILE_FAILS(h, key, ff) {
      if (ff && write_tests(&t, q, key, 0)) continue;
      State n; memcpy(&n, &t, SZ); failed(&n, pc(ff));
      char a2[200]; snprintf(a2, sizeof a2, "%s%s%s", act, fail ? ";table fails" : "", failtext(ff, 0, 0));
      if (!write_tests(&n, q, key, ff)) {                               /* a refusal ends the run, or the key of the link */
        if (ff) continue;
        if (dealtk(k)) n.p[q].link = 0; else n.p[q].live &= ~BIT(r);
        emit(&n, "%s;refused)", a2); continue;
      }
      if (ON(WRITE_SPLIT)) { n.p[q].tested = r + 1; emit(&n, "%s;test only)", a2); continue; }
      int real = !moved(k) || s->run[k][r].ready == 1 ? s->run[k][r].src != FALSE_SOURCE : 0;
      if (real) write_share(&n, q, r, 1, a2);
      if (over && kind[k] != 'D') write_share(&n, q, r, 0, a2);          /* K.11: beyond g the test of shares binds nothing */
    }
  }
}
static int can_mark(const State *s, int q, int r) {                     /* K.7 step 4: all expected tags */
  int k = com[q], n = 0;
  if (s->p[q].tags != OK) return 0;
  EACH(k, x) n += x != q && (s->p[x].echo == r + 1 || s->p[x].exposed);
  return n >= (ON(SOME_TAGS) ? T - 1 : N[k] - 1);
}
static void sign(const State *s, int k, int r) {                        /* K.9 step 1: T signers, each unexposed one with its mark */
  int key = keyof(s, k, r), leading = top(s, all_files(s), key) <= order[k];
  unsigned ex = exposed(s, k), can = 0;
  if (s->run[k][r].file || !key || key == advkey) return;
  if (ON(DEALER_KEEPS) && s->g.dread && key == 1) { COPY; n.run[k][r].file = 1; emit(&n, "dealer-signs(K%d)", k); return; }
  EACH(k, q) {
    Place p = s->p[q];
    if (!p.exposed && acts(s, host[q]) && p.share == OK && p.srun == r && p.strue && table(s, host[q], key) == OK &&
        !(ON(BAR_BATCH) && barred(s, host[q], key, 0)) && (p.mark || dealtk(k) || ON(NO_MARK) || (!ON(FROM_MARK) && can_mark(s, q, r)))) can |= BIT(pos[q]);
  }
  int over = faults(s, k) > most(k) + ON(OVER);
  if (over && leading && kind[k] != 'D' && !ON(M_KEPT)) return;                        /* the bound g binds each committee with a leading file */
  for (unsigned u = can; u; u = (u - 1) & can) if (pc(u) == T - pc(ex)) {
    COPY; n.run[k][r].file = 1;
    if (over) n.g.over |= BIT(k);
    EACH(k, q) if (u >> pos[q] & 1 && !dealtk(k) && (!ON(NO_MARK) || can_mark(s, q, r))) n.p[q].mark = 1;
    char who[20] = ""; EACH(k, q) if (u >> pos[q] & 1) sprintf(who + strlen(who), ",h%d", host[q]);
    emit(&n, "sign-file(K%d%c%s)", k, 'a' + r, who);
  }
}
static int source_told(const State *s, int h, int j, int sr, int key) { /* B tell: a valid file on it, or words for T of its lines */
  int n = 0;
  if (s->run[j][sr].file && (top(s, s->h[h].led, key) >= order[j] || ON(M_KEPT))) return 1;
  if (ON(N2)) return 0;
  EACH(j, q) n += s->p[q].echo == sr + 1 || (s->p[q].share == OK && s->p[q].srun == sr) || s->h[host[q]].ctrl;
  return n >= T;
}
static int start_test(const State *s, int h, int key, int o, unsigned ff) {   /* A start a run: no file above either committee */
  return ON(NO_FILE_START) ? !ff : floor_ok(s, h, key, o, ff) && (!ff || !floor_ok(s, h, key, o, 0));
}
static void begin_new(const State *s, int q, int r) {                   /* tell and start, new side */
  int k = com[q], h = host[q], key = keyof(s, k, r);
  Place p = s->p[q];
  if ((ON(ONE_MOVE) && moved(k) && r) || s->run[k][r].jnew >> pos[q] & 1 || !may_tell(s, h, k) || p.keys != OK || (stands(p) && !ON(STORE_TWICE))) return;
  if (p.bind == BAD || (p.bind == NO && !ON(BIND_TELL) && !ON(BIND_STORE))) return;
  if (!moved(k)) {
    if (p.bkey || (p.note && !ON(NO_NOTE))) return;
    COPY; n.p[q].live |= BIT(r); n.run[k][r].jnew |= BIT(pos[q]); emit(&n, "begin(h%d,K%d%c)", h, k, 'a' + r);
    return;
  }
  if (!ON(NO_AGAIN) && table(s, h, key) != OK) return;                  /* K.8: it holds the table and loads it */
  for (int j = 0; j <= K; j++) for (int sr = 0; sr < RUNS; sr++) {
    int src = j == K ? FALSE_SOURCE : j + 1, bad = 0;
    if (s->run[k][r].src && ((int)s->run[k][r].src != src || (int)s->run[k][r].srun != sr)) continue;
    if (j == K) { EACH(lead(s, s->h[h].led, key), x) bad |= s->h[host[x]].bad; if (!ON(FALSE_SRC) || sr || !bad) continue; }
    else if (j == k || keyof(s, j, sr) != key || order[j] >= order[k] || !source_told(s, h, j, sr, key)) continue;   /* R2 */
    FILE_FAILS(h, key, ff) if (start_test(s, h, key, j == K ? order[k] : order[j], ff)) {
      COPY; failed(&n, pc(ff)); name(&n, h, k);
      if (p.bind == NO && !ON(BIND_STORE)) { n.p[q].bind = OK; n.p[q].bkey = key; }
      n.run[k][r].src = src; n.run[k][r].srun = sr; n.p[q].live |= BIT(r); n.run[k][r].jnew |= BIT(pos[q]);
      if (j == K) emit(&n, "begin(h%d,K%d%c from a false source)", h, k, 'a' + r);
      else emit(&n, "begin(h%d,K%d%c from K%d%c%s)", h, k, 'a' + r, j, 'a' + sr, failtext(ff, 0, 0));
    }
  }
}
static void begin_old(const State *s, int q, int k, int r) {            /* tell and start, old side: R1, R2 */
  int j = com[q], h = host[q];
  Place p = s->p[q]; Run u = s->run[k][r];
  int key = keyof(s, k, r);
  if ((ON(ONE_MOVE) && r) || p.share != OK || p.keys != OK || keyof(s, j, p.srun) != key || order[j] >= order[k] || table(s, h, key) != OK) return;
  if ((u.src && (u.src != j + 1 || u.srun != p.srun)) || u.jold >> pos[q] & 1 || (u.S && !(u.S >> pos[q] & 1)) || !may_tell(s, h, k)) return;
  FILE_FAILS(h, key, ff) if (start_test(s, h, key, order[j], ff)) {
    COPY; failed(&n, pc(ff)); name(&n, h, k);
    n.run[k][r].src = j + 1; n.run[k][r].srun = p.srun; n.run[k][r].jold |= BIT(pos[q]); n.p[q].old |= BIT(2 * k + r);
    n.h[h].pub = ON(REMOVE_ROW);
    emit(&n, "begin-old(h%d,K%d%c to K%d%c%s)", h, j, 'a' + p.srun, k, 'a' + r, failtext(ff, 0, 0));
  }
}
static void deal(const State *s, int q, int k, int r) {                 /* K.8 steps 2 and 3 */
  int j = com[q];
  Run u = s->run[k][r];
  if ((u.jnew | exposed(s, k)) != full(k)) return;
  unsigned can = u.jold | exposed(s, j);
  for (unsigned S = can; S; S = (S - 1) & can) if (u.S ? S == u.S : pc(S) == T && S >> pos[q] & 1) {
    COPY; n.run[k][r].S = S; n.run[k][r].dealt |= BIT(pos[q]); n.p[q].old &= ~BIT(2 * k + r);
    emit(&n, "deal(h%d,K%d to K%d%c)", host[q], j, k, 'a' + r);
  }
}
static void lists(const State *s, int k, int r) {                       /* K.8 steps 4 to 6 at all unexposed new places */
  Run u = s->run[k][r];
  int over = pc(exposed(s, k)) > N[k] - T, truth = u.src != FALSE_SOURCE;
  if (u.ready || !u.src) return;
  if (truth) {
    if (!u.S || (u.S & ~(u.dealt | exposed(s, u.src - 1)))) return;
    EACH(u.src - 1, x) if (u.dealt >> pos[x] & 1 && s->p[x].share == OK && !s->p[x].strue) truth = 0;
  }
  if (!truth && !over) return;                                          /* R3 to R5 */
  EACH(k, q) if (!s->p[q].exposed && !(s->p[q].live >> r & 1)) return;
  COPY; n.run[k][r].ready = 1;
  if (!truth) n.run[k][r].src = FALSE_SOURCE;
  emit(&n, "lists(K%d%c)", k, 'a' + r);
}

static int operators_keep(const State *s, int h, int taken) {           /* B: the bound of a naming, until a higher file is in each ledger */
  for (int k = 0; k < K; k++) {
    int key = keyof(s, k, 0), bad = 0, out = 0, higher = 1, in = 0;
    EACH(k, q) in |= s->p[q].drawn && (h < 0 || host[q] == h);
    if (kind[k] == 'A' || !key || key == advkey || !in) continue;
    for (int x = 0; x < H; x++) if (operator_ok(s, x) && top(s, s->h[x].led, key) <= order[k]) higher = 0;
    if (higher) continue;
    EACH(k, x) {
      int me = host[x] == h, counts = !(ON(RETIRED_TAKEN) && !secret(s->p[x]) && !s->p[x].exposed);
      bad += counts && ((me && taken) || s->h[host[x]].bad || s->p[x].exposed);
      out += counts && (me || !operator_ok(s, host[x]) || s->p[x].faulty);
    }
    if ((bad > T - 1) || (ON(M_STAY) && out > N[k] - T)) return 0;
  }
  return 1;
}
static void enter(const State *s, int k) {                              /* B enter: words for T lines of the leading committee */
  int key = keyof(s, k, 0), need = ON(ONE_WORD) ? 1 : T, L = -1;
  if (s->g.entered >> k & 1 || !key) return;
  EACH(k, q) if (!s->p[q].drawn) return;                                /* B approve: a confirmation for each line */
  if (key == advkey) { COPY; n.g.entered |= BIT(k); emit(&n, "enter(K%d)", k); return; }
  for (int x = 0; x < H; x++) if (operator_ok(s, x)) {                  /* the words enter each ledger */
    int l = lead(s, s->h[x].led, key), c = 0;
    EACH(l, q) c += s->h[host[q]].bad || (operator_ok(s, host[q]) && can_name(s, host[q], k));
    if (c < need) return;
    L = l;
  }
  if (L < 0) return;
  for (unsigned w = full(L); w; w = (w - 1) & full(L)) if (pc(w) == need) {
    COPY; int ok = 1;
    EACH(L, q) if (w >> pos[q] & 1 && !s->h[host[q]].bad) {
      if (!operator_ok(s, host[q]) || !can_name(s, host[q], k)) ok = 0;
      name(&n, host[q], k); n.h[host[q]].pub = ON(REMOVE_ROW);
    }
    if (!ok) continue;
    n.g.entered |= BIT(k); emit(&n, "enter(K%d on words of K%d)", k, L);
    if (!equal && !ON(REMOVE_ROW)) return;
  }
}
static void draw(const State *s, int q) {                               /* A draw */
  int k = com[q], h = host[q];
  if (s->p[q].drawn || s->h[h].gone) return;
  for (int key = 1; key <= 3; key++) {
    int now = keyof(s, k, 0);
    if (now ? key != now : key == 2) continue;
    if (!(s->g.taken >> key & 1)) continue;
    int used = 0;
    AT(h, x) used += s->p[x].drawn;
    if (s->h[h].ctrl || (ON(TAKEOVERS) && !used)) {                         /* a key that no clean host drew */
      COPY; n.g.ckey |= (u64)(kind[k] == 'M' ? key : 0) << 2 * k; n.h[h].ctrl = 1; n.p[q].drawn = n.p[q].exposed = n.p[q].faulty = 1;
      if (event(&n)) emit(&n, "draw(h%d,K%d;under control)", h, k);
      if (s->h[h].ctrl) continue;
    }
    if (!acts(s, h) || !operator_ok(s, h) || !can_name(s, h, k)) continue;
    FILE_FAILS(h, key, ff) if (ON(NO_FLOOR) ? !ff && !barred(s, h, key, 0) : floor_ok(s, h, key, order[k], ff) && (!ff || !floor_ok(s, h, key, order[k], 0))) {
      COPY; failed(&n, pc(ff)); name(&n, h, k);
      n.g.ckey |= (u64)(kind[k] == 'M' ? key : 0) << 2 * k;
      Place *p = &n.p[q]; p->drawn = 1; p->keys = OK; p->after = top(&n, n.h[h].ever, key) > order[k];
      if (!ON(BIND_TELL) && !ON(BIND_STORE)) { p->bind = OK; p->bkey = key; }
      emit(&n, "draw(h%d,K%d%s)", h, k, failtext(ff, 0, 0));
    }
  }
}
static int target(const State *s, int q) {                              /* a place of a move whose file no clean host or ledger has */
  return moved(com[q]) && top(s, s->g.ever | s->h[host[q]].led, keyof(s, com[q], 0)) < order[com[q]];
}
static void give_up(const State *s, int q) {                            /* A give up; K.11 */
  Place p = s->p[q];
  int h = host[q], k = com[q], second = ON(GIVE_SPLIT) && p.tested == 3;
  if ((!(p.keys || p.link || p.tags || p.live) && !second) || p.exposed) return;
  int fail = ON(GIVE_UNREAD) && p.share == OK;
  if (!second && stands(p) && !((ON(GIVE_STORED) || ON(GIVE_KEYS)) && target(s, q)) && !(ON(GIVE_UNREAD) && ((p.share == BAD && !ON(BY_COM)) || (fail && may_fail(s, 1))))) return;
  COPY; failed(&n, fail);
  if (ON(GIVE_SPLIT) && !second) { n.p[q].tested = 3; emit(&n, "give-up(h%d,K%d;test only)", h, k); return; }
  if (!ON(GIVE_RUNS)) n.p[q].live = n.p[q].old = 0;
  if (second) n.p[q].tested = 0;
  n.p[q].keys = NO;
  if (ON(CUTS) && may_crash(s) && (p.link || p.tags)) { State c; memcpy(&c, &n, SZ); down(&c, h); emit(&c, "give-up(h%d,K%d;crash after the keys)", h, k); }
  n.p[q].link = 0;
  if (!ON(GIVE_TAGS)) n.p[q].tags = NO;
  if (ON(GIVE_STORED)) n.p[q].share = n.p[q].mark = 0;
  n.p[q].given = ON(PLAIN);                                             /* K.11: with no state, a place counts as live until this step */
  emit(&n, "give-up(h%d,K%d%s)", h, k, !fail ? "" : ON(BY_COM) ? ";committee fails" : ";share fails");
}
static void lose(const State *s, int q) {                               /* a place loses stored state and is faulty */
  static const char *what[] = {"all parts", "all but the binding", "binding damaged", "share damaged", "keys", "share"};
  Place p = s->p[q];
  if (p.exposed || !secret(p) || !clean(s, host[q])) return;
  for (int v = 0; v < 6; v++) {
    if ((v == 2 && p.bind != OK) || (v == 3 && p.share != OK) || (v == 4 && !p.keys) || (v == 5 && !p.share)) continue;
    COPY; Place *x = &n.p[q];
    if (!event(&n)) return;
    x->faulty = 1;
    if (v < 2) x->keys = x->link = x->tags = x->mark = x->note = 0;
    if (v == 0) x->bind = x->bkey = 0;
    if (v == 2) x->bind = BAD;
    if (v == 3) x->share = BAD;
    if (v == 4) x->keys = NO;
    if ((v < 2 || v == 5) && p.share) { x->share = NO; if (ON(LOSS_BATCH)) x->batch = p.share == OK && acts(s, host[q]); else x->old = x->batch = 0; }   /* S (K) */
    emit(&n, "lose(h%d,K%d;%s)", host[q], com[q], what[v]);
  }
}
static void host_acts(const State *s, int h) {
  Host x = s->h[h];
  int live = 0, mem = 0, parts = 0;
  AT(h, q) { live += secret(s->p[q]) && !s->p[q].exposed; mem += s->p[q].live || s->p[q].old || s->p[q].batch || s->p[q].tested;
    parts += (s->p[q].keys || s->p[q].link || s->p[q].tags || stands(s->p[q])) && !(ON(RETIRE_STORED) && target(s, q)); }
  if (clean(s, h) && !x.up) start(s, h);
  if (acts(s, h)) {
    if (may_crash(s) && (mem || (FAILS && x.files) || (ON(REFUSE_START) && unread(s, h)))) { COPY; down(&n, h); emit(&n, "crash(h%d)", h); }
    for (int f = 0; f <= ADV; f++) if (exists(s, f)) take(s, h, f);
    if (ON(TABLES) && !ON(NO_AGAIN)) for (int key = 1; key <= 3; key++) {   /* A: write a table again */
      int named = 0;
      AT(h, q) { int pk = place_key(s, q, 0, 0); named |= pk > 0 && tid(pk) == key; }
      int offer = 0;                                                    /* D take: the row on bytes of the table replaces those of A */
      AT(h, q) offer |= ON(ON_OFFER) && dealtk(com[q]) && s->p[q].share && tid(base[com[q]]) == key;
      if (offer && table(s, h, key) == OK && ON(CUTS) && may_crash(s) && !ON(M_TABLE)) {
        COPY; set_table(&n, h, key, BAD); down(&n, h); emit(&n, "write-table(h%d;for a dealt record;crash in the write of the table)", h);
      }
      for (int fail = 0; fail < 2 && named; fail++) if (fail == (table(s, h, key) == OK)) {
        COPY; char act[40]; sprintf(act, "write-table(h%d", h);
        char keep = on[TABLE_REWRITTEN]; on[TABLE_REWRITTEN] = 0;
        write_table(&n, h, key, fail, act);
        on[TABLE_REWRITTEN] = keep;
        if (!fail) emit(&n, "%s)", act);
      }
    }
    if ((ON(SILENT) || ON(RETIRE_STORED)) && operator_ok(s, h) && !parts) {   /* A retire */
      COPY; n.h[h].gone = 1; AT(h, q) { Place *p = &n.p[q]; p->keys = p->share = p->tags = p->link = p->mark = p->live = p->old = p->batch = 0; }
      int used = 0; AT(h, q) used += s->p[q].drawn;
      if (used) emit(&n, "retire(h%d)", h);
    }
  }
  if (ON(READS) && clean(s, h) && live) {
    COPY; AT(h, q) if (secret(s->p[q])) { n.p[q].exposed = 1; n.p[q].faulty |= !late(s, com[q]); }
    if (event(&n)) emit(&n, "read(h%d)", h);
  }
  if (ON(TAKEOVERS) && clean(s, h)) {
    COPY; int any = 0, used = 0;
    AT(h, q) { used += s->p[q].drawn; if (secret(s->p[q]) || s->p[q].exposed) { any += !s->p[q].faulty && secret(s->p[q]); if (secret(s->p[q])) n.p[q].exposed = n.p[q].faulty = 1; } }
    n.h[h].ctrl = 1;
    if (used && (!any || event(&n))) emit(&n, "control(h%d)", h);
  }
  if (ON(TAKEOVERS) && x.ctrl && !x.bad && !x.left && operators_keep(s, h, 1)) { COPY; n.h[h].bad = 1; emit(&n, "operator-taken(h%d)", h); }
  if (ON(RELEASE) && x.ctrl && !x.bad) { COPY; n.h[h].ctrl = 0; tidy(&n); n.h[h].up = 1; emit(&n, "release(h%d)", h); }
  if (ON(SILENT) && !clean(s, h) && operator_ok(s, h) && operators_keep(s, h, 0)) {
    int owes = 0;                                                       /* B hand on: it first hands its highest file to all */
    for (int y = 0; y < H; y++) for (int key = 1; key <= 3; key++) owes |= operator_ok(s, y) && top(s, s->h[y].led, key) < top(s, x.led, key);
    if (!owes || ON(NO_HAND)) { COPY; n.h[h].left = 1; n.h[h].named = n.h[h].pub = 0; emit(&n, "operator-silent(h%d)", h); }
  }
  if (ON(LOSSES) && clean(s, h)) for (int key = 1; key <= 3; key++) for (int v = 0; v < 2; v++)   /* a file or a table is damaged for good */
    if (key != advkey && (v ? ON(TABLES) && table(s, h, key) == OK : ofkey(s, x.files, key) != 0)) {
      COPY; AT(h, q) if (secret(s->p[q]) && tid(keyof(s, com[q], s->p[q].srun)) == tid(key)) n.p[q].faulty = 1;
      if (v) set_table(&n, h, key, BAD); else { n.h[h].files &= ~ofkey(s, 31, key); n.h[h].seen &= ~ofkey(s, 31, key); n.h[h].torn |= BIT(key - 1); }
      if (event(&n)) emit(&n, "lose(h%d;%s)", h, v ? "table" : "files");
    }
}
static void next(const State *s) {
  for (int h = 0; h < H; h++) host_acts(s, h);
  for (int k = 0; k < K; k++) {
    if (moved(k)) enter(s, k);
    for (int r = 0; r < (dealtk(k) || kind[k] == 'F' || kind[k] == 'W' ? 1 : RUNS); r++) { if (moved(k)) lists(s, k, r); sign(s, k, r); }
  }
  for (int f = 0; f < K; f++) if (exists(s, f) && fkey(s, f) != advkey && (!ON(M_KEPT) || ON(LEADS_ONCE) || kept_words(s, f)))   /* B: an operator enters each valid higher file */
    for (int h = 0; h < (ON(OWN_LED) ? H : 1); h++) if ((!ON(OWN_LED) || operator_ok(s, h)) && top(s, s->h[h].led, fkey(s, f)) < order[f]) {
      COPY; for (int x = 0; x < H; x++) if (!ON(OWN_LED) || x == h) n.h[x].led = (n.h[x].led & ~ofkey(s, 31, fkey(s, f))) | BIT(f);
      if (ON(OWN_LED)) emit(&n, "ledger(h%d,file K%d)", h, f); else emit(&n, "ledgers(file K%d)", f);
    }
  if (kind[0] == 'D' && !s->g.deal) {                                   /* D end: a report of record and table from each number */
    COPY; int ok = 1;
    EACH(0, q) if (!s->p[q].exposed) { if (s->p[q].share == OK && table(s, host[q], 1) == OK && acts(s, host[q])) n.p[q].echo = 1; else ok = ON(UNREPORTED) && ok; }
    n.g.deal = 1;
    if (ok && faults(s, 0) <= most(0) + ON(OVER)) emit(&n, "publish");
  }
  if (kind[0] == 'D' && s->g.deal == 1 && !s->g.dread && (ON(DEALER_KEEPS) || (ON(REMOVE_ROW) && ON(READS) && !ON(M_VOID)))) { COPY; n.g.dread = 1; emit(&n, "read(dealer)"); }
  if (kind[0] == 'D' && ON(REMOVE_ROW) && ON(CUTS) && !s->g.deal && !s->g.listed && may_crash(s) && may_fail(s, 2)) {   /* D: void, a start */
    COPY; n.g.listed = 1; failed(&n, 2); n.g.crashes += CRASHES < ANY;
    emit(&n, "dealer(the deal fails;its name is listed as void;crash;the list fails at the start)");
  }
  if (s->g.listed && s->g.deal == 1 && !s->g.dread && !ON(M_VOID) && may_fail(s, 1)) { COPY; n.g.dread = 1; failed(&n, 1); emit(&n, "dealer(its string fails;the state reads void)"); }   /* D tell the state */
  for (int q = 0; q < P; q++) {
    int k = com[q], h = host[q];
    Place p = s->p[q];
    if (moved(k)) draw(s, q);
    if (ON(LOSSES)) lose(s, q);
    if (ON(M_KEPT) && !p.said && (secret(p) || p.faulty) && exists(s, k) && !kept_words(s, k) && operator_ok(s, h) && fkey(s, k) != advkey) { COPY; n.p[q].said = 1; emit(&n, "operator-keeps(h%d,file K%d)", h, k); }
    if (!acts(s, h) || (p.exposed && p.faulty)) continue;
    if (p.exposed) continue;                                            /* the adversary plays it */
    if (ON(GIVE_UPS)) give_up(s, q);
    if (ON(REMOVE_ROW) && k == 0 && s->g.dread && p.share && !s->h[h].pub && operator_ok(s, h)) {   /* D remove a record */
      COPY; n.p[q].share = n.p[q].link = n.p[q].old = n.p[q].batch = 0; emit(&n, "remove-record(h%d,K0;the dealer says void)", h);
    }
    if (ON(FROM_MARK) && !p.mark && p.share == OK && !p.exposed && !dealtk(k) && can_mark(s, q, p.srun)) { COPY; n.p[q].mark = 1; n.g.marked |= BIT(k); emit(&n, "mark(h%d,K%d)", h, k); }
    if (ON(MARKS_TEAR) && p.mark && p.share == OK && p.tags == OK && may_crash(s)) { COPY; n.p[q].mark = 0; down(&n, h); emit(&n, "mark(h%d,K%d;again;crash in the write of the mark)", h, k); }
    if (p.tested == 1 || p.tested == 2) { char a[40]; sprintf(a, "write(h%d,K%d%c", h, k, 'a' + p.tested - 1); write_share(s, q, p.tested - 1, 1, a); continue; }
    if (dealtk(k)) { if (p.link) store(s, q, 0); }
    else if (kind[k] != 'F' && kind[k] != 'W') for (int r = 0; r < RUNS; r++) {
      begin_new(s, q, r);
      if (!(p.live >> r & 1)) continue;
      if (moved(k)) { if (s->run[k][r].ready) store(s, q, r); continue; }
      unsigned last = exposed(s, k);
      EACH(k, x) last |= (s->p[x].last >> r & 1u) << pos[x];
      if (last == full(k)) store(s, q, r);                              /* round 32 needs round 31 of each unexposed place */
      if (!(p.last >> r & 1) && (s->run[k][r].jnew | exposed(s, k)) == full(k) && (!p.note || ON(NO_NOTE))) {
        COPY;                                                           /* K.9 step 2: the note, then rounds 24 to 31 */
        if (!ON(NO_NOTE)) { n.p[q].note = 1; n.p[q].live = BIT(r); }
        if (ON(M_BIND)) {
          if (p.bkey) continue;
          if (ON(CUTS) && may_crash(s)) { State c; memcpy(&c, &n, SZ); c.p[q].bind = ON(KEY_APART) ? p.bind : BAD; down(&c, h); emit(&c, "last-round(h%d,K%d%c;crash in the write of the key into the binding)", h, k, 'a' + r); }
          n.p[q].bind = OK; n.p[q].bkey = keyof(s, k, r);
        }
        n.p[q].last |= BIT(r); emit(&n, "last-round(h%d,K%d%c)", h, k, 'a' + r);
      }
    }
    for (int t = 0; t < K; t++) if (moved(t)) for (int r = 0; r < RUNS; r++) {
      begin_old(s, q, t, r);
      if (p.old >> (2 * t + r) & 1) deal(s, q, t, r);
    }
  }
}

static int sound(const State *s, int q) { return s->p[q].drawn && !s->p[q].faulty; }
static int holds(const State *s, int q, int r) { Place p = s->p[q]; return sound(s, q) && p.share == OK && p.srun == r && p.strue && p.keys == OK; }
static int helps(const State *s, int h, int j) {                        /* a clean host with no faulty place, or with a sound place in j */
  int bad = 0, in = 0;
  AT(h, q) { bad |= s->p[q].faulty; in |= com[q] == j && sound(s, q); }
  return clean(s, h) && (!bad || in);
}
static int has_table(const State *s, int h, int key, int j) {
  if (table(s, h, key) == OK) return 1;
  for (int x = 0; x < H && !ON(NO_AGAIN); x++) if (helps(s, x, j) && table(s, x, key) == OK) return 1;
  return 0;
}
static int may_be_sent(const State *s, int q, int key) {                /* the place was or can be sent a value that depends on the key */
  int k = com[q];
  Place p = s->p[q];
  if (!moved(k)) {
    for (int r = 0; r < 2; r++) if (keyof(s, k, r) == key && (kind[k] != 'G' || (s->run[k][r].jnew >> pos[q] & 1))) return !dealtk(k) || p.had || p.link;
    return 0;
  }
  if (keyof(s, k, 0) != key) return 0;
  if (p.had || ON(WIDE)) return 1;
  for (int r = 0; r < RUNS; r++) {
    Run u = s->run[k][r];
    if (u.dealt && (u.jnew >> pos[q] & 1)) return 1;
    int open = 1;
    EACH(k, x) if (!s->p[x].exposed && !(u.jnew >> pos[x] & 1) &&          /* a late reader plays each key that should be gone */
      !(s->p[x].keys && (top(s, s->h[host[x]].ever, key) > order[k] || (clean(s, host[x]) && may_tell(s, host[x], k))))) open = 0;
    if (open) for (int j = 0; j < K; j++) if (order[j] < order[k] && (!u.src || u.src == j + 1)) {
      int n = 0, own = 0;
      EACH(j, x) {
        Place o = s->p[x];
        int can = clean(s, host[x]) && ((o.old >> (2 * k + r) & 1) || (!(u.jold >> pos[x] & 1) && o.share == OK && o.keys == OK &&
          keyof(s, j, o.srun) == key && may_tell(s, host[x], k) && start_test(s, host[x], key, order[j], 0)));
        own += can && !o.exposed; n += can || o.exposed || (u.jold >> pos[x] & 1);
      }
      if (own && n >= T) return 1;
    }
  }
  return 0;
}
static int gets_words(const State *s, int k) {                          /* sound lines alone can give the words */
  int n = 0;
  EACH(k, q) n += sound(s, q) && operator_ok(s, host[q]);
  return n > most(k);
}
/* Can the sound places of j, on the name r, move the key to fresh places with honest help alone? Gives 0, or the claim that breaks */
static int stuck(const State *s, int j, int r, int key) {
  unsigned known = 0;
  int tables = 0, signers = 0, free_ = 0, awake = 0, all = 1;
  for (int h = 0; h < H; h++) if (helps(s, h, j) || (!clean(s, h) && operator_ok(s, h))) {
    int faulty = 0;
    AT(h, q) faulty |= s->p[q].faulty;
    if (clean(s, h)) { known |= ofkey(s, s->h[h].files, key); AT(h, q) if (s->p[q].said && sound(s, q) && secret(s->p[q]) && fkey(s, com[q]) == key) known |= BIT(com[q]); }
    if (operator_ok(s, h) && (clean(s, h) || !faulty)) known |= ofkey(s, s->h[h].led, key);
  }
  unsigned shown = known, ends = known;
  for (int f = 0; f < K && ON(M_KEPT); f++) if (!gets_words(s, f)) {    /* M: a file counts only with its words */
    known &= ~BIT(f);
    if (!kept_words(s, f)) ends &= ~BIT(f);
  }
  if (top(s, ends, key) > order[j]) return -1;                          /* B hand on: this file ends j */
  EACH(j, q) all &= holds(s, q, r) && s->p[q].tags == OK && clean(s, host[q]);
  EACH(j, q) if (holds(s, q, r) && has_table(s, host[q], key, j)) {
    int bar = barred(s, host[q], key, 0) && !(ON(M_KEPT) && ofkey(s, s->h[host[q]].led, key));
    tables++;
    if (ON(REFUSE_START) && !s->h[host[q]].up && unread(s, host[q])) continue;   /* this host cannot start */
    free_ += !bar; awake++;
    signers += (s->p[q].mark || all || dealtk(j)) && !(bar && ON(BAR_BATCH) && !known);
  }
  if (tables < T) return TABLE + 1;
  if (awake < T) return F_BAR + 1;
  if (ON(LEADS_ONCE) && top(s, shown, key) > order[j]) { known = shown; signers = 0; }
  EACH(j, q) if (ON(ONE_WORD) && s->h[host[q]].bad) return F_WORDS + 1;
  if (signers >= T && (!ON(M_KEPT) || gets_words(s, j))) return 0;                                           /* a new file on j lifts each bar and makes j lead */
  if (!known && free_ < T) return F_BAR + 1;
  if (ON(N2) && !(shown >> j & 1)) return F_FILE + 1;
  EACH(j, q) if (holds(s, q, r)) {
    unsigned led = ON(NO_HAND) ? ofkey(s, s->h[host[q]].led | s->h[host[q]].files, key) : known | ofkey(s, s->h[host[q]].led, key);
    int o = top(s, led, key), L = j, n = 0, bad = 0;    /* B join: with no file, the one given at a join */
    for (int f = 0; f < K; f++) if (o >= 0 && (led >> f & 1) && order[f] == o) L = f;
    EACH(L, x) { n += operator_ok(s, host[x]) && (!s->p[x].faulty || helps(s, host[x], j)); bad += s->h[host[x]].bad; }
    if (n < T || bad >= (ON(ONE_WORD) ? 1 : T)) return F_WORDS + 1;     /* B enter: T words are missing, or T operators bar each move */
  }
  return 0;
}
static unsigned check(const State *s) {
  unsigned out = 0;
  for (int k = 0; k < K; k++) {
    if (s->run[k][0].file && s->run[k][1].file && honest_key(s, keyof(s, k, 0))) out |= BIT(NAMES);
    for (int j = 0; j < k; j++) if (exists(s, j) && exists(s, k) && order[j] == order[k] && fkey(s, j) == fkey(s, k) && honest_key(s, fkey(s, k))) out |= BIT(LINES);
  }
  for (int q = 0; q < P; q++) {
    Place p = s->p[q]; int h = host[q], k = com[q];
    if (!p.drawn || p.exposed || !acts(s, h) || !secret(p)) continue;
    if ((ON(PLAIN) ? p.given : !p.keys && !p.link && !p.tags && !stands(p)) && !(ON(M_STATE) && (p.live || p.old || p.batch)) && keyof(s, k, 0) != advkey) out |= BIT(GONE);   /* B give up */
    for (int key = 1; key <= 3; key++) if (honest_key(s, key) && top(s, s->h[h].ever, key) > order[k] && may_be_sent(s, q, key)) {
      int unread = p.missed || top(s, s->h[h].seen, key) <= order[k];
      int unbound = !moved(k) && !ON(M_BIND) && ((!p.bkey && !p.share) || (ON(HANDED) && kind[k] == 'G' && top(s, s->h[h].files, key) <= order[k]));
      out |= BIT(p.after ? FLOOR : unbound ? UNBOUND : unread ? UNREAD : STALE);
      unread |= unbound;
      if (stands(p) && place_key(s, q, 0, 0) != key) out |= BIT(STUCK);   /* no file finds it, and no give-up may erase it */
      if (!unread && p.share == OK && keyof(s, k, p.srun) == key) out |= BIT(LINES);
    }
  }
  for (int key = 1; key <= 3; key++) if (honest_key(s, key)) {
    int hi = top(s, s->g.ever, key), intact = 1, whole = 0, held = 0, worst = 0, moves = 0, some = 0;
    for (int q = 0; q < P; q++) if (sound(s, q) && s->p[q].echo && keyof(s, com[q], s->p[q].echo - 1) == key)
      intact &= s->p[q].share == OK && s->p[q].srun == s->p[q].echo - 1 && s->p[q].keys == OK;
    for (int j = 0; j < K; j++) for (int r = 0; r < 2; r++) if (keyof(s, j, r) == key) {
      int n = 0;
      EACH(j, q) n += holds(s, q, r);
      some |= n >= T;
      if (n < T || order[j] < hi) continue;
      whole |= exists(s, j); held = 1;
      int w = stuck(s, j, r, key);
      if (!w) moves = 1; else if (w > worst) worst = w;
    }
    if (!intact && !whole) out |= BIT(LOST) | (some ? 0 : BIT(ENDED));
    if (held && !moves && worst > 0 && (s->g.taken >> key & 1)) out |= BIT(worst - 1);
  }
  return out;
}

/* Hosts that sit in the same committees are interchangeable, so each state is sorted into one form */
static int at[MAXH][MAXK], same[MAXH];
typedef struct { u64 w[MAXK + 2]; } Sign;
static void sign_of(const State *s, int h, Sign *g) {
  memset(g, 0, sizeof *g); memcpy(&g->w[0], &s->h[h], 8);
  for (int k = 0; k < K; k++) if (at[h][k] >= 0) {
    int q = at[h][k], b = pos[q];
    memcpy(&g->w[2 + k], &s->p[q], 8);
    for (int r = 0; r < 2; r++) g->w[1] |= (u64)(s->run[k][r].jnew >> b & 1) << (2 * k + r);
    for (int t = 0; t < K; t++) for (int r = 0; r < 2; r++) if ((int)s->run[t][r].src == k + 1 && !s->run[t][r].ready) {
      Run u = s->run[t][r];
      g->w[1] |= (u64)((u.S >> b & 1) | (u.dealt >> b & 1) << 1 | (u.jold >> b & 1) << 2) << (8 + 3 * (2 * t + r));
    }
  }
}
static void put_sign(State *s, int h, const Sign *g) {
  memcpy(&s->h[h], &g->w[0], 8);
  for (int k = 0; k < K; k++) if (at[h][k] >= 0) {
    int q = at[h][k], b = pos[q];
    memcpy(&s->p[q], &g->w[2 + k], 8);
    for (int r = 0; r < 2; r++) s->run[k][r].jnew = (s->run[k][r].jnew & ~BIT(b)) | (g->w[1] >> (2 * k + r) & 1) << b;
    for (int t = 0; t < K; t++) for (int r = 0; r < 2; r++) if ((int)s->run[t][r].src == k + 1 && !s->run[t][r].ready) {
      Run *u = &s->run[t][r]; unsigned v = g->w[1] >> (8 + 3 * (2 * t + r)) & 7;
      u->S = (u->S & ~BIT(b)) | (v & 1) << b; u->dealt = (u->dealt & ~BIT(b)) | (v >> 1 & 1) << b; u->jold = (u->jold & ~BIT(b)) | (v >> 2 & 1) << b;
    }
  }
}
static void sorted(State *s) {
  Sign g[MAXH], x;
  for (int h = 0; h < H; h++) sign_of(s, h, &g[h]);
  for (int a = 0; a < H; a++) for (int b = a + 1; b < H; b++)
    if (same[a] == same[b] && memcmp(&g[b], &g[a], sizeof x) < 0) { x = g[a]; g[a] = g[b]; g[b] = x; }
  for (int h = 0; h < H; h++) put_sign(s, h, &g[h]);
}

typedef struct { u64 a, b; } Hash;
static Hash *slots; static u64 cap, count;
static uint32_t *parent; static uint16_t *step; static u64 room;
static char *front, *back; static u64 nfront, nback, rback;
static uint32_t from; static uint16_t index_;
static int64_t found[NCLAIMS];
static int stop, only = -1;
static u64 mix(u64 x) { x ^= x >> 32; x *= 0xd6e8feb86659fd93ull; x ^= x >> 32; x *= 0xd6e8feb86659fd93ull; return x ^ x >> 32; }
static Hash hash(const State *s) {
  Hash h = {0x9e3779b97f4a7c15ull, 0xc2b2ae3d27d4eb4full}; const u64 *w = (const u64 *)s;
  for (int i = 0; i < SZ / 8; i++) { h.a = mix(h.a ^ w[i]) + i; h.b = mix(h.b + w[i] * 0x9fb21c651e98df25ull) ^ h.a >> 7; }
  if (!h.a && !h.b) h.a = 1;
  return h;
}
static int put(Hash *t, u64 c, Hash h) {
  for (u64 i = h.a & (c - 1);; i = (i + 1) & (c - 1)) {
    if (!t[i].a && !t[i].b) { t[i] = h; return 1; }
    if (t[i].a == h.a && t[i].b == h.b) return 0;
  }
}
static void *grow(void *p, u64 n) { p = realloc(p, n); if (!p) { puts("not ended: out of memory"); exit(2); } return p; }
static void visit(const State *raw, const char *text) {
  (void)text;
  uint16_t i = index_++;
  if (stop) return;
  State one, *s = &one; memcpy(s, raw, SZ); sorted(s);
  if (!put(slots, cap, hash(s))) return;
  if (count == room) { room *= 2; parent = grow(parent, room * 4); step = grow(step, room * 2); }
  parent[count] = from; step[count] = i;
  unsigned bad = check(s);
  for (int c = 0; c < NCLAIMS; c++) if (bad >> c & 1 && found[c] < 0) { found[c] = count; if (c == only) stop = 1; }
  if (nback == rback) { rback *= 2; back = grow(back, rback * SZ); }
  memcpy(back + nback++ * SZ, s, SZ);
  if (++count * 4 > cap * 3) {
    Hash *t = calloc(cap * 2, sizeof *t);
    if (!t) { puts("not ended: out of memory"); exit(2); }
    for (u64 j = 0; j < cap; j++) if (slots[j].a || slots[j].b) put(t, cap * 2, slots[j]);
    free(slots); slots = t; cap *= 2;
  }
}
static State replay; static int wanted; static Hash goal;
static void pick(const State *s, const char *text) { (void)text; if (index_++ == wanted) { memcpy(&replay, s, SZ); sorted(&replay); } }
static void match(const State *s, const char *text) {                   /* the same step, under the names of the first state */
  State t; memcpy(&t, s, SZ); sorted(&t); Hash h = hash(&t);
  if (wanted && h.a == goal.a && h.b == goal.b) { wanted = 0; memcpy(&replay, s, SZ); printf(" %s", text); }
}
static void trace(const State *s0, u64 end) {
  int n = 0; uint16_t path[400];
  for (; end; end = parent[end]) { if (n == 400) abort(); path[n++] = step[end]; }
  State s = *s0, real = *s0; sorted(&s);
  while (n--) {
    labels = 0; sink = pick; index_ = 0; wanted = path[n]; next(&s); memcpy(&s, &replay, SZ); goal = hash(&s);
    labels = 1; sink = match; wanted = 1; next(&real); memcpy(&real, &replay, SZ);
    if (wanted) printf(" ?");
  }
  puts("");
}
int main(int argc, char **argv) {
  if (argc < 7) { fputs("use: search T runs crashes fails events LAYOUT [word ...]\n", stderr); return 2; }
  T = atoi(argv[1]); RUNS = atoi(argv[2]); CRASHES = atoi(argv[3]); FAILS = atoi(argv[4]); EVENTS = atoi(argv[5]);
  if (T < 1 || RUNS < 1 || RUNS > 2 || CRASHES < 0 || CRASHES > ANY || FAILS < 0 || FAILS > ANY || EVENTS < 0 || EVENTS > ANY) { fputs("bad bounds\n", stderr); return 2; }
  for (int i = 7; i < argc; i++) {
    int w = 0;
    if (!strncmp(argv[i], "only:", 5)) { while (claims[w] && strcmp(claims[w], argv[i] + 5)) w++; if (!claims[w]) return 2; only = w; continue; }
    while (words[w] && strcmp(words[w], argv[i])) w++;
    if (!words[w]) { printf("no such word: %s\n", argv[i]); return 2; }
    on[w] = 1;
  }
  on[REFUSE] |= ON(REFUSE_START); on[GIVE_UNREAD] |= ON(BY_COM); on[M_FILE] |= ON(N3);
  if (ON(PLAIN)) on[TABLE_REWRITTEN] = on[NO_AGAIN] = on[NO_FLOOR] = on[FILE_IN_PLACE] = on[NO_BAR] = on[GIVE_TAGS] = on[MISSING_GONE] = 1;
  static State s; int keys = 0;
  for (char *c = argv[6]; *c; c += *c == ',') {
    if (K == MAXK) { fputs("too many committees\n", stderr); return 2; } int k = K++; kind[k] = *c++; first[k] = P; order[k] = moved(k) ? k : 0;
    base[k] = kind[k] == 'M' ? 0 : kind[k] == 'N' || kind[k] == 'A' ? 2 : ++keys;
    if (kind[k] == 'A') advkey = 2;
    for (; *c >= '0' && *c <= '9'; c++) { if (P == MAXP || N[k] == 4 || *c - '0' >= MAXH) { fputs("bad layout\n", stderr); return 2; } com[P] = k; pos[P] = N[k]++; host[P] = *c - '0'; if (host[P] >= H) H = host[P] + 1; P++; }
    if (*c == '@') { if (c[1] < '0' || c[1] > '9') { fputs("bad order\n", stderr); return 2; } order[k] = c[1] - '0'; c += 2; }
    for (int j = 0; j < k; j++) equal |= moved(j) && kind[j] == kind[k] && order[j] == order[k];
  }
  SZ = offsetof(State, p) + P * sizeof(Place);
  single = keys == 1 && !advkey && (RUNS == 1 || kind[0] != 'G');
  for (int m = 0; m < 32; m++) { highest[m] = -1; for (int f = 0; f <= ADV; f++) if (m >> f & 1 && (f < K || f == ADV) && ford(f) > highest[m]) highest[m] = ford(f); }
  memset(at, -1, sizeof at);
  for (int q = 0; q < P; q++) { at[host[q]][com[q]] = q; same[host[q]] |= BIT(com[q]); }
  for (int h = 0; h < H; h++) s.h[h].up = 1;
  if (advkey) s.g.taken |= BIT(advkey);
  for (int q = 0; q < P; q++) {
    int k = com[q]; Place *p = &s.p[q];
    if (moved(k)) continue;
    p->drawn = 1; p->keys = OK; p->link = dealtk(k); p->bind = ON(BIND_TELL) || ON(BIND_STORE) ? NO : OK;
    if (kind[k] != 'F' && kind[k] != 'W') continue;
    p->bind = OK; p->bkey = base[k]; p->note = p->had = p->echo = p->last = p->strue = 1; p->share = p->tags = OK; set_table(&s, host[q], base[k], OK);
    s.run[k][0].jnew |= BIT(pos[q]);
    if (kind[k] == 'W') continue;
    p->mark = 1; p->said = ON(M_KEPT); s.run[k][0].file = 1; s.g.ever |= BIT(k); s.g.marked |= ON(FROM_MARK) ? BIT(k) : 0;
    s.h[host[q]].files |= BIT(k); s.h[host[q]].ever |= BIT(k); s.h[host[q]].seen |= BIT(k);
    for (int h = 0; h < H; h++) s.h[h].led |= BIT(k);
  }
  tidy(&s);
  cap = 1 << 16; slots = calloc(cap, sizeof *slots); room = rback = 1 << 12;
  parent = malloc(room * 4); step = malloc(room * 2); back = malloc(rback * SZ);
  for (int c = 0; c < NCLAIMS; c++) found[c] = -1;
  sink = visit; visit(&s, "");
  for (u64 done = 0; nback && !stop;) {
    free(front); front = grow(back, nback * SZ); nfront = nback; nback = 0; rback = 1 << 12; back = malloc(rback * SZ);
    for (u64 i = 0; i < nfront && !stop; i++) { State t; memcpy(&t, front + i * SZ, SZ); from = done++; index_ = 0; next(&t); }
  }
  int any = 0;
  for (int c = 0; c < NCLAIMS; c++) if (found[c] >= 0 && (only < 0 || c == only)) printf("%s%s", any++ ? " " : "", claims[c]);
  printf("%s %s %llu states\n", any ? "" : "kept", stop ? "after" : "in all", (unsigned long long)count);
  for (int c = 0; c < NCLAIMS; c++) if (found[c] >= 0 && (only < 0 || c == only)) { printf("    %s:", claims[c]); trace(&s, found[c]); }
  return 0;
}
