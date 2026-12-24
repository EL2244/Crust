/* The model behind erasure-unaided.py, which compiles and runs this file and explains its output.
 *
 * Use: search LAYOUT faults cuts reads runs [word ...]
 * LAYOUT lists committees as kind, threshold, colon and hosts, as in F2:012,M2:345. F starts with a key, all marks
 * and its key file at each host, G generates a key, M is a target. "faults" caps the reads, controls and losses
 * that cost a budget, "cuts" the crashes inside acts, after a write or within one, "reads" the failed reads, and
 * "runs" the runs on one committee (99: no cap). A crash between acts only takes options from the adversary, so it
 * is played only where the start can meet a failed read.
 * A word is a duty, a setting, a reading, a rule, or a control that drops or splits one clause.
 * In comments "sec." names a section of specs/moulin-unaided.md, "O1" to "O5" its steps for old shares, and "L" the
 * paragraph of limits after them. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
enum { MAXH = 9, MAXK = 4, Z = 3, TORN = 4, TOP = 6, OTHER = 7, BAD = 15, ADV = 4 };
typedef struct {
  u64 seed : 1, keys : 1, coin : 1, kh : 3, ch : 2, sh : 4, mark : 2, kept : 2;   
                          /* disk: kh is the key hash, ch the committee's hash and order, sh 1 whole or 2 damaged for each name */
  u64 ns : 4, deal : 8, batch : 1, cons : 2, tested : 2;                /* memory: runs as receiver and dealer, consents */
  u64 told : 2, from : 2;                                               /* the key and source that the application took */
  u64 fals : 2, joined : 2, echoed : 2, said : 2, exposed : 1, faulty : 1, ended : 1;   /* notes for the checks */
} Place;
typedef struct {
  u64 held : 12, knows : 3, num : 3, nh : 3;                            /* files by key; the application's keys and number */
  u64 down : 1, blind : 3, rot : 1, ctrl : 1, dead : 1, pend : 1, top : 6;   /* top: highest order stored whole, plus one, by key */
} Box;
typedef struct { Box b; Place p[MAXK]; } Host;
typedef struct { uint16_t open : 1, key : 2, src : 3, srun : 1, loaded : 1, tru : 1, marked : 1, file : 1; } Run;
typedef struct { uint8_t named, order, key, namer, lead, afirst; Run r[2]; } Com;
typedef struct { Com c[MAXK]; uint8_t faults, crashes, reads, inuse, lost, gtop[3]; Host h[MAXH]; } State;

static const char *words[] = {
  /* Advice: T' parties read back share and mark; sessions toward a given-up target end; no move
   * before a file is seen; a verifier asks each reporter for a file. */
  "readback", "end-given-up", "seen-file", "verifier-file",
  /* Settings: applications keep their own numbers; a key of the adversary with files of any order; a share fails for
   * good; one place of a machine is lost; g only where the first file leads; g < T; 2g < N; consent and C1 apart; no
   * reductions; which reads fail; the last machine of k0 starts controlled; a held file, or a share under the second
   * name, fails for good at no charge; machines fall once their places have ended; STALE looks at shares on disk alone. */
  "numbers", "own-key", "damage", "lose-place", "lead-only", "g-below-t", "g-below-half", "late-join", "plain", "files-fail",
  "parts-fail", "one-cheater", "files-rot", "name-b-rots", "late-falls", "shares-only",
  /* Readings: C1 of a new party also refuses a lower source; a place has ended once its keys are gone, or once it was
   * told and lies below the held file; a part that fails counts as absent at C1 and the store; numbers are told before
   * any consent; a given-up target was not told; an order that fails counts as lower; a read after the first mark is
   * no fault; a part that fails stops step 3. */
  "refuse-low-source", "ended-by-keys", "ended-by-file", "fail-as-absent", "tell-first", "untold", "missing-order-low",
  "sound-from-mark", "stop-on-fail",
  /* Rules: S1, S2 and K3 hold unless a word drops them, and K1, K2 and K4 hold under their word. Other clauses:
   * N' - T' + 1 words; no word from below an own share; hash and record are written at the telling; a told number
   * keeps the small step; hashes order equal numbers; a clearing takes the coin secret before the keys. */
  "no-S1", "no-S2", "K1", "K2", "no-K3", "K4", "more-words", "own-floor", "bind-at-telling", "step-on-telling",
  "tie-break", "coin-first",
  /* Controls: each drops, reverses or splits the clause at which its constant stands below. */
  "no-source-file", "no-words", "no-low-words", "no-order-rule", "any-key-file", "no-key-hash", "no-hash-at-store",
  "hash-after-share", "record-at-store", "by-share", "by-hash", "no-mark", "echo-first", "old-sign", "mark-no-name",
  "store-replaces", "store-no-floor", "store-no-keys", "c1-no-floor", "gen-no-retest", "gen-no-test", "any-order",
  "equal-erases", "any-key", "keep-sessions", "keep-batches", "keep-other-gen", "keep-consents", "no-repeat",
  "hashes-first", "shares-first", "keep-seed", "keep-coin", "lower-replaces", "drop-file", "clear-untested",
  "clear-keeps-sessions", "clear-keys-first", "split-c1", "split-store", "split-take", "split-clear", "planted-mark",
  "early-read-sound", "over-g", "given-up-free", "no-step-bound", "deal-needs-mark", "file-after-erase",
  "drop-unless-share", "batch-no-keys", 0};
enum { READBACK, END_UP, SEEN, VFILE,
  NUMBERS, OWNKEY, DAMAGE, LOSEP, LEADONLY, GBT, GHALF, LATEJOIN, PLAIN, FILESF, PARTSF, CHEATER, ROT, NAMEFREE, LATEFALL, SHONLY,
  LOWSRC, END_KEYS, END_FILE, ABSENT, TELL1, UNTOLD, MISSLOW, FROMMARK, PURE,
  S1, S2, K1, K2, K3, K4, MOREW, OWNFLOOR, BINDTELL, STEPTELL, TIE, COIN1,
  NO_SRC, NO_WORDS, NO_LOWW, NO_ORDER, ANYFILE, NO_KH, NO_KHS, KH_AFTER, REC_STORE, BY_SHARE, BY_HASH, NO_MARK, ECHO1,
  OLD_SIGN, MARK_NN, REPLACES, S_NOFLOOR, S_NOKEYS, C_NOFLOOR, G_NORE, G_NOTEST, ANYORD, EQER, ANYKEY, K_SESS, K_BATCH,
  K_GEN, K_CONS, NO_REP, HASH1, SHARE1, K_SEED, K_COIN, LOWREP, DROPF, CL_UNT, CL_SESS, CL_KEYS, SP_C1, SP_STORE,
  SP_TAKE, SP_CLEAR, PLANT, EARLY, OVERG, UPFREE, NOSTEP, DEALMARK, FILELAST, DROPS, B_NOKEYS, NW };
static char on[NW];
enum { LOSS, LOST, STALE, GONE, FROZEN, NAMES, LINES, HOLLOW, PINNED, MISTOLD, NC };
static const char *claims[] = {"LOSS", "LOST", "STALE", "GONE", "FROZEN", "NAMES", "LINES", "HOLLOW", "PINNED", "MISTOLD"};
static int K, H, RUNS, FAULTS, CRASHES, READS, kind[MAXK], T[MAXK], N[MAXK], mem[MAXK], only = -1;
#define IN(k, h) (mem[k] >> (h) & 1)
#define EACH(k, h) for (int h = 0; h < H; h++) if (IN(k, h))
#define PL(h, k) for (int k = 0; k < K; k++) if (IN(k, h) && s->c[k].named)
#define SH(p, r) ((p).sh >> 2 * (r) & 3)
#define NS(p, r) ((p).ns >> 2 * (r) & 3)
#define BIT(x, r) ((x) >> (r) & 1)
#define HELD(b, x) ((b).held >> 4 * ((x) - 1) & 15)
static void setsh(Place *p, int r, int v) { p->sh = (p->sh & ~(3 << 2 * r)) | v << 2 * r; }
static void setns(Place *p, int r, int v) { p->ns = (p->ns & ~(3 << 2 * r)) | v << 2 * r; }
static void setheld(Box *b, int x, int v) { b->held = (b->held & ~(15 << 4 * (x - 1))) | v << 4 * (x - 1); }
static int replay, eager; static unsigned long emitted;
#define NAME(...) (replay ? snprintf(__VA_ARGS__) : 0)           /* labels are formed only for a printed schedule */
static int fbound(int k) { return T[k] - 1; }                                    /* sec. 1: fewer than T */
static int gbound(int k) {
  int g = N[k] - T[k];
  if (on[GBT] && g > T[k] - 1) g = T[k] - 1;
  if (on[GHALF] && g > (N[k] - 1) / 2) g = (N[k] - 1) / 2;
  return g + on[OVERG];
}
static int secret(Place p) { return p.seed || p.keys || p.coin || p.sh || p.ns || p.deal || p.batch; }
static int clean(const State *s, int h) { return !s->h[h].b.ctrl && !s->h[h].b.dead; }
static int up(const State *s, int h) { return clean(s, h) && !s->h[h].b.down; }
/* A file is 1 + 2k + r for a run r on committee k, or 1 + its order under the adversary's key Z. */
static int ford(const State *s, int x, int f) { return f == 0 || f == BAD ? -1 : x == Z ? f - 1 : s->c[(f - 1) / 2].order; }
static int dark(const State *s, int h, int x) { return BIT(s->h[h].b.blind, x - 1) || (x == 1 && s->h[h].b.rot); }   /* the file fails */
static int floor_(const State *s, int h, int x) { return dark(s, h, x) && !on[S2] ? -1 : ford(s, x, HELD(s->h[h].b, x)); }
static int hasfile(const State *s, int k) { return s->c[k].r[0].file || s->c[k].r[1].file; }
static int filekey(const State *s, int k) { return s->c[k].r[0].file ? s->c[k].r[0].key : s->c[k].r[1].file ? s->c[k].r[1].key : 0; }
static int keyfile(const State *s, int x) { for (int k = 0; k < K; k++) if (filekey(s, k) == x) return 1; return 0; }
/* O3: a place belongs to a key by its stored share and, while none reads whole, by the hash. "bad" lists failed reads:
 * bits 0 and 1 the shares, 2 the hash of the key, 3 the hash and order of the committee. -1: no key reads. */
static int belongs(const State *s, int h, int k, int bad) {
  Place p = s->h[h].p[k];
  if (!on[BY_HASH]) for (int r = 0; r < 2; r++) if (SH(p, r) == 1 && !BIT(bad, r)) return s->c[k].r[r].key;
  if (on[BY_SHARE]) return 0;
  return p.kh == TORN || (p.kh && BIT(bad, 2)) ? -1 : p.kh;
}
static int ordered(const State *s, int h, int k, int bad) {        /* the order reads from a whole share or from the record */
  Place p = s->h[h].p[k];
  for (int r = 0; r < 2; r++) if (SH(p, r) == 1 && !BIT(bad, r)) return 1;
  return p.ch == 1 && !BIT(bad, 3);
}
static int below(const State *s, int k, int x, int f) {            /* committee k lies below the file f */
  int o = ford(s, x, f);
  return s->c[k].order < o || (on[TIE] && x != Z && s->c[k].order == o && k < (f - 1) / 2);
}
static int barred(const State *s, int h, int k, int x) {           /* O3: C1 and the store refuse below the held file */
  return (on[S2] || !dark(s, h, x)) && below(s, k, x, HELD(s->h[h].b, x));
}
static int words_hold(const State *s, int k, int r) {              /* L: T' new parties say that their machines hold it */
  int n = 0, want = on[K2] ? gbound(k) + 1 : on[MOREW] && N[k] - T[k] + 1 > T[k] ? N[k] - T[k] + 1 : T[k];
  EACH(k, j) n += s->h[j].b.ctrl || (on[K2] ? s->h[j].p[k].said != 0 : BIT(s->h[j].p[k].said, r));
  return n >= want;
}
static int due(const State *s, int h, int k, int x, int f, int bad) {   /* O3: places of this key with lower order */
  int o = ford(s, x, f), b = belongs(s, h, k, bad);
  if (o >= 0 && !ordered(s, h, k, bad) && s->h[h].p[k].ch) return on[MISSLOW] && !on[S1] && b == x;
  if (o < 0 || !ordered(s, h, k, bad) || (x != Z && k == (f - 1) / 2)) return 0;
  if (on[ANYKEY] ? b <= 0 : b != x) return 0;
  return on[ANYORD] || below(s, k, x, f) || (on[EQER] && s->c[k].order == o);
}
static int dueany(const State *s, int h, int k) {
  for (int x = 1; x <= Z; x++) if (due(s, h, k, x, HELD(s->h[h].b, x), 0)) return 1;
  return 0;
}
static int unread(const State *s, int h, int k, int y, int bad) {   /* a part that names the key or the order stands and fails */
  Place p = s->h[h].p[k]; int key = belongs(s, h, k, bad);
  return key < 0 || (key == y && p.ch && !ordered(s, h, k, bad));
}
static int stuck(const State *s, int h) {                          /* control: a part that fails stops the step, so a start cannot end */
  if (on[PURE]) PL(h, k) for (int y = 1; y <= Z; y++) if (HELD(s->h[h].b, y) && unread(s, h, k, y, 0)) return s->h[h].b.down;
  return 0;
}
static int sound(const State *s, int h, int k) { return clean(s, h) && !s->h[h].p[k].faulty; }
static int stands(const State *s, int h, int k, int r) {           /* a true share with the keys that signing and dealing read */
  Place p = s->h[h].p[k];
  return sound(s, h, k) && SH(p, r) == 1 && !BIT(p.fals, r) && s->c[k].r[r].tru && p.keys && p.coin;
}
static int count(const State *s, int k, int r) { int n = 0; EACH(k, h) n += stands(s, h, k, r); return n; }
static void wipe(Place *p) { p->ns = p->deal = p->batch = p->cons = p->tested = 0; }
static void crash(State *s, int h) { PL(h, k) wipe(&s->h[h].p[k]); s->h[h].b.down = 1; s->h[h].b.blind = s->h[h].b.pend = 0; }

static void emit(State *s, const char *fmt, ...);
typedef struct { int t, k, r; } Op;
enum { W_FILE, W_KH, W_CH, W_SH, W_KEPT, E_KEYS, E_COIN, E_SEED, E_SH, E_CH, E_KH };
static int apply(State *s, int h, Op o, int torn) {                /* one write; returns 0 if a cut leaves nothing new */
  Box *b = &s->h[h].b; Place *p = &s->h[h].p[o.t == W_FILE ? 0 : o.k];
  switch (o.t) {
  case W_FILE:
    if (torn) { if (on[S2]) return 0; setheld(b, o.k, BAD); return 1; }
    setheld(b, o.k, o.r); b->blind &= ~(1 << (o.k - 1)); b->rot &= o.k != 1;
    if (o.k != Z) {
      int t = ford(s, o.k, o.r) + 1, sh = 3 * (o.k - 1), k = (o.r - 1) / 2;
      if (t > (b->top >> sh & 7)) b->top = (b->top & ~(7 << sh)) | t << sh;
      if (t > s->gtop[o.k]) s->gtop[o.k] = t;
      if (IN(k, h) && !on[K2]) s->h[h].p[k].said |= 1 << ((o.r - 1) & 1);
    }
    return 1;
  case W_KEPT: if (torn) return 0; p->kept |= 1 << o.r; p->said |= on[K2]; return 1;
  case W_KH:                                                       /* O2: a key is known by its hash or share */
    if (torn && on[S1]) return 0;
    p->kh = torn ? TORN : o.r; if (!torn) b->knows |= 1 << (o.r - 1); return 1;
  case W_CH: if (torn && on[S1]) return 0; p->ch = torn ? 2 : 1; return 1;
  case W_SH: setsh(p, o.r, torn ? 2 : 1); if (!torn) b->knows |= 1 << (s->c[o.k].r[o.r].key - 1); return 1;
  case E_KEYS: if (torn) return 0; p->keys = 0; return 1;
  case E_COIN: if (torn) return 0; p->coin = 0; return 1;
  case E_SEED: if (torn) return 0; p->seed = 0; return 1;
  case E_SH: if (torn && SH(*p, o.r) == 2) return 0; setsh(p, o.r, torn ? 2 : 0); return 1;
  case E_CH: if (torn && p->ch == 2) return 0; p->ch = torn ? 2 : 0; return 1;
  case E_KH: if (torn && p->kh == TORN) return 0; p->kh = torn ? TORN : 0; if (!torn) p->kept = 0; return 1;
  }
  return 0;
}
/* Emits each cut of an act, and leaves the whole act in s. */
static void writes(State *s, int h, Op *w, int n, const char *name) {
  int cut = s->crashes < CRASHES;
  for (int i = 0; i < n; i++) {
    if (cut) { State t = *s; if (apply(&t, h, w[i], 1)) { crash(&t, h); t.crashes++; emit(&t, "%s[cut in write %d]", name, i + 1); } }
    apply(s, h, w[i], 0);
    if (cut && i < n - 1) { State t = *s; crash(&t, h); t.crashes++; emit(&t, "%s[cut after write %d]", name, i + 1); }
  }
}
/* O3. x, f: the key and file that come in, or 0 at a start. bad[k]: failed reads; badf: the key whose held file fails. */
static void step3(const State *s0, int h, int x, int f, const int *bad, int badf, int nbad, const char *name) {
  State t = *s0, *s = &t; Op w[40]; int n = 0, d = 0; Box *b = &s->h[h].b;
  s->reads += nbad;
  int over = 0, split = on[SP_TAKE] && b->pend;
  if (badf) { if (on[PURE]) return; b->blind |= 1 << (badf - 1); }
  int store = x && (on[LOWREP] || floor_(s, h, x) < ford(s, x, f) + (on[S2] ? dark(s, h, x) : 1));
                                                                   /* it stores the file unless it holds a higher one */
  if (on[TIE] && x && x != Z && floor_(s, h, x) == ford(s, x, f)) store = (HELD(*b, x) - 1) / 2 < (f - 1) / 2 + dark(s, h, x);
  PL(h, k) for (int y = 1; y <= Z; y++) {
    int g = y == x && store ? f : dark(s, h, y) ? 0 : HELD(*b, y);
    if (ford(s, y, g) < 0 || (x && y != x) || (!x && on[NO_REP])) continue;
    if (due(s, h, k, y, g, bad[k])) d |= 1 << k;
    else if (unread(s, h, k, y, bad[k])) {                            /* it passes over the place */
      Place *p = &s->h[h].p[k];
      if (on[PURE]) return;
      over |= secret(*p);
      if (on[S1] && below(s, k, y, g)) for (int r = 0; r < 2; r++)   /* S1: sessions end by key and order in memory */
        if (s->c[k].r[r].key == y && (kind[k] != 'G' || NS(*p, r) != 1)) setns(p, r, 0), p->deal = 0;
    }
  }
  if (store && x != Z && (on[DROPF] || on[DROPS])) {               /* controls: the file is dropped, and counts as handed */
    int any = 0, o = ford(s, x, f) + 1, sh = 3 * (x - 1);
    PL(h, k) any |= belongs(s, h, k, 0) == x && (on[DROPF] || s->h[h].p[k].sh);
    if (!any) { store = d = 0; if (o > (b->top >> sh & 7)) b->top = (b->top & ~(7 << sh)) | o << sh; }
  }
  if (store && !on[FILELAST]) w[n++] = (Op){W_FILE, x, f};
  /* keys, coin secrets and seeds, then shares, and last the hashes with the order number */
  static const int spec[] = {E_KEYS, E_COIN, E_SEED, E_SH, E_CH, E_KH}, hash1[] = {E_KH, E_CH, E_SH, E_KEYS, E_COIN, E_SEED},
    share1[] = {E_SH, E_KEYS, E_COIN, E_SEED, E_CH, E_KH};
  const int *seq = on[HASH1] ? hash1 : on[SHARE1] ? share1 : spec;
  for (int i = 0; i < 6; i++) PL(h, k) if (BIT(d, k)) {
    Place p = s->h[h].p[k];
    if (seq[i] == E_SH) { for (int r = 0; r < 2; r++) if (SH(p, r)) w[n++] = (Op){E_SH, k, r}; continue; }
    int has = seq[i] == E_KEYS ? p.keys : seq[i] == E_COIN ? p.coin && !on[K_COIN] : seq[i] == E_SEED ? p.seed && !on[K_SEED]
            : seq[i] == E_CH ? p.ch : p.kh;
    if (has) w[n++] = (Op){seq[i], k, 0};
  }
  if (store && on[FILELAST]) w[n++] = (Op){W_FILE, x, f};
  PL(h, k) if (BIT(d, k)) {                                        /* ends sessions and batches, drops consents */
    Place *p = &s->h[h].p[k], q = *p;
    wipe(p);
    if (on[SP_C1] || on[SP_STORE]) p->tested = q.tested;
    if (on[K_SESS] || split) p->ns = q.ns, p->deal = q.deal;
    if (on[K_GEN]) for (int r = 0; r < 2; r++) if (s->c[k].r[r].key != x) setns(p, r, NS(q, r));
    if (on[K_BATCH]) p->batch = x && (SH(q, 0) == 1 || SH(q, 1) == 1);                 /* batches need no consent */
    if (on[K_CONS]) p->cons = q.cons;
  }
  writes(s, h, w, n, name);
  PL(h, k) if (BIT(d, k)) s->h[h].p[k].ended = 1;
  if (on[DROPF])                                                   /* sec. 1: it keeps the file with no place left */
    for (int y = 1; y <= Z; y++) { int any = 0; PL(h, k) any |= belongs(s, h, k, 0) == y; if (!any) setheld(b, y, 0); }
  if (!split && s0->h[h].b.pend) PL(h, k) over |= dueany(s, h, k);
  b->down = 0; b->pend = on[S1] && over;                           /* under S1 such a step has not finished */
  emit(s, "%s", name);
}
static void step3s(const State *s, int h, int x, int f, const char *name) {   /* each choice of up to two failed reads */
  int bad[MAXK] = {0}, part[20][2], n = 0, left = READS - s->reads; char buf[96];
  static const char *what[] = {"share a", "share b", "key hash", "record"};
  step3(s, h, x, f, bad, 0, 0, name);
  if (left < 1) return;
  for (int y = 1; y <= Z; y++) if ((!x || y == x) && !dark(s, h, y) && floor_(s, h, y) >= 0 && !on[PARTSF]) {
    NAME(buf, 96, "%s[file fails]", name); step3(s, h, x, f, bad, y, 1, buf);
  }
  PL(h, k) { Place p = s->h[h].p[k];
    if (secret(p) && !on[FILESF]) for (int i = 0; i < 4; i++)
      if (i < 2 ? SH(p, i) == 1 : i == 2 ? p.kh && p.kh != TORN : p.ch == 1) part[n][0] = k, part[n++][1] = i; }
  for (int i = 0; i < n; i++) for (int j = i; j < (left > 1 ? n : i + 1); j++) {
    if (part[i][0] != part[j][0]) continue;
    bad[part[i][0]] = 1 << part[i][1] | 1 << part[j][1];
    NAME(buf, 96, j > i ? "%s[k%d: %s and %s fail]" : "%s[k%d: %s fails]", name, part[i][0], what[part[i][1]], what[part[j][1]]);
    step3(s, h, x, f, bad, 0, 1 + (j > i), buf);
    bad[part[i][0]] = 0;
  }
}
static int maxorder(const State *s, int x);
static int within(const State *s) {                                /* the budgets f and g of each committee */
  for (int k = 0; k < K; k++) if (s->c[k].named && s->c[k].namer != ADV) {
    int e = 0, f = 0;
    EACH(k, h) e += s->h[h].p[k].exposed, f += s->h[h].p[k].faulty;
    if (on[UPFREE] && kind[k] == 'M' && s->c[k].order < maxorder(s, s->c[k].key)) f = 0;
    if (e > fbound(k) || (f > gbound(k) && (!on[LEADONLY] || s->c[k].lead))) return 0;
  }
  return 1;
}
static int early(const State *s, int k) {                          /* a read before the first file is a fault */
  if (on[EARLY]) return 0;
  if (on[FROMMARK]) return !s->c[k].r[0].marked && !s->c[k].r[1].marked;
  return !hasfile(s, k);
}
static void faults(const State *s, int h) {
  State t; int live = 0, fresh = 0;
  if (!clean(s, h)) return;
  PL(h, k) if (secret(s->h[h].p[k])) live++, fresh += !s->h[h].p[k].exposed;
  if (on[ROT] && live && !s->h[h].b.rot && HELD(s->h[h].b, 1) > 2 * (kind[0] == 'F')) { t = *s; t.h[h].b.rot = 1; emit(&t, "file-fails-for-good(h%d)", h); }
  if (on[NAMEFREE]) PL(h, k) if (s->c[k].afirst && SH(s->h[h].p[k], 1) == 1) {        /* g is asked for the first name alone */
    t = *s; setsh(&t.h[h].p[k], 1, 2); emit(&t, "damage(h%d,k%db)", h, k);
  }
  if (live ? s->faults >= FAULTS : !on[LATEFALL]) return;
  if (fresh) {
    t = *s; t.faults++;
    PL(h, k) if (secret(s->h[h].p[k]) && !s->h[h].p[k].exposed) t.h[h].p[k].exposed = 1, t.h[h].p[k].faulty |= early(s, k);
    if (within(&t)) emit(&t, "read(h%d)", h);
  }
  for (int kill = 0; kill < 1 + (fresh > 0 || (live && on[PLAIN])); kill++) {   /* once all is exposed, control gives more */
    t = *s; t.faults += live > 0; memset(&t.h[h], 0, sizeof(Host));
    if (kill) t.h[h].b.dead = 1; else t.h[h].b.ctrl = 1;
    PL(h, k) { Place p = s->h[h].p[k], *q = &t.h[h].p[k];
      q->exposed = p.exposed || (secret(p) && !kill); q->faulty = p.faulty || secret(p);
      if (!q->exposed) q->joined = p.joined, q->echoed = p.echoed;
      if (kill) q->mark = p.mark, q->said = p.said; }
    if (within(&t)) emit(&t, kill ? "destroy(h%d)" : live ? "control(h%d)" : "fall-after-erasure(h%d)", h);
  }
  PL(h, k) { Place p = s->h[h].p[k];
    if (on[LOSEP] && live > 1 && secret(p)) {
      t = *s; t.faults++; Place *q = &t.h[h].p[k];
      wipe(q); q->seed = q->keys = q->coin = q->kh = q->ch = q->sh = q->kept = 0; q->faulty = 1;
      if (within(&t)) emit(&t, "lose(h%d,k%d)", h, k);
    }
    if (on[DAMAGE]) for (int r = 0; r < 2; r++) if (SH(p, r) == 1) {
      t = *s; t.faults++; setsh(&t.h[h].p[k], r, 2); t.h[h].p[k].faulty = 1;
      if (within(&t)) emit(&t, "damage(h%d,k%d%c)", h, k, 'a' + r);
    } }
}

static int maxorder(const State *s, int x) {
  int o = 0;
  for (int k = 0; k < K; k++) if (s->c[k].named && (s->c[k].key == x || kind[k] == 'G') && s->c[k].order > o) o = s->c[k].order;
  return o;
}
static int exists(const State *s, int k, int r) { return s->c[k].named && s->c[k].r[r].loaded; }
static int shown(const State *s, int k, int r) { return on[K3] ? filekey(s, k) == s->c[k].r[r].key : s->c[k].r[r].file; }
static int takes(const State *s, int h, int k) {                   /* O5: a small step above the number, or the number itself */
  Box b = s->h[h].b; int o = s->c[k].order;
  if (!on[NUMBERS]) return o == maxorder(s, s->c[k].key);
  return o == b.num ? b.nh == k || on[NO_ORDER] : o > b.num && (o != TOP || on[NOSTEP] || !(b.knows & 1 || on[K4]));
}
static int wordfloor(const State *s, int h, int x) {               /* L: no word from below the highest file held */
  int o = on[NO_LOWW] ? -1 : floor_(s, h, x);
  if (on[OWNFLOOR]) PL(h, k) if (s->h[h].p[k].sh && belongs(s, h, k, 0) == x && s->c[k].order > o) o = s->c[k].order;
  return o;
}
static void birth(State *s, int k, int x, int o, int namer) {      /* sec. 1: fresh keys for each committee */
  Com *c = &s->c[k]; c->named = 1; c->key = x; c->order = o; c->namer = namer;
  EACH(k, h) { Place *p = &s->h[h].p[k]; if (s->h[h].b.ctrl) p->exposed = p->faulty = 1; else p->seed = p->keys = p->coin = 1; }
  if (on[END_UP] && namer != ADV) for (int j = 0; j < K; j++) if (j != k && kind[j] == 'M' && s->c[j].named && s->c[j].key == x)
    for (int h = 0; h < H; h++) PL(h, i) {                         /* L: end the sessions and consents of a given-up target */
      s->h[h].p[i].deal &= ~(3 << 2 * j);
      if (i == j) s->h[h].p[i].ns = s->h[h].p[i].cons = 0;
    }
}
static void naming(const State *s) {                               /* O5 */
  int k = 0; State t;
  while (k < K && s->c[k].named) k++;
  if (k == K) return;
  EACH(k, h) if (s->h[h].b.dead) return;
  if (!on[NUMBERS]) {
    for (int x = 1; x < Z; x++) {
      int ok = 0, m = maxorder(s, x);
      for (int j = 0; j < K; j++) for (int r = 0; r < 2; r++) ok |= exists(s, j, r) && s->c[j].r[r].key == x;
      for (int o = m + 1; ok && o >= (on[NO_ORDER] ? 1 : m + 1); o--) {
        t = *s; birth(&t, k, x, o, 0); if (within(&t)) emit(&t, "name(k%d,key%d,order%d)", k, x, o);
      } }
    return;
  }
  for (int j = 0; j < k; j++) if (s->c[j].key == 1 && (exists(s, j, 0) || exists(s, j, 1))) {
    int c = 0, lo = s->c[j].order, hi = 0;
    for (int i = 0; i < k; i++) if (s->c[i].order < TOP && s->c[i].order > hi) hi = s->c[i].order;
    hi += 1 + (k > 1 && k < K - 1);                                /* a gap serves only a later name */
    EACH(j, h) c += s->h[h].b.ctrl;
    if (c >= T[j] || on[NO_SRC])                                   /* L: T retired parties that fell */
      for (int o = lo + 1; o <= TOP; o++) if (o <= hi || o == TOP) {
      t = *s; birth(&t, k, 1, o, ADV); emit(&t, "adversary-names(k%d,order%d)", k, o);
    }
    if (!on[NO_ORDER])                                             /* O5: the parties of one committee agree on each number */
      for (int i = 0; i < k; i++) if (kind[i] == 'M' && s->c[i].namer == j && s->c[i].order > lo) lo = s->c[i].order;
    for (int o = lo + 1; o <= (on[NOSTEP] ? TOP : hi); o++) if (o <= hi || o == TOP) {
      int some = 0, others[MAXH], n = 0, cheat = 0;
      EACH(j, h) some |= up(s, h) && s->h[h].p[j].sh && s->h[h].b.num < o + on[NO_ORDER];
      if (!some) continue;
      t = *s; birth(&t, k, 1, o, j);
      if (!within(&t)) continue;
      if (!on[TELL1]) { emit(&t, "agree(k%d:k%d,order%d)", j, k, o); continue; }
      for (int h = 0; h < H; h++) if (clean(s, h) && s->h[h].b.knows & 1 && s->h[h].b.num < o) {   /* told before any consent */
        if (IN(j, h) && s->h[h].p[j].sh) t.h[h].b.num = o, t.h[h].b.nh = k; else others[n++] = h;
      }
      for (int m = 0; m < 1 << n; m++) {
        State u = t; int ok = 1;
        for (int i = 0; i < n; i++) {
          int h = others[i]; cheat = 0;
          EACH(j, a) cheat |= s->h[a].b.ctrl;
          int hears = filekey(s, j) == 1 && s->c[j].order >= wordfloor(s, h, 1);
          if (BIT(m, i)) ok &= cheat || !hears; else if (hears) u.h[h].b.num = o, u.h[h].b.nh = k; else ok = 0;
        }
        if (ok) emit(&u, m ? "agree(k%d:k%d,order%d)[some keep their number]" : "agree(k%d:k%d,order%d)", j, k, o);
      } } }
}
static void telling(const State *s, int h) {                       /* O5: the least answer of T parties of a committee with a file */
  if (!on[NUMBERS] || on[K4] || !(s->h[h].b.knows & 1)) return;
  if (on[NO_SRC] && s->h[h].b.num < TOP) { State t = *s; t.h[h].b.num = TOP; t.h[h].b.nh = OTHER; emit(&t, "tell(h%d,top,by a false source)", h); }
  for (int q = 0; q < K; q++) if (s->c[q].named && filekey(s, q) == 1 && s->c[q].order >= wordfloor(s, h, 1)) {
    int c = 0;
    EACH(q, a) c += s->h[a].b.ctrl;
    for (int v = s->h[h].b.num + 1; v <= TOP; v++) if (v < TOP || !on[STEPTELL]) {
      int atleast = 0, with = -1;
      EACH(q, a) if (clean(s, a) && s->h[a].b.num >= v) { atleast++; if (s->h[a].b.num == v) with = s->h[a].b.nh; }
      if (c + atleast < T[q] || (!c && with < 0)) continue;
      int named = v == TOP;
      for (int i = 0; i < K; i++) named |= s->c[i].named && s->c[i].order == v;
      if (!named) continue;
      for (int lie = with < 0; lie < 1 + (c > 0 && (v < TOP || with < 0)); lie++) {
        State t = *s; t.h[h].b.num = v; t.h[h].b.nh = lie ? OTHER : with;
        if (v == TOP) emit(&t, "tell(h%d,top,by k%d)", h, q);
        else emit(&t, lie ? "tell(h%d,order%d,other hash,by k%d)" : "tell(h%d,order%d,by k%d)", h, v, q);
      } } }
}
static void runs(const State *s, int k) {                          /* the coordinator's steps on committee k */
  const Com *c = &s->c[k]; State t;
  unsigned long was = emitted;
  for (int r = 0; r < RUNS && !(eager && emitted > was); r++) {
    Run u = c->r[r];
    if (!u.open) {
      if (kind[k] == 'F' || (r && !c->r[0].open) || (eager && (K > 2 || kind[0] != 'F') && kind[k] != 'G')) continue;
      if (kind[k] == 'G') { t = *s; t.c[k].r[r] = (Run){1, r + 1, ADV, 0, 0, 1}; emit(&t, "open(k%d%c)", k, 'a' + r); continue; }
      for (int j = 0; j < K; j++) for (int n = 0; n < 2; n++)
        if (exists(s, j, n) && s->c[j].r[n].key == c->key && s->c[j].order < c->order) {    /* sec. 9 C1: the new order is greater */
          t = *s; t.c[k].r[r] = (Run){1, c->key, j, n, 0, s->c[j].r[n].tru}; emit(&t, "open(k%d%c>k%d%c)", j, 'a' + n, k, 'a' + r);
        }
      if (on[OWNKEY]) { t = *s; t.c[k].r[r] = (Run){1, Z, ADV}; emit(&t, "open(own key>k%d%c)", k, 'a' + r); }
      if (on[NO_SRC]) { t = *s; t.c[k].r[r] = (Run){1, c->key, ADV}; emit(&t, "open(false source>k%d%c)", k, 'a' + r); }
      continue;
    }
    if (!u.loaded) {                                               /* sec. 9 steps 2 to 6: tags of each receiver, T dealers */
      int ok = 1, d = 0;
      EACH(k, h) ok &= s->h[h].p[k].exposed || BIT(s->h[h].p[k].joined, r);
      if (u.src != ADV) EACH(u.src, h) d += s->h[h].p[u.src].exposed || BIT(s->h[h].p[u.src].deal, 2 * k + r);
      if (ok && (u.src == ADV || d >= T[u.src])) {
        t = *s; t.c[k].r[r].loaded = 1;
        for (int h = 0; h < H && h < MAXH; h++) t.h[h].p[u.src & 3].deal &= ~(1 << (2 * k + r));
        emit(&t, "deal(k%d%c)", k, 'a' + r);
      }
      continue;
    }
    if (eager) continue;
    if (u.tru && !u.file) {                                        /* O2, C12: T signers, each unexposed one with its mark */
      int n = 0, o = 0;
      EACH(k, h) { Place p = s->h[h].p[k];
        n += p.exposed || (up(s, h) && SH(p, r) == 1 && ((p.coin && p.keys) || on[B_NOKEYS]) && (on[C_NOFLOOR] || !barred(s, h, k, u.key))
                           && (on[NO_MARK] || (on[MARK_NN] ? p.mark : BIT(p.mark, r)))); }
      if (on[OLD_SIGN] && u.src != ADV) EACH(u.src, h) o += s->h[h].p[u.src].exposed || stands(s, h, u.src, u.srun);
      if (n >= T[k] || (o && o >= T[u.src])) {
        int lead = 1;
        for (int j = 0; j < K; j++) if (filekey(s, j) == u.key && s->c[j].order > c->order) lead = 0;
        t = *s; t.c[k].r[r].file = 1; t.c[k].lead |= on[LEADONLY] && lead;
        if (within(&t)) emit(&t, "sign-file(k%d%c)", k, 'a' + r);
      }
    }
    if (kind[k] == 'G' && !BIT(s->inuse, u.key)) {                 /* sec. 6.3: T reports, each with a file if asked */
      int n = 0;
      EACH(k, h) { int f = HELD(s->h[h].b, u.key);
        n += s->h[h].b.ctrl || (up(s, h) && BIT(s->h[h].p[k].mark, r) && (!on[VFILE] || (f && f != BAD && (f - 1) / 2 == k))); }
      if (on[K2] ? u.file && words_hold(s, k, r) : n >= T[k] && (u.file || !on[VFILE])) { t = *s; t.inuse |= 1 << u.key; emit(&t, "take-into-use(key%d)", u.key); }
    } }
}
static int otherkey(const State *s, int h, int k, int x, int *fails) {   /* sec. 9: it stores a share of another key */
  Place p = s->h[h].p[k];
  for (int r = 0; r < 2; r++) if (SH(p, r) && s->c[k].r[r].key != x) {
    if (!on[ABSENT] || on[S1]) return 1;
    *fails += SH(p, r) == 1;
  }
  return 0;
}

static void give(const State *s, int h, int k, int r) {            /* sec. 9 C1 at an old party, with its consent */
  Run u = s->c[k].r[r]; int j = u.src;
  if (j == ADV || u.loaded || !IN(j, h)) return;
  Place p = s->h[h].p[j];
  if (p.exposed || BIT(p.deal, 2 * k + r) || SH(p, u.srun) != 1 || !p.keys || !p.coin) return;
  if (!on[C_NOFLOOR] && barred(s, h, j, u.key)) return;
  if (!takes(s, h, k) || (on[NUMBERS] && s->c[k].namer != j) || (on[SEEN] && !keyfile(s, u.key))) return;
  if (on[DEALMARK] && !BIT(p.mark, u.srun)) return;                /* O4: a share serves with no mark */
  State t = *s; t.h[h].p[j].deal |= 1 << (2 * k + r);
  if (on[NUMBERS]) t.h[h].b.num = s->c[k].order, t.h[h].b.nh = k;
  emit(&t, "give(h%d,k%d%c)", h, k, 'a' + r);
}
static void join(const State *s, int h, int k, int r);
static void consent(const State *s, int h, int k, int r) {         /* L: what the application of a new party asks */
  Run u = s->c[k].r[r]; Place p = s->h[h].p[k]; int j = u.src, n = 0;
  if (kind[k] == 'G' || BIT(p.cons, r) || BIT(p.joined, r) || !p.keys) return;
  if (u.key != Z) {
    int again = p.told == u.key && p.from == j;                    /* words that it has counted before */
    if (!takes(s, h, k) && !(on[UNTOLD] && again)) return;
    if (!on[NO_SRC] && !shown(s, j, u.srun)) return;               /* a file on the old committee (without K3: and share) */
    if (j != ADV && !again && s->c[j].order < wordfloor(s, h, u.key)) return;
    if (on[NUMBERS] && j != ADV && !again) {                       /* T old parties, each at this number or a step below */
      EACH(j, a) n += s->h[a].b.ctrl || (clean(s, a) && SH(s->h[a].p[j], u.srun) == 1 && s->c[k].namer == j && takes(s, a, k));
      if (n < T[j]) return;
    }
  }
  State t = *s; t.h[h].p[k].cons |= 1 << r; t.h[h].p[k].told = u.key; t.h[h].p[k].from = j & 3; t.h[h].b.knows |= 1 << (u.key - 1);
  if (on[NUMBERS] && u.key == 1) t.h[h].b.num = s->c[k].order, t.h[h].b.nh = k;
  if (on[BINDTELL]) { if (p.kh && p.kh != TORN && p.kh != u.key) return; t.h[h].p[k].kh = u.key; t.h[h].p[k].ch = 1;
    if (barred(s, h, k, u.key)) return; }
  if (on[LATEJOIN]) emit(&t, "consent(h%d,k%d%c)", h, k, 'a' + r); else join(&t, h, k, r);
}
static void join(const State *s, int h, int k, int r) {            /* sec. 1; C1 of sec. 6, and of sec. 9 at a new party */
  Run u = s->c[k].r[r]; Place p = s->h[h].p[k]; int gen = kind[k] == 'G', fails = 0, late = on[SP_C1] && p.tested == 1 + r;
  if (BIT(p.joined, r) || u.loaded) return;
  for (int blind = 0; blind < 2; blind++) {
    if (blind && (gen || on[S2] || on[PARTSF] || late || floor_(s, h, u.key) < 0)) return;
    fails = blind;
    if (!late) {
      if (!p.keys || !p.coin || (p.tested && on[SP_C1])) return;
      if (gen) { if (p.sh && !on[G_NOTEST]) return; }              /* no share, damaged or whole */
      else {
        int bar = barred(s, h, k, u.key) || (on[LOWSRC] && u.src != ADV && barred(s, h, u.src, u.key));
        if (!BIT(p.cons, r) || (bar && !blind && !on[C_NOFLOOR])) continue;
        if (otherkey(s, h, k, u.key, &fails)) return;
        if (p.kh && p.kh != TORN && p.kh != u.key) { if (!on[ABSENT] || on[S1]) return; fails++; }   /* no other key */
      }
    }
    if (s->reads + fails > READS || (fails && eager)) continue;
    State t = *s; Op w[2]; int n = 0; char name[64];
    t.reads += fails; t.h[h].p[k].cons &= ~(1 << r);
    if (on[SP_C1] && !late) { t.h[h].p[k].tested = 1 + r; emit(&t, "test-C1(h%d,k%d%c)", h, k, 'a' + r); return; }
    if (late) t.h[h].p[k].tested = 0;
    if (!on[REC_STORE]) {                                          /* the key hash first, then hash and order */
      if (!gen && p.kh != u.key && !on[NO_KH]) w[n++] = (Op){W_KH, k, u.key};
      if (p.ch != 1) w[n++] = (Op){W_CH, k, 0};
    }
    NAME(name, 64, fails ? "join(h%d,k%d%c)[%d failed reads]" : "join(h%d,k%d%c)", h, k, 'a' + r, fails);
    writes(&t, h, w, n, name);
    setns(&t.h[h].p[k], r, 1); t.h[h].p[k].joined |= 1 << r;
    emit(&t, "%s", name);
    if (!blind) return;
  }
}
static void store(const State *s, int h, int k, int r) {           /* sec. 6.3 step 5, sec. 9 step 7, O1, O3 */
  Run u = s->c[k].r[r]; Place p = s->h[h].p[k]; int gen = kind[k] == 'G', late = on[SP_STORE] && p.tested == 1 + r;
  if ((NS(p, r) != 1 && !late) || !u.loaded) return;
  if (on[ECHO1] && !BIT(p.echoed, r)) { State t = *s; t.h[h].p[k].echoed |= 1 << r; emit(&t, "echo(h%d,k%d%c)", h, k, 'a' + r); return; }
  for (int blind = 0; blind < 2; blind++) {
    int fails = blind;
    if (blind && (on[S2] || on[PARTSF] || late || floor_(s, h, u.key) < 0)) return;
    if (!late) {
      if ((p.tested && on[SP_STORE]) || (!p.keys && !on[S_NOKEYS])) return;   /* O3: keys on the disk */
      if (!blind && !on[S_NOFLOOR] && barred(s, h, k, u.key)) continue;
      if (gen ? p.sh && !on[G_NORE] : otherkey(s, h, k, u.key, &fails)) return;   /* the test is repeated */
    }
    if (s->reads + fails > READS) continue;
    State t = *s; Op w[4]; int n = 0; char name[64];
    t.reads += fails;
    if (on[SP_STORE] && !late) { t.h[h].p[k].tested = 1 + r; emit(&t, "test-store(h%d,k%d%c)", h, k, 'a' + r); return; }
    if (late) t.h[h].p[k].tested = 0;
    int kh = (gen ? !on[NO_KHS] : on[REC_STORE]) && p.kh != u.key;  /* O3: a key generation writes the hash first */
    if (kh && !on[KH_AFTER]) w[n++] = (Op){W_KH, k, u.key};
    if (on[REC_STORE] && p.ch != 1) w[n++] = (Op){W_CH, k, 0};
    if (on[REPLACES] && SH(p, !r)) w[n++] = (Op){E_SH, k, !r};     /* O4: shares are kept by name */
    w[n++] = (Op){W_SH, k, r};
    if (kh && on[KH_AFTER]) w[n++] = (Op){W_KH, k, u.key};
    NAME(name, 64, fails ? "store(h%d,k%d%c)[%d failed reads]" : "store(h%d,k%d%c)", h, k, 'a' + r, fails);
    writes(&t, h, w, n, name);
    setns(&t.h[h].p[k], r, NS(p, r) ? 2 : 0); t.h[h].p[k].echoed |= 1 << r;
    emit(&t, "%s", name);
    if (!blind) return;
  }
}
static void mark(const State *s, int h, int k, int r) {            /* O1: the echo of each other party passes */
  Place p = s->h[h].p[k]; int ok = NS(p, r) == 2, plant = on[PLANT] && SH(p, r) == 1 && !BIT(p.mark, r);
  if (!p.exposed) EACH(k, a) ok &= s->h[a].p[k].exposed || BIT(s->h[a].p[k].echoed, r);
  if (!ok && !plant) return;
  State t = *s; t.h[h].p[k].mark |= 1 << r; setns(&t.h[h].p[k], r, 0);
  if (!p.exposed && !s->c[k].r[r].marked) {                        /* shares of places exposed by now may be false */
    t.c[k].r[r].marked = 1; t.c[k].afirst |= on[NAMEFREE] && !r && !s->c[k].r[1].marked;
    EACH(k, a) if (s->h[a].p[k].exposed && clean(s, a)) t.h[a].p[k].fals |= 1 << r;
  }
  emit(&t, ok ? "mark(h%d,k%d%c)" : "plant-mark(h%d,k%d%c)", h, k, 'a' + r);
}
static void take(const State *s, int h, int x, int f) {            /* O2, L: what the application tests before it hands on */
  Box b = s->h[h].b; char name[48]; int o = ford(s, x, f);
  if (!BIT(b.knows, x - 1) && !on[ANYFILE]) return;
  if (x == Z) { NAME(name, 48, "hand(h%d,own key,order%d)", h, o); step3s(s, h, x, f, name); return; }
  int k = (f - 1) / 2, r = (f - 1) & 1, n = 0, old = 0;
  int own = on[K1] && IN(k, h) && belongs(s, h, k, 0) == x;
  if (own && !s->h[h].p[k].kept) {                                 /* K1: kept for the place, and not taken */
    State t = *s; apply(&t, h, (Op){W_KEPT, k, r}, 0); emit(&t, "keep(h%d,k%d%c)", h, k, 'a' + r);
  }
  if (on[READBACK]) { EACH(k, a) n += s->h[a].b.ctrl || s->h[a].p[k].exposed || BIT(s->h[a].p[k].mark, r); if (n < T[k]) return; }
  PL(h, j) { Place p = s->h[h].p[j];
    old |= secret(p) && below(s, j, x, f) && (p.told == x || belongs(s, h, j, 0) == x); }
  if ((on[K2] || (old && !IN(k, h))) && !on[NO_WORDS] && !words_hold(s, k, r)) return;   /* an old place and no new one */
  NAME(name, 48, "hand(h%d,k%d%c)", h, k, 'a' + r);
  if (on[SP_TAKE] && !b.pend) {
    State t = *s; PL(h, j) if (due(s, h, j, x, f, 0)) wipe(&t.h[h].p[j]);
    t.h[h].b.pend = 1; emit(&t, "end-sessions(h%d)", h); return;
  }
  State t = *s;
  if (own) apply(&t, h, (Op){W_KEPT, k, r}, 0);
  step3s(&t, h, x, f, name);
}
static void clear(const State *s, int h, int k) {                  /* sec. 1: the clearing of an unused place */
  Place p = s->h[h].p[k]; int late = on[SP_CLEAR] && p.tested == 3, n = 0; Op w[3]; char name[32];
  int untested = on[CL_UNT] && kind[k] == 'M' && s->c[k].order < maxorder(s, s->c[k].key);   /* a target that was given up */
  if (!secret(p) || !(p.joined || p.told || on[PLAIN]) || (!late && ((p.sh && !untested) || p.tested))) return;
  State t = *s;
  if (on[SP_CLEAR] && !late) { t.h[h].p[k].tested = 3; emit(&t, "test-clear(h%d,k%d)", h, k); return; }
  wipe(&t.h[h].p[k]);
  if (on[CL_SESS]) t.h[h].p[k].ns = p.ns;
  if (p.seed && !on[CL_KEYS]) w[n++] = (Op){E_SEED, k, 0};
  if (p.coin && on[COIN1]) w[n++] = (Op){E_COIN, k, 0};
  if (p.keys) w[n++] = (Op){E_KEYS, k, 0};
  if (p.coin && !on[COIN1]) w[n++] = (Op){E_COIN, k, 0};
  if (p.seed && on[CL_KEYS]) w[n++] = (Op){E_SEED, k, 0};
  if (!n) return;
  NAME(name, 32, "clear(h%d,k%d)", h, k);
  writes(&t, h, w, n, name);
  t.h[h].p[k].ended = 1; emit(&t, "%s", name);
}
static void next(const State *s) {
  for (int h = 0; h < H; h++) if (clean(s, h) && s->h[h].b.down && !stuck(s, h)) {   /* O3 comes first at each start */
    char name[24]; NAME(name, 24, "start(h%d)", h); step3s(s, h, 0, 0, name); if (!replay && !on[PLAIN]) return;
  }
  if (!replay && !on[PLAIN]) {                                     /* these steps only add options, so they come at once */
    unsigned long was = emitted; eager = 1;
    for (int k = 0; k < K && emitted == was; k++) if (s->c[k].named) {
      runs(s, k);
      if (!on[LATEJOIN] && !on[NUMBERS] && !on[OWNKEY])
        for (int r = 0; r < 2; r++) if (s->c[k].r[r].open) for (int h = 0; h < H && emitted == was; h++) if (up(s, h)) {
        give(s, h, k, r);
        if (emitted == was && IN(k, h) && kind[k] != 'F') kind[k] == 'G' ? join(s, h, k, r) : consent(s, h, k, r);
      } }
    eager = 0;
    if (emitted > was) return;
  }
  naming(s);
  for (int k = 0; k < K; k++) if (s->c[k].named) runs(s, k);
  for (int h = 0; h < H; h++) {
    faults(s, h);
    if (!up(s, h)) continue;
    if (on[PLAIN] || (s->reads < READS && s->h[h].b.held && !on[PARTSF])) { State t = *s; crash(&t, h); emit(&t, "crash(h%d)", h); }
    telling(s, h);
    for (int k = 0; k < K; k++) if (s->c[k].named) {
      for (int r = 0; r < 2; r++) if (s->c[k].r[r].open) {
        if (s->c[k].r[r].file) take(s, h, s->c[k].r[r].key, 1 + 2 * k + r);
        give(s, h, k, r);
        if (IN(k, h) && kind[k] != 'F') consent(s, h, k, r), join(s, h, k, r), store(s, h, k, r), mark(s, h, k, r);
      }
      if (IN(k, h)) clear(s, h, k);
    }
    if (on[OWNKEY]) for (int o = 1; o <= 3; o += 2) take(s, h, Z, 1 + o);
  }
}

static int helps(const State *s, int h) { PL(h, k) if (sound(s, h, k) && s->h[h].p[k].sh && !dueany(s, h, k)) return 1; return 0; }
static int usable(const State *s, int h, int k, int r) {           /* it would pass C1 under an honest coordinator */
  int x = s->c[k].r[r].key;
  return stands(s, h, k, r) && !dueany(s, h, k) && !below(s, k, x, HELD(s->h[h].b, x)) && !stuck(s, h);
}
static int canshow(const State *s, int k, int r) {                 /* a file on this name is kept by a host that stays, or can be signed */
  int x = s->c[k].r[r].key, n = 0;
  for (int h = 0; h < H; h++) if (helps(s, h) && HELD(s->h[h].b, x) == 1 + 2 * k + r && (!s->h[h].b.rot || on[K1])) return 1;
  EACH(k, h) { if (usable(s, h, k, r)) n += on[NO_MARK] || BIT(s->h[h].p[k].mark, r);
               if (sound(s, h, k) && s->h[h].p[k].sh && BIT(s->h[h].p[k].kept, r) && !below(s, k, x, HELD(s->h[h].b, x))) return 1; }
  return n >= T[k];
}
static int broken(const State *s) {
  int b = 0;
  for (int x = 1; x < Z; x++) {
    int whole = 0, moves = 0, any = 0;
    for (int k = 0; k < K; k++) if (s->c[k].named) for (int r = 0; r < 2; r++) {
      Run u = s->c[k].r[r]; int n = 0;
      if (u.key != x || !u.loaded || !u.tru) continue;
      EACH(k, h) { Place p = s->h[h].p[k];
        n += usable(s, h, k, r) && (x != 1 || s->h[h].b.num != TOP) && (!on[DEALMARK] || BIT(p.mark, r));
        int left = on[SHONLY] ? p.sh : !s->h[h].b.pend ? secret(p) : on[S1] && (NS(p, r) || p.deal);   /* after a pass, memory alone */
        if (up(s, h) && !(on[S2] && dark(s, h, x)) && !p.exposed && left && BIT(p.joined, r)
            && s->c[k].order + 1 < (s->h[h].b.top >> 3 * (x - 1) & 7)) b |= 1 << STALE; }
      any |= count(s, k, r) >= T[k];
      whole |= filekey(s, k) == x && s->c[k].order + 1 >= s->gtop[x] && count(s, k, r) >= T[k];
      moves |= n >= T[k] && (on[NO_SRC] || canshow(s, k, r) || (on[K3] && s->c[k].r[!r].key == x && canshow(s, k, !r)));
      if (u.file && s->c[k].order + 1 >= s->gtop[x] && count(s, k, r) < T[k]) b |= 1 << HOLLOW;
    }
    if (BIT(s->lost, x) && !whole) b |= 1 << LOSS | !any << LOST;
    if (BIT(s->inuse, x) && !moves) b |= 1 << FROZEN;
  }
  for (int k = 0; k < K; k++) if (s->c[k].named) {
    if (s->c[k].r[0].file && s->c[k].r[1].file) b |= 1 << NAMES;
    for (int j = 0; j < k; j++) if (hasfile(s, k) && filekey(s, j) == filekey(s, k) && s->c[j].order == s->c[k].order) {
      if (!on[TIE]) b |= 1 << LINES;
      else EACH(j, h) if (up(s, h) && secret(s->h[h].p[j]) && (HELD(s->h[h].b, filekey(s, k)) - 1) / 2 == k) b |= 1 << LINES;
    }
    EACH(k, h) { Place p = s->h[h].p[k];
      if (!clean(s, h) || !secret(p)) continue;
      if (kind[k] == 'G' && !p.exposed && !p.echoed && (SH(p, 0) == 2 || SH(p, 1) == 2)) b |= 1 << PINNED;
      if (kind[k] == 'M' && s->c[k].namer != ADV && s->h[h].b.num == s->c[k].order && s->h[h].b.nh == OTHER) b |= 1 << MISTOLD;
      if (p.ended || (on[END_KEYS] && up(s, h) && !p.keys)) b |= 1 << GONE;
      if (on[END_FILE] && up(s, h) && p.told && p.told != Z && !p.exposed
          && s->c[k].order + 1 < (s->h[h].b.top >> 3 * (p.told - 1) & 7)) b |= 1 << GONE; }
  }
  return b;
}
/* Drops what no later step or check reads, so that equal futures share one state. */
static void tidy(State *s) {
  for (int k = 0; k < K; k++) if (s->c[k].named) for (int r = 0; r < 2; r++) {
    Run u = s->c[k].r[r]; int waits = !u.loaded;
    EACH(k, h) { Place p = s->h[h].p[k];
      if (u.tru && u.key != Z && sound(s, h, k) && BIT(p.echoed, r) && !BIT(p.fals, r) && !stands(s, h, k, r)) s->lost |= 1 << u.key;
      waits |= NS(p, r) || p.tested; }
    EACH(k, h) { Place *p = &s->h[h].p[k];
      if (secret(*p) || p->tested || on[PLAIN]) continue;
      if (u.loaded) p->joined &= ~(1 << r);
      if (!waits) p->echoed &= ~(1 << r); }
  }
  if (on[PLAIN]) return;
  int low = TOP;
  for (int a = 0; a < H; a++) PL(a, j) if (s->c[j].order < low && secret(s->h[a].p[j])) low = s->c[j].order;
  for (int h = 0; h < H; h++) {
    int stays = 0; Box *b = &s->h[h].b;
    for (int k = 0; k < K; k++) if (IN(k, h)) {
      Place *p = &s->h[h].p[k];
      if (!s->c[k].named || secret(*p) || p->tested || (on[PURE] && (p->kh == TORN || p->ch == 2))) { stays = 1; continue; }
      p->kh = p->ch = p->told = p->from = p->cons = p->kept = p->fals = p->ended = 0;
      if (!on[READBACK]) p->mark = 0;
      if (low >= s->c[k].order && (kind[k] != 'G' || s->inuse) && (!on[NUMBERS] || s->c[K - 1].named)) p->said = p->mark = 0;
    }
    if (!stays && !b->down) { b->top = b->blind = b->rot = b->pend = 0; if (!on[NUMBERS]) b->held = b->knows = 0; }
  }
}
/* The search: breadth first, with hosts of equal membership sorted. */
static int W, cls[MAXH], before[MAXH], found; static uint8_t *pool, want[160]; static uint32_t *parent, *table, cur;
static size_t used, room, mask, first[NC]; static State got; static char label[128];
static void pack(const State *s0, uint8_t *o) {
  const State *s = s0; const Host *at[MAXH];
  for (int i = 0; i < H; i++) { at[i] = &s->h[i];
    for (int j = i, a; (a = before[j]) >= 0 && memcmp(at[a], at[j], sizeof(Host)) > 0; j = a) { const Host *x = at[a]; at[a] = at[j]; at[j] = x; } }
  u64 g = (FAULTS < 99 ? s->faults : 0) | (CRASHES < 99 ? s->crashes : 0) << 4 | s->reads << 8 | s->inuse << 12 | s->gtop[1] << 16 | (s->lost >> 1 & 1) << 19 | s->gtop[2] << 20 | (s->lost >> 2) << 23;
  memcpy(o, &g, 3); o += 3;
  for (int k = 0; k < K; k++) { Com c = s->c[k];
    *o++ = c.named | c.order << 1 | c.key << 4 | c.lead << 6 | c.afirst << 7; *o++ = c.namer; memcpy(o, c.r, 4); o += 4; }
  for (int h = 0; h < H; h++) { memcpy(o, &at[h]->b, 5); o += 5;
    for (int k = 0; k < K; k++) if (IN(k, h)) memcpy(o, &at[h]->p[k], 6), o += 6; }
}
static void unpack(const uint8_t *o, State *s) {
  memset(s, 0, sizeof *s);
  s->faults = o[0] & 15; s->crashes = o[0] >> 4; s->reads = o[1] & 15; s->inuse = o[1] >> 4; s->gtop[1] = o[2] & 7; s->gtop[2] = o[2] >> 4 & 7;
  s->lost = (o[2] >> 3 & 1) << 1 | (o[2] >> 7) << 2; o += 3;
  for (int k = 0; k < K; k++) { Com *c = &s->c[k];
    c->named = *o & 1; c->order = *o >> 1 & 7; c->key = *o >> 4 & 3; c->lead = *o >> 6 & 1; c->afirst = *o >> 7; c->namer = o[1];
    memcpy(c->r, o + 2, 4); o += 6; }
  for (int h = 0; h < H; h++) { memcpy(&s->h[h].b, o, 5); o += 5;
    for (int k = 0; k < K; k++) if (IN(k, h)) memcpy(&s->h[h].p[k], o, 6), o += 6; }
}
static u64 hash(const uint8_t *p) { u64 x = 0, y;
  for (int i = 0; i < W; i += 8) { memcpy(&y, p + i, 8); x = (x ^ y) * 0x9e3779b97f4a7c15u; x ^= x >> 32; }
  return x; }
static void grow(void) {
  free(table); mask = mask * 2 + 1; table = calloc(mask + 1, 4);
  for (size_t i = 0; i < used; i++) { size_t j = hash(pool + i * W) & mask; while (table[j]) j = (j + 1) & mask; table[j] = i + 1; }
}
#include <stdarg.h>
static void emit(State *s, const char *fmt, ...) {
  uint8_t b[160] = {0}; emitted++; tidy(s); pack(s, b);
  if (replay) {
    if (found || memcmp(b, want, W)) return;
    va_list a; va_start(a, fmt); vsnprintf(label, sizeof label, fmt, a); va_end(a); got = *s; found = 1; return;
  }
  size_t j = hash(b) & mask;
  for (; table[j]; j = (j + 1) & mask) if (!memcmp(pool + (size_t)(table[j] - 1) * W, b, W)) return;
  if (used == room) { room += room / 2; pool = realloc(pool, room * W); parent = realloc(parent, room * 4); }
  memcpy(pool + used * W, b, W); parent[used] = cur; table[j] = ++used;
  int v = broken(s);
  for (int c = 0; c < NC; c++) if (BIT(v, c) && !first[c]) first[c] = used;
  if (used * 2 > mask) grow();
}
int main(int argc, char **argv) {
  static State s0; size_t cap = 40000000;
  for (char *p = argv[1]; *p; K++) {
    kind[K] = p[0]; T[K] = p[1] - '0';
    for (p += 3; *p && *p != ','; p++) { mem[K] |= 1 << (*p - '0'); N[K]++; if (*p - '0' >= H) H = *p - '0' + 1; }
    if (*p) p++;
  }
  FAULTS = atoi(argv[2]); CRASHES = atoi(argv[3]); READS = atoi(argv[4]); RUNS = atoi(argv[5]);
  for (int i = 6; i < argc; i++) {
    int ok = 0;
    for (int w = 0; words[w]; w++) if (!strcmp(argv[i], words[w])) on[w] = ok = 1;
    for (int c = 0; c < NC; c++) if (!strncmp(argv[i], "only:", 5) && !strcmp(argv[i] + 5, claims[c])) only = c, ok = 1;
    if (!ok) return printf("unknown word %s\n", argv[i]), 2;
  }
  on[S1] ^= 1; on[S2] ^= 1; on[K3] ^= 1; on[K1] |= on[K2]; on[GHALF] |= on[K2]; on[LATEJOIN] |= on[PLAIN]; on[LATEFALL] |= on[PLAIN];
  W = 3 + 6 * K;
  for (int h = 0; h < H; h++) { W += 5; for (int k = 0; k < K; k++) if (IN(k, h)) cls[h] |= 1 << k, W += 6;
    before[h] = h - 1; while (before[h] >= 0 && cls[before[h]] != cls[h]) before[h]--; }
  W = (W + 7) & ~7;
  for (int k = 0, x = 0; k < K; k++) if (kind[k] != 'M') {
    State *s = &s0; birth(s, k, kind[k] == 'F' ? ++x : 0, 0, 0);
    if (kind[k] == 'G') continue;
    s->c[k].r[0] = (Run){1, x, ADV, 0, 1, 1, 1, 1}; s->inuse |= 1 << x; s->c[k].lead = on[LEADONLY];
    EACH(k, h) { Place *p = &s->h[h].p[k]; p->kh = x; p->ch = p->sh = p->mark = p->joined = p->echoed = 1; p->kept = on[K1];
      apply(s, h, (Op){W_FILE, x, 1 + 2 * k}, 0); p->said = on[K2]; s->h[h].b.knows |= 1 << (x - 1); s->h[h].b.nh = x == 1 ? k : s->h[h].b.nh; }
  }
  if (on[CHEATER]) { Host *c = &s0.h[N[0] - 1]; memset(c, 0, sizeof *c); c->b.ctrl = c->p[0].exposed = c->p[0].faulty = 1; }
  room = 1 << 16; pool = malloc(room * W); parent = malloc(room * 4); mask = (1 << 17) - 1; table = calloc(mask + 1, 4);
  emit(&s0, "");
  for (cur = 0; cur < used && used < cap && !(only >= 0 && first[only]); cur++) { State s; unpack(pool + (size_t)cur * W, &s); next(&s); }
  int ended = cur == used;
  printf("%zu states%s:", used, ended || (only >= 0 && first[only]) ? "" : ", search not ended");
  for (int c = 0; c < NC; c++) if (only < 0 || c == only) printf(" %s %s", claims[c], first[c] ? "broken" : ended ? "kept" : "open");
  printf("\n");
  replay = 1;
  for (int c = 0; c < NC; c++) if (first[c] && (only < 0 || c == only)) {
    uint32_t path[200]; int n = 0; State s = s0;
    for (uint32_t i = first[c] - 1; i; i = parent[i]) path[n++] = i;
    printf("    %s:", claims[c]);
    while (n--) { memcpy(want, pool + (size_t)path[n] * W, W); found = 0; next(&s); s = got; printf(" %s", found ? label : "?"); }
    printf("\n");
  }
  return 0;
}
