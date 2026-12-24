/* Exhaustive search of the rule on cut writes of shares, on the disk of one host. erasure-space.py compiles and runs this file.
 *
 * Use: search DESIGN PLACES BLOCKS WIDTH [word ...]
 * DESIGN is majority, unaided, graupel or gyre. PLACES has a letter for each place of the host: G for a key generation, R for a
 * new place of a resharing. BLOCKS counts the blocks that stores may take, and WIDTH (1 or 2) those of one store. In unaided
 * Moulin and Graupel the second block holds the mark, and else the rest of the share. A word is a setting or a control.
 * Settings. bad: one part or block goes bad for good at any time, for writes or for reads and writes.
 * bad-block: the same for blocks alone. side: the host also writes a
 * part that is no share into free space. files: a key file
 * takes a write that can fail, and a lower one is then removed. shared: in Gyre one proof reaches both places. remove: Graupel's word to remove a record.
 * only:CLAIM stops at the first break of CLAIM.
 * Controls. "Entry" stands for the entry, the name in a list, the name of a record and the space note. A control does what it says,
 * and those that need more words have them where the code tests them. entry-alone-is-no-share: an entry with no whole share bars
 * nothing. record-after-share: a key generation notes its key after the share. no-flush-of-parts and no-flush-of-removals: the host
 * relies on bytes, or on their absence, with no flush. crash-at-start and crash-on-later-file: an erasure that fails there ends the
 * process. failed-store-goes-on: after a failed write of its name Gyre's host goes on and trusts what it reads. act-torn: the write
 * or erasure of seeds and name can leave a mix. ended-at-act: Gyre's erasure counts as ended once seeds and name are gone.
 *
 * Each part and block has two values: what a read shows and what the disk holds. A power cut sets the first to the second.
 * A write that succeeds sets both. One that is cut or fails leaves in each the old value, the new one or, unless the part is
 * written whole or not at all, a mix that keeps the secret bytes of both. Faults are not counted: each load, write and flush
 * may fail, and a crash may cut each write, as often as the adversary likes. So the search ends when no new state appears.
 */
#include <setjmp.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

enum { MAJORITY, UNAIDED, GRAUPEL, GYRE };
enum { KEY, BIND, REC, ENT };   /* parts of a place; in Gyre: seeds with the name, two space notes, and no fourth part */
enum { NL = 14, B0 = 8, LOWER = 12, FILES = 13 };  /* two places of four parts, four blocks, a lower key file, the space of key files */
enum { WHOLE = 1, CUT = 2 };    /* keys: 0 gone, whole, or cut with secret bytes left */
enum { WITHREC = 1 << 15, TORN = 1 << 14, SEED = 1 << 10, PROOF = 1 << 11, SLOT1 = 1 << 12, SIDE = 13 };
enum { FAIL = -1 };
enum { GONE, KEPT, UP, ENDS, NCLAIM };
static const char *claims[] = {"GONE", "KEPT", "UP", "ENDS"};

typedef struct {
    u16 vis[NL], dur[NL], trust;  /* trust: parts that the host takes as durable with no flush (controls only) */
    u8 up, run[2], failed, held, ended, noted, live, voided, side, bad, badread, calm, moved, todo, mode, pad[6];  /* todo: places that a start or a file has still to treat */
} State;

static const char *words[] = {
    "bad", "side", "shared", "remove",
    "entry-after-share", "entry-not-durable", "entry-torn", "part-of-space", "entry-goes-first", "free-once-clear", "free-while-entry-fails",
    "failing-entry-is-absent", "entry-alone-is-no-share", "record-goes-past-entry", "past-failing-binding", "past-failing-erasure",
    "record-after-share", "no-flush-of-parts", "no-flush-of-removals", "flush-at-start-only", "failing-flush-crashes",
    "no-flush-after-failure", "crash-at-start", "crash-on-later-file", "start-does-not-repeat", "note-overwritten", "space-by-label",
    "side-in-noted-space", "start-does-not-finish", "cut-space-before-seeds", "space-before-seeds", "note-is-a-name", "ended-at-act",
    "failing-act-crashes", "failing-seed-is-gone", "note-removal-crashes", "bad-block", "files",
    "lower-file-crashes", "held-file-written-again", "failed-store-goes-on", "act-torn", "erasure-not-durable", 0};
enum { bad_, side_, shared_, remove_, entry_after_share, entry_not_durable, entry_torn, part_of_space, entry_goes_first, free_once_clear,
    free_while_entry_fails, failing_entry_is_absent, entry_alone_is_no_share, record_goes_past_entry, past_failing_binding, past_failing_erasure,
    record_after_share, no_flush_of_parts, no_flush_of_removals, flush_at_start_only, failing_flush_crashes,
    no_flush_after_failure, crash_at_start, crash_on_later_file, start_does_not_repeat, note_overwritten, space_by_label,
    side_in_noted_space, start_does_not_finish, cut_space_before_seeds, space_before_seeds, note_is_a_name, ended_at_act,
    failing_act_crashes, failing_seed_is_gone, note_removal_crashes, bad_block, files_,
    lower_file_crashes, held_file_written_again, failed_store_goes_on, act_torn, erasure_not_durable };
static u64 opt;
#define ON(w) (opt >> (w) & 1)

static int design, P, NB, W, kind[2], only = -1;
static State s;                       /* the state that the running act changes */
static int ch[256], lim[256], depth, given;
static int chosen, at_start, eager, watch, broke;   /* chosen: the adversary chose a fault in this act */
static jmp_buf out;
enum { STEP = 4096, TEXT = 16384 };   /* the room for the words of an act, and of a path */
static char *trace;

static void say(const char *f, ...) {
    if (!trace) return;
    size_t n = strlen(trace);
    va_list a; va_start(a, f); int more = vsnprintf(trace + n, STEP - n, f, a); va_end(a);
    if (more < 0 || (size_t)more >= STEP - n) abort();
}
static void append(char *text, const char *more) {
    if (strlen(text) + strlen(more) >= TEXT) abort();
    strcat(text, more);
}
static int choose(int n) {
    if (depth >= given) { ch[depth] = 0; given = depth + 1; }
    lim[depth] = n;
    return ch[depth++];
}
#define L(p, part) (4 * (p) + (part))
static int isblock(int l) { return l >= B0 && l < LOWER; }
static const char *name(int l) {
    static char b[4][40]; static int i;
    static const char *n[4][4] = {{"keys", "binding", "record", "entry"}, {"keys", "hash of the committee", "key hash", "list"},
        {"keys", "binding", "", "name"}, {"seeds and name", "first note", "second note", ""}};
    char *o = b[i++ & 3];
    if (l >= LOWER) return l == LOWER ? "the lower file" : "the file";
    if (isblock(l)) sprintf(o, "block %d", l - B0);
    else if (design == MAJORITY && (l & 3) == ENT && kind[l / 4] == 'G' && !ON(record_after_share)) sprintf(o, "entry and record of p%d", l / 4);
    else sprintf(o, "%s of p%d", n[design][l & 3], l / 4);
    return o;
}
/* A slot names space in five bits: present, first block, second block. A block holds the places whose secret bytes it keeps, and what it holds whole. */
static int slot(int v, int n) { return v >> (5 * n) & 31; }
static int mkslot(int a, int b) { return 1 | a << 1 | b << 3; }
static int first(int t) { return B0 + (t >> 1 & 3); }
static int second(int t) { return B0 + (t >> 3 & 3); }
static int id(int p, int n, int j) { return 1 + 4 * p + 2 * n + j; }
static int content(int p, int n, int j) { return 1 << p | id(p, n, j) << 3; }
static int marked(void) { return design == UNAIDED || design == GRAUPEL; }
static int isentry(int l) { return l < B0 && (design == GYRE ? (l & 3) == BIND || (l & 3) == REC : (l & 3) == ENT); }
static int iskey(int l) { return l < B0 && (l & 3) == KEY && design != GYRE; }
static const char *show(int l, int v, int old, int new) { return v == new ? "new" : v == old ? "old" : "mixed"; }

static void crash(void) {
    if (!chosen && (at_start || watch)) broke |= 1 << UP;  /* no fault but the bad part, at a start or on an input that came before */
    say(", and the host crashes");
    s.up = s.run[0] = s.run[1] = s.failed = s.calm = s.todo = s.mode = 0; s.trust = 0;
    longjmp(out, 1);
}
static int pick(int l, int old, int new) {  /* what a cut or failed write leaves in one layer */
    int torn = (isentry(l) && ON(entry_torn)) || (design == GYRE && l < B0 && (l & 3) == KEY && ON(act_torn));  /* entry-torn: entries, names, lists and notes are not written whole or not at all */
    int c = choose(isblock(l) || iskey(l) || torn ? 3 : 2);
    return c == 0 ? old : c == 1 ? new : isblock(l) ? (old | new) & 7 : iskey(l) ? (old | new ? CUT : 0) : TORN;
}
/* Gives 1 on success, and 0 on a failure after which the host goes on. */
static int put(int l, int v, int goes_on, const char *what) {
    int forced = s.bad == l + 1, c = forced ? (goes_on ? 1 + choose(2) : 1) : choose(goes_on ? 3 : 2);
    if (c == 0) {
        s.vis[l] = v; s.trust &= ~(1 << l);
        int late = isentry(l) && v > s.dur[l] ? ON(entry_not_durable) : l < B0 && (l & 3) == KEY && !(v & (SEED | 3)) && ON(erasure_not_durable);
        if (late && choose(2)) {  /* entry-not-durable, erasure-not-durable (of keys): the host does not wait for the disk */
            s.trust |= 1 << l; say(", with %s not yet on disk", name(l));
        } else s.dur[l] = v;
        return 1;
    }
    if (!forced || c == 2) chosen = 1, s.calm = 0;
    int ov = s.vis[l], od = s.dur[l];
    s.vis[l] = pick(l, ov, v);
    if (!forced) s.dur[l] = pick(l, od, v);  /* a bad part keeps what the disk holds */
    say(", the %s of %s %s (reads show %s bytes, the disk holds %s)", what, name(l), c == 2 || (!forced && !goes_on) ? "is cut" : "fails",
        show(l, s.vis[l], ov, v), show(l, s.dur[l], od, v));
    if (c == 2 || !goes_on) crash();
    if (ON(no_flush_after_failure)) s.trust |= 1 << l;  /* no-flush-after-failure: where the host goes on, it trusts what a later read shows */
    return 0;
}
static int removal(int l) {  /* a read shows less than the disk holds */
    return isblock(l) ? !s.vis[l] : iskey(l) ? !s.vis[l] : (s.dur[l] & ~s.vis[l] & (design == GYRE && (l & 3) == KEY ? SEED : 1 | 1 << 5 | WITHREC)) != 0;
}
static int flush(int l) {  /* 1 if what the read shows counts as durable */
    if (s.vis[l] == s.dur[l] || s.trust >> l & 1) return 1;
    if (ON(flush_at_start_only) && !eager) return 1;  /* flush-at-start-only: a part that fails at the start is not flushed when it loads later */
    if (ON(no_flush_of_removals) && removal(l)) return 1;
    if (ON(no_flush_of_parts) && !removal(l)) return 1;
    int forced = s.bad == l + 1;
    if (!forced && !choose(2)) { s.dur[l] = s.vis[l]; return 1; }
    if (!forced) chosen = 1, s.calm = 0;
    say(", the flush of %s fails", name(l));
    if (ON(failing_flush_crashes)) crash();  /* failing-flush-crashes: it counts as a write that fails */
    return 0;
}
static int load(int l) {
    if (s.bad == l + 1 && s.badread) { say(", a read of %s fails", name(l)); return FAIL; }
    if (choose(2)) { chosen = 1; s.calm = 0; say(", a read of %s fails", name(l)); return FAIL; }
    if (!flush(l)) return FAIL;
    return !isblock(l) && s.vis[l] == TORN ? FAIL : s.vis[l];
}
static int goes_on(int p) {  /* an erasure that fails at a start, or again on a later file, stops the step at this place */
    return at_start ? !ON(crash_at_start) : s.failed >> p & 1 && !ON(crash_on_later_file);
}
static int failure(int p, int on) { if (!on) crash(); s.failed |= 1 << p; return ON(past_failing_erasure); }
/* Removes the bits of mask from a small part. A part that reads as gone is only flushed. */
static int drop(int l, int mask, int on) {
    if (s.vis[l] != TORN && !(s.vis[l] & mask)) {
        if (flush(l)) return 1;
        if (!on) crash();
        return 0;
    }
    return put(l, s.vis[l] == TORN ? 0 : s.vis[l] & ~mask, on, "removal");
}
static int clear(int l, int on) { return put(l, 0, on, "clearing"); }
static int whole(int p, int n, int t) {  /* the share loads whole; FAIL if a load fails */
    for (int j = 0; j < (W == 2 && !marked() ? 2 : 1); j++) {
        int v = load(j ? second(t) : first(t));
        if (v == FAIL) return FAIL;
        if (v != content(p, n, j)) return 0;
    }
    return 1;
}
static int clear_space(int p, int n, int t, int on, int skip) {  /* mark first, share last; skip: blocks that stay */
    for (int j = W - 1; j >= 0; j--) {
        int b = j ? second(t) : first(t);
        if (skip >> b & 1) continue;
        if (j && ON(part_of_space) && s.vis[b] != content(p, n, 1)) continue;  /* part-of-space: the second block is found only while it is whole */
        if (!clear(b, on)) return 0;
    }
    return 1;
}
static int blocks(int t) { return t & 1 ? 1 << first(t) | (W == 2 ? 1 << second(t) : 0) : 0; }
/* The blocks that a write may not take, or FAIL. own: a place whose own notes do not count. */
static int reserved(int own, int for_side) {
    int r = s.side ? 1 << (B0 + s.side - 1) : 0;
    for (int l = 0; l < 4 * P; l++) {
        if (!isentry(l)) continue;
        int p = l / 4;
        if (design == GYRE && (p == own || (ON(space_by_label) && !for_side) || (ON(side_in_noted_space) && for_side))) {
            int v = s.vis[L(p, KEY)];  /* space-by-label, side-in-noted-space: only named shares are spared */
            r |= blocks(slot(v, 0));
            continue;
        }
        int v = load(l);
        if (v == FAIL) { if (ON(free_while_entry_fails)) continue; return FAIL; }
        for (int n = 0; n < 2; n++) {
            int t = slot(v, n);
            if (!(t & 1)) continue;
            int m = blocks(t);
            if (ON(part_of_space) && W == 2 && !s.vis[second(t)]) m &= ~(1 << second(t));
            for (int b = B0; b < B0 + NB; b++)  /* free-once-clear: space is free as soon as it reads clear */
                if (ON(free_once_clear) && !s.vis[b] && s.held >> p & 1) m &= ~(1 << b);
            r |= m;
        }
    }
    for (int p = 0; p < P && ON(entry_after_share); p++)
        for (int b = B0; b < B0 + NB; b++) if (s.vis[b] >> 3) r |= 1 << b;
    return r;
}
static int take_block(int r) {
    int free[4], n = 0;
    for (int b = B0; b < B0 + NB; b++) if (!(r >> b & 1)) free[n++] = b;
    if (!n) longjmp(out, 1);
    return free[n > 1 ? choose(n) : 0];
}
static int take_space(int r) {
    int a = take_block(r), b = W == 2 ? take_block(r | 1 << a) : a;
    say(W == 2 ? ", in blocks %d and %d" : ", in block %d", a - B0, b - B0);
    return mkslot(a - B0, b - B0);
}
static void write_share(int p, int n, int t) {
    s.noted |= 1 << p;
    put(first(t), content(p, n, 0), 0, "write");
    if (W == 2 && !marked()) put(second(t), content(p, n, 1), 0, "write");
}
#define REFUSE longjmp(out, 1)
static int recloc(int p) { return design == MAJORITY && kind[p] == 'G' && !ON(record_after_share) ? L(p, ENT) : L(p, REC); }
static int recbit(int p) { return recloc(p) == L(p, ENT) ? WITHREC : 1; }
/* The test for a share: 0 only on a read that succeeds and shows no entry. */
static int stands(int p) {
    int v = load(L(p, ENT));
    if (v == FAIL) return !ON(failing_entry_is_absent);
    int any = 0;
    for (int n = 0; n < 2; n++)
        if (slot(v, n) & 1) any |= ON(entry_alone_is_no_share) ? whole(p, n, slot(v, n)) != 0 : 1;
    return any;
}

/* Majority Moulin, unaided Moulin and Graupel */
static int barred(int p) { return s.held >> p & 1 && kind[p] == 'R'; }  /* a key generation has no key yet, so no file bars it */
static void approve(int p) {
    say("p%d begins a run", p);
    if (barred(p) || load(L(p, KEY)) != WHOLE) REFUSE;
    int b = load(L(p, BIND));
    if (b == FAIL) REFUSE;
    if (design == UNAIDED) {
        if (kind[p] == 'G' ? stands(p) : load(L(p, ENT)) == FAIL) REFUSE;
        if (kind[p] == 'R') { int h = load(L(p, REC)); if (h == FAIL) REFUSE; if (!h) put(L(p, REC), 1, 0, "write"); }
        if (!b) put(L(p, BIND), 1, 0, "write");
    } else if (design == MAJORITY) {
        if (stands(p)) REFUSE;
        int r = load(recloc(p));
        if (r == FAIL || (kind[p] == 'G' && r & recbit(p))) REFUSE;
        if (!b) put(L(p, BIND), 1, 0, "write");
        if (kind[p] == 'R' && !r) put(L(p, REC), 1, 0, "write");
    } else if (stands(p)) REFUSE;
    if (kind[p] == 'R') s.noted |= 1 << p;
    s.run[p] = 1;
}
static void store(int p) {
    say("p%d stores", p);
    s.run[p] = 0;
    if (barred(p)) REFUSE;
    if (load(L(p, KEY)) != WHOLE) REFUSE;
    int several = design == UNAIDED && kind[p] == 'R', v = load(L(p, ENT)), n = 0;
    if (v == FAIL && (several || !ON(failing_entry_is_absent))) REFUSE;
    if (v == FAIL) v = 0;
    if (several) { n = slot(v, 0) & 1; if (slot(v, n) & 1) REFUSE; }
    else if (slot(v, 0) & 1 && !(ON(entry_alone_is_no_share) && !whole(p, 0, slot(v, 0)))) REFUSE;
    int r = reserved(-1, 0);
    if (r == FAIL) REFUSE;
    if (kind[p] == 'G' && design != MAJORITY && !ON(record_after_share)) {  /* the key goes into the note first */
        int l = L(p, design == UNAIDED ? REC : BIND), h = load(l);
        if (h == FAIL) REFUSE;
        if (h != (design == UNAIDED ? 1 : 3)) put(l, design == UNAIDED ? 1 : 3, 0, "write");
    }
    int t = take_space(r), e = (v & ~(31 << 5 * n)) | t << 5 * n | (recloc(p) == L(p, ENT) ? WITHREC : 0);
    if (!ON(entry_after_share)) put(L(p, ENT), e, 0, "write");
    write_share(p, n, t);
    if (ON(entry_after_share)) put(L(p, ENT), e, 0, "write");
    if (kind[p] == 'G' && ON(record_after_share)) put(L(p, design == GRAUPEL ? BIND : REC), design == GRAUPEL ? 3 : 1, 0, "write");
    s.live |= 1 << (2 * p + n); s.voided &= ~(1 << p);
    if (design == UNAIDED && W == 2) s.run[p] = 2 + n;
}
static void mark(int p) {
    int n = design == UNAIDED ? s.run[p] - 2 : 0;
    say("p%d writes the mark", p);
    if (design == UNAIDED) s.run[p] = 0;
    int v = load(L(p, ENT));
    if (v == FAIL || !(slot(v, n) & 1) || whole(p, n, slot(v, n)) != 1) REFUSE;
    put(second(slot(v, n)), content(p, n, 1), 0, "write");
}
static void serve(int p) {  /* tags or an acknowledgement leave again, from a share that loads whole */
    say("p%d sends again", p);
    int v = load(L(p, design == GYRE ? KEY : ENT));
    if (v == FAIL || !(slot(v, 0) & 1) || (s.held | s.voided) >> p & 1) REFUSE;
    int n = design == GYRE && v & SLOT1;
    if (whole(p, !!n, slot(v, 0)) != 1 || (design != GYRE && (load(L(p, KEY)) != WHOLE || load(L(p, BIND)) == FAIL))) REFUSE;
    s.live |= 1 << (2 * p + !!n);
}
static int erase_names(int p, int v, int on) {
    for (int n = 0; n < 2; n++) {
        int t = slot(v, n);
        if (!(t & 1)) continue;
        if (ON(entry_goes_first) && !drop(L(p, ENT), 31 << 5 * n, on) && !failure(p, on)) return 0;
        if (!clear_space(p, n, t, on, 0) && !failure(p, on)) return 0;
        if (!ON(entry_goes_first) && !drop(L(p, ENT), 31 << 5 * n, on) && !failure(p, on)) return 0;
    }
    return 1;
}
static void retire(int p) {
    int on = goes_on(p), found, lost = 0, v = FAIL;
    s.run[p] = 0;
    if (design == MAJORITY) { int r = load(recloc(p)); lost = r == FAIL; found = !lost && r & recbit(p); }
    else if (design == GRAUPEL) { int b = load(L(p, BIND)); lost = b == FAIL; found = b == 3; }
    else { int h = load(L(p, REC)), b = load(L(p, BIND)); lost = h == FAIL || b == FAIL; found = h == 1 && b == 1; }
    if (!found || design == UNAIDED) {
        v = load(L(p, ENT));
        if (v == FAIL && design == UNAIDED && ON(failing_entry_is_absent)) v = 0;
        if (v == FAIL && (design == UNAIDED || !found)) return;  /* passed over */
        for (int n = 0; n < 2 && !found; n++)
            if (slot(v, n) & 1) { int w = whole(p, n, slot(v, n)); lost |= w == FAIL; found = w == 1; }
    }
    if (!found) { if (!lost && s.noted >> p & 1) s.ended |= 1 << p; return; }
    int bound = 1;
    if (design == MAJORITY) { bound = load(L(p, BIND)); if (bound == FAIL && !ON(past_failing_binding)) return; }
    if (bound == 1 && !drop(L(p, KEY), 3, on) && !failure(p, on)) return;
    if (design != UNAIDED) v = load(L(p, ENT));
    if (v == FAIL) {
        if (ON(record_goes_past_entry)) v = 0;  /* record-goes-past-entry: the step does not stop at an entry or name that fails */
        else if (design == GRAUPEL) { failure(p, on); return; }
        else return;
    }
    if (!erase_names(p, v, on)) return;
    if (design != GRAUPEL && !drop(recloc(p), recbit(p), on) && !failure(p, on)) return;
    if (design == UNAIDED && !drop(L(p, BIND), 1, on) && !failure(p, on)) return;
    s.ended |= 1 << p;
}
static void drop_lower(void) {  /* a lower file goes once a higher one is held; where this fails, the host goes on */
    if (ON(files_) && s.held) drop(LOWER, 1, !ON(lower_file_crashes));
}
static void take_file(int m) {
    say(m == 3 ? "a file above p0 and p1 comes" : "a file above p%d comes", m >> 1);
    watch = s.calm && !(m & ~s.held);
    if (m & ~s.held) s.calm = 0;
    if (ON(files_) && (m & ~s.held || ON(held_file_written_again))) put(FILES, 0, 0, "write");
    s.held |= m;
    drop_lower(); s.run[0] *= !(m & 1); s.run[1] *= !(m & 2);
    s.todo = m; s.mode = watch << 2 | chosen << 1;
}
static void give_up(int p) {
    say("p%d is given up", p);
    s.run[p] = 0;
    if (design == MAJORITY && load(L(p, BIND)) == FAIL) REFUSE;
    if (stands(p)) REFUSE;
    drop(L(p, KEY), 3, 0);
    if (design == MAJORITY && (recloc(p) != L(p, ENT) || s.vis[L(p, ENT)] != TORN)) drop(recloc(p), recbit(p), 0);
    s.ended |= 1 << p;
}
static void remove_record(int p) {
    say("the record of p%d is removed", p);
    int v = load(L(p, ENT));
    if (v == FAIL) REFUSE;
    s.run[p] = 0; s.voided |= 1 << p; s.live &= ~(3 << 2 * p);
    erase_names(p, v, 0);
}

/* Gyre */
static void gyre_store(int p) {
    say("p%d stores", p);
    int v = load(L(p, KEY));
    if (v == FAIL || !(v & SEED) || slot(v, 0) & 1) REFUSE;
    int n = 0;
    if (!ON(note_overwritten))  /* a note is written beside earlier ones, also beside one that fails */
        while (n < 2 && load(L(p, BIND + n)) != 0) n++;
    if (n == 2) REFUSE;
    int r = reserved(p, 0);
    if (r == FAIL) REFUSE;
    int t = take_space(r);
    if (!ON(entry_after_share)) put(L(p, BIND + n), t, 0, "write");
    write_share(p, n, t);
    if (ON(entry_after_share)) put(L(p, BIND + n), t, 0, "write");
    if (!put(L(p, KEY), SEED | t | (n ? SLOT1 : 0), ON(failed_store_goes_on), "write")) { s.trust |= 1 << L(p, KEY); return; }
    s.live |= 1 << (2 * p + n);
}
static int gyre_on(void) { return !(at_start ? ON(crash_at_start) : ON(crash_on_later_file)); }
static int gyre_finish(int p, int *t, int done) {  /* clears noted space but that in done, then removes the notes */
    int on = gyre_on(), gone = on && !ON(note_removal_crashes);
    for (int n = 0; n < 2; n++) {
        if (!(t[n] & 1)) continue;
        if (ON(entry_goes_first) && !drop(L(p, BIND + n), 31, gone)) return 0;
        if (!clear_space(p, n, t[n], on, done) && !ON(past_failing_erasure)) return 0;
        done |= blocks(t[n]);
    }
    for (int n = 0; n < 2; n++) if (t[n] & 1 && !drop(L(p, BIND + n), 31, gone)) return 0;
    return 1;
}
static int gyre_notes(int p, int *t) {
    for (int n = 0; n < 2; n++) {
        t[n] = load(L(p, BIND + n));
        if (t[n] == FAIL) { if (!ON(record_goes_past_entry)) return 0; t[n] = 0; }
    }
    return 1;
}
static void gyre_erase(int p, int proof) {
    int v = load(L(p, KEY)), t[2], on = gyre_on(), done = 0;
    if (v == FAIL || !(v & SEED)) return;
    int named = slot(v, 0) & 1, share = blocks(slot(v, 0));
    if (named && (!proof || whole(p, !!(v & SLOT1), slot(v, 0)) != 1)) return;
    if (!proof && ON(note_is_a_name) && (!gyre_notes(p, t) || (t[0] | t[1]) & 1)) return;
    if (ON(space_before_seeds) || ON(cut_space_before_seeds)) {  /* all noted space is cleared before the act, or all but that of the share */
        if (!gyre_notes(p, t)) return;
        if (ON(space_before_seeds)) share = 0;
        for (int n = 0; n < 2; n++)
            if (t[n] & 1) { if (!clear_space(p, n, t[n], on, share | done)) return; done |= blocks(t[n]) & ~share; }
    }
    if (!put(L(p, KEY), proof ? PROOF : 0, on && !ON(failing_act_crashes), "erasure")) return;
    if (ON(ended_at_act)) s.ended |= 1 << p;
    if (gyre_notes(p, t) && gyre_finish(p, t, done)) s.ended |= 1 << p;
}
static void gyre_proof(int p) {
    int m = ON(shared_) ? 3 : 1 << p, calm = !s.bad && s.calm;
    say("a proof of a move from p%d comes", p);
    watch = s.calm > 1 && !(m & ~s.moved);
    s.moved |= m; s.held |= m;
    s.todo = m; s.mode = watch << 2 | calm << 3;
}
static void gyre_give_up(int p) {
    int nameless = !(slot(s.vis[L(p, KEY)], 0) & 1), calm = !s.bad && s.calm;
    say("p%d is given up", p);
    gyre_erase(p, 0);
    if (!chosen && calm && nameless && !(s.ended >> p & 1)) broke |= 1 << ENDS;
}
static void gyre_start(int p) {  /* 0 and 1: notes whose seed is gone; 2 and 3: stored proofs */
    int v = load(L(p & 1, KEY)), t[2];
    if (p > 1) { if (v != FAIL && v & PROOF) gyre_erase(3 - p, 1); return; }
    if (v == FAIL && ON(failing_seed_is_gone)) v = 0;
    if (v == FAIL || v & SEED) return;
    if (ON(start_does_not_finish)) s.ended |= 1 << p;
    else if (gyre_notes(p, t) && gyre_finish(p, t, 0)) s.ended |= 1 << p;
}

static void end_of_step(void) {
    if (s.todo) { s.mode |= chosen << 1; return; }
    if (at_start) {
        if (!chosen && !s.bad && design != GYRE && s.held & s.noted & ~s.ended) broke |= 1 << ENDS;
        s.calm = !chosen;
    }
    s.mode = 0;
}
static void start(void) {
    say("the host starts");
    at_start = 1; s.up = 1; s.mode = 1;
    eager = ON(flush_at_start_only) || ON(failing_flush_crashes);  /* else a flush waits for the first load, which covers an earlier one */
    for (int l = 0; l < NL && eager; l++) if (s.vis[l] != s.dur[l]) load(l);
    eager = 0;
    drop_lower();
    s.todo = design == GYRE ? (P == 1 ? 1 : ON(shared_) ? 15 : 3) : ON(start_does_not_repeat) ? 0 : s.held;
    end_of_step();
}
static void go_on(void) {  /* the next place of a start or of a step on a file or proof; no other act comes between */
    int p = __builtin_ctz(s.todo);
    at_start = s.mode & 1; chosen = s.mode >> 1 & 1; watch = s.mode >> 2 & 1;
    s.todo &= s.todo - 1;
    say("it treats p%d", p > 1 ? 3 - p : p);
    if (design != GYRE) retire(p);
    else if (at_start) gyre_start(p);
    else {
        gyre_erase(p, 1);
        if (!chosen && s.mode >> 3 & 1 && !(s.ended >> p & 1)) broke |= 1 << ENDS;
    }
    end_of_step();
}
static void write_side(void) {
    say("the host writes another part");
    int r = reserved(-1, 1);
    if (r == FAIL) REFUSE;
    int b = take_block(r);
    say(", in block %d", b - B0);
    s.vis[b] = s.dur[b] = SIDE << 3; s.side = b - B0 + 1;
}

/* Acts: 0 start, 1 crash, 2 power cut, 3 side, 4 to 6 files, 8 + 8p + k acts of a place, 7 the next place, 32 + 2l + r a part goes bad, 60 + l the disk takes what reads show. */
enum { NACT = 60 + NL };
static int enabled(int a) {
    if (a >= 60) return s.vis[a - 60] != s.dur[a - 60] && s.bad != a - 59;
    if (a == 7 || (s.todo && a != 1)) return a == 7 && s.todo;
    if (a >= 32) { int l = (a - 32) / 2; return !s.bad && (isblock(l) ? (ON(bad_) || ON(bad_block)) && l < B0 + NB : ON(bad_) && (l < 4 * P || (l >= LOWER && ON(files_)))); }
    if (a == 0) return !s.up;
    if (a == 2) return !s.up && memcmp(s.vis, s.dur, sizeof s.vis);
    if (!s.up) return 0;
    if (a == 1) return 1;
    if (a == 3) return ON(side_) && !s.side;
    if (a < 8) return design != GYRE && a < 7 && (P == 2 || a == 4);
    int p = (a - 8) / 8, k = a & 7;
    if (p >= P) return 0;
    if (design == GYRE) return k <= 3;
    return k == 0 ? !s.run[p] : k == 1 ? s.run[p] == 1 : k == 2 ? 1 : k == 3 ? design == GRAUPEL
         : k == 4 ? W == 2 && (design == GRAUPEL || (design == UNAIDED && s.run[p] >= 2)) : k == 5 && design == GRAUPEL && ON(remove_);
}
static void act(int a) {
    depth = chosen = at_start = eager = watch = broke = 0;
    if (setjmp(out)) return;
    int p = (a - 8) / 8, k = a & 7;
    if (a >= 60) { s.dur[a - 60] = s.vis[a - 60]; say("the disk takes %s", name(a - 60)); }
    else if (a == 7) go_on();
    else if (a >= 32) { s.bad = (a - 32) / 2 + 1; s.badread = a & 1; s.calm = 0; say("the disk goes bad under %s, for %s", name(s.bad - 1), a & 1 ? "reads and writes" : "writes"); }
    else if (a == 0) start();
    else if (a == 1) { chosen = 1; say("the process ends"); char *t = trace; trace = 0; if (!setjmp(out)) crash(); trace = t; }
    else if (a == 2) { memcpy(s.vis, s.dur, sizeof s.vis); say("the power is cut"); }
    else if (a == 3) { s.calm = 0; write_side(); }
    else if (a < 8) take_file(a - 3);
    else if (design == GYRE) {
        if (k == 0) { s.calm = 0; gyre_store(p); }
        else if (k == 1) {  /* a proof that came since the start with no fault, and comes again */
            int again = s.calm == 1 && !((ON(shared_) ? 3 : 1 << p) & ~s.moved);
            if (again) s.calm = 2;
            gyre_proof(p);
        }
        else if (k == 2) gyre_give_up(p), s.calm = 0;
        else serve(p);
    } else {
        if (k != 3) s.calm = 0;
        (k == 0 ? approve : k == 1 ? store : k == 2 ? give_up : k == 3 ? serve : k == 4 ? mark : remove_record)(p);
    }
}
static int check(void) {
    int b = broke;
    for (int layer = 0; layer < 2; layer++) {
        u16 *d = layer ? s.dur : s.vis;
        if (s.side && d[B0 + s.side - 1] != SIDE << 3) b |= 1 << KEPT;
        for (int p = 0; p < P; p++) {
            if (s.ended >> p & 1) {
                if (s.run[p] || (design == GYRE ? d[L(p, KEY)] & SEED : d[L(p, KEY)])) b |= 1 << GONE;
                for (int l = B0; l < B0 + NB; l++) if (d[l] >> p & 1) b |= 1 << GONE;
            }
            for (int n = 0; n < 2; n++) {
                if (!(s.live >> (2 * p + n) & 1) || (s.held | s.voided) >> p & 1) continue;
                int v = d[L(p, design == GYRE ? KEY : ENT)], t = slot(v, design == GYRE ? 0 : n);
                int ok = v != TORN && t & 1 && d[first(t)] == content(p, n, 0) && (W == 1 || marked() || d[second(t)] == content(p, n, 1));
                if (design == GYRE) ok = ok && v & SEED;
                else ok = ok && d[L(p, KEY)] == WHOLE && d[L(p, BIND)] && (design != UNAIDED || kind[p] == 'G' || d[L(p, REC)]);
                if (!ok) b |= 1 << KEPT;
            }
        }
    }
    return b;
}

/* Blocks are alike, so a state is kept under the least of its renamings. */
static int perms[25][4], nperm;
static int renamed(int v, const int *q, int n) {
    for (int i = 0; i < n; i++) {
        int t = slot(v, i);
        if (t & 1) v = (v & ~(31 << 5 * i)) | mkslot(q[t >> 1 & 3], q[t >> 3 & 3]) << 5 * i;
    }
    return v;
}
static State least(const State *x) {
    State best = *x;
    for (int k = 1; k < nperm; k++) {
        State y = *x; const int *q = perms[k];
        y.trust &= ~(15 << B0);
        for (int b = 0; b < NB; b++) {
            y.vis[B0 + q[b]] = x->vis[B0 + b]; y.dur[B0 + q[b]] = x->dur[B0 + b];
            y.trust |= (x->trust >> (B0 + b) & 1) << (B0 + q[b]);
        }
        for (int l = 0; l < 4 * P; l++) {
            int n = design == GYRE ? (l & 3) != ENT : (l & 3) == ENT ? 2 : 0;
            y.vis[l] = renamed(x->vis[l], q, n); y.dur[l] = renamed(x->dur[l], q, n);
        }
        if (x->side) y.side = q[x->side - 1] + 1;
        if (x->bad > B0 && x->bad <= LOWER) y.bad = B0 + q[x->bad - 1 - B0] + 1;
        if (memcmp(&y, &best, sizeof y) < 0) best = y;
    }
    return best;
}
static State *pool; static u32 *parent, *table, count, room, size;
static int find(const State *x, int add) {
    u64 h = 1469598103934665603ull; const u64 *w = (const u64 *)x;
    for (unsigned i = 0; i < sizeof *x / 8; i++) { h = (h ^ w[i]) * 0x9E3779B97F4A7C15ull; h ^= h >> 29; }
    for (u32 i = h & (size - 1);; i = (i + 1) & (size - 1)) {
        if (!table[i]) { if (add) table[i] = add; return 0; }
        if (!memcmp(&pool[table[i] - 1], x, sizeof *x)) return 1;
    }
}
static int next(void) {  /* the next list of choices */
    given = depth;
    while (given && ch[given - 1] + 1 >= lim[given - 1]) given--;
    if (!given) return 0;
    ch[given - 1]++;
    return 1;
}
static State real;
/* Adds to text an act from the state real that leads to goal up to renaming, or that breaks the claim c. */
static void replay(const State *goal, int c, char *text) {
    for (int a = 0; a < NACT; a++) {
        s = real;
        if (!enabled(a)) continue;
        given = 0;
        do {
            char step[STEP] = ""; trace = step; s = real; act(a); trace = 0;
            State t = least(&s);
            if (goal ? !memcmp(&t, goal, sizeof t) : check() >> c & 1) { append(text, step); real = s; return; }
        } while (next());
    }
}
static void path(u32 i, char *text) {
    if (!i) { real = pool[0]; return; }
    path(parent[i], text);
    replay(&pool[i], 0, text);
    append(text, "; ");
}
int main(int argc, char **argv) {
    if (argc < 5 || strlen(argv[2]) - 1 > 1 || atoi(argv[3]) < 0 || atoi(argv[3]) > 4 || atoi(argv[4]) < 1 || atoi(argv[4]) > 2)
        return fprintf(stderr, "use: search DESIGN PLACES(1-2) BLOCKS(0-4) WIDTH(1-2) [word ...]\n"), 2;
    design = argv[1][0] == 'm' ? MAJORITY : argv[1][0] == 'u' ? UNAIDED : argv[1][1] == 'r' ? GRAUPEL : GYRE;
    P = strlen(argv[2]); kind[0] = argv[2][0]; kind[1] = argv[2][1]; NB = atoi(argv[3]); W = atoi(argv[4]);
    for (int i = 5; i < argc; i++) {
        int w = 0, c = 0;
        if (!strncmp(argv[i], "only:", 5)) { while (c < NCLAIM && strcmp(claims[c], argv[i] + 5)) c++; if (c == NCLAIM) return fprintf(stderr, "unknown claim %s\n", argv[i] + 5), 2; only = c; continue; }
        while (words[w] && strcmp(words[w], argv[i])) w++;
        if (!words[w]) return printf("unknown word %s\n", argv[i]), 1;
        opt |= 1ull << w;
    }
    for (int k = 0; k < 256; k++) {
        int used = 0;
        for (int b = 0; b < NB; b++) used |= 1 << (perms[nperm][b] = k >> 2 * (NB - 1 - b) & 3);
        nperm += k < 1 << 2 * NB && used == (1 << NB) - 1;
    }
    room = 1 << 23; size = 1 << 24;
    pool = malloc((size_t)room * sizeof *pool); parent = malloc((size_t)room * 4); table = calloc(size, 4);
    if (!pool || !parent || !table) return fprintf(stderr, "out of memory\n"), 2;
    memset(&s, 0, sizeof s); s.up = 1;
    for (int p = 0; p < P; p++) {  /* keys are drawn, and Graupel's binding is written with them */
        s.vis[L(p, KEY)] = s.dur[L(p, KEY)] = design == GYRE ? SEED : WHOLE;
        if (design == GRAUPEL) { s.vis[L(p, BIND)] = s.dur[L(p, BIND)] = kind[p] == 'R' ? 3 : 1; s.noted |= (kind[p] == 'R') << p; }
    }
    s.vis[LOWER] = s.dur[LOWER] = ON(files_);
    pool[0] = s; count = 1; find(&s, 1);
    static char found[NCLAIM][TEXT]; int seen = 0; u32 at[NCLAIM];
    for (u32 i = 0; i < count && !(only >= 0 && seen >> only & 1); i++)
        for (int a = 0; a < NACT; a++) {
            s = pool[i];
            if (!enabled(a)) continue;
            given = 0;
            do {
                s = pool[i]; act(a);
                int b = check() & ~seen;
                for (int c = 0; c < NCLAIM; c++) if (b >> c & 1) at[c] = i;
                seen |= b;
                s = least(&s);
                if (!find(&s, count + 1)) {
                    if (count == room) return printf("too many states\n"), 1;
                    pool[count] = s; parent[count++] = i;
                }
            } while (next());
        }
    for (int c = 0; c < NCLAIM; c++) if (only < 0 || c == only) printf("%s %s, ", claims[c], seen >> c & 1 ? "broken" : "kept");
    printf("%u states\n", count);
    for (int c = 0; c < NCLAIM; c++)
        if (seen >> c & 1 && (only < 0 || c == only)) { path(at[c], found[c]); replay(0, c, found[c]); printf("    %s: %s.\n", claims[c], found[c]); }
}
