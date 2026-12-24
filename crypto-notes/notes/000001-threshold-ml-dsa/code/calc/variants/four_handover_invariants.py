"""All courses of a small model of Tables D and E of proofs/stateless-four.md, against the invariants of proofs/stateless-one-key.md.

Run:  python3 four_handover_invariants.py   (about thirty core-minutes, on four workers)

Holders: J cheats from the start, h is honest and takes each message as a move of its own, B stands for two honest holders and N for a new honest machine, whose exchanges are single moves.
Links and signatures are ideal, and there are no slips, wrong links or words that retire a key. In two walks each read of the dealer's store may fail, an imported key and the key of the links may tear for good, the process may stop between any two writes, where a cut write lands at once or never, and the host may make and load one backup. The third has reads of h and no fault at the dealer.
The part and a drawn key are written after the record at a deal and erased before the void is written, and a live dealing with no part counts as one whose part fails.
With no digest on it, a torn key of the links passes each read, and its first use gives it to J, who then sends words to erase.
Sets of dealings are bit masks. A state is (disk, note, backup, running, holders, log, carried words).
A control drops one rule and prints the moves up to the state that breaks the statement, or from which the next move breaks it. "cut" marks a step that a stop of the process ends.
"""
import sys
from collections import deque, namedtuple
from itertools import combinations
from multiprocessing import Pool

LISTS = dict(A="JhB", C="NhB", E="JNB")
size = lambda who: sum(2 if x == "B" else 1 for x in who)
Rec = namedtuple("Rec", "deals list given stop out")              # deals: (list, void, matches, reports of erasure)
Disk = namedtuple("Disk", "rec key link parts mark")              # key: "w" whole, "t" torn for good, or None; link: True, "t" or False
Held = namedtuple("Held", "h B N bar flight said word gone read")  # files of h, B and N; for h: bars, bytes under an open handing, reports, words, reports of erasure
Log = namedtuple("Log", "lists void four shown barred thief")  # what has ever happened, for the tests alone
State = namedtuple("State", "disk note copy up held log owed")
subsets = lambda xs: [set(c) for k in range(len(xs) + 1) for c in combinations(xs, k)]
live = lambda R: next((i for i, x in enumerate(R.deals) if not x[1]), None)
four = lambda R, i: i is not None and R.deals[i][2] == set(LISTS[R.deals[i][0]])
put = lambda R, i, at, v: R._replace(deals=tuple(x[:at] + (v,) + x[at + 1:] if j == i else x for j, x in enumerate(R.deals)))


class Broken(Exception):
    pass


class Act:
    """One step of the dealer: the reads in bad fail, and each write gives a state at which the process may stop."""

    def __init__(a, M, s, bad, start=False):
        a.M, a.s, a.bad, a.trail, a.keeps, a.left = M, s, bad, [], M.keeps, False
        a.mark = s.disk.mark if "mark" not in bad else None
        if start and a.mark is not None:
            a.erase(True)
        a.whole = "rec" not in bad
        failed = bool(bad & {"rec", "note"})
        if failed or start and s.note:      # the last row of Table E
            a.keeps("note at a failed read") and a.write(note=True)
            if a.sort() == "draw" and a.mark is None:
                a.disk(key=None, link=False, parts=0), a.write(copy=None)
        a.old = failed or s.note
        a.R = a.s.disk.rec

    def sort(a): return "import" if "kind" in a.bad and a.keeps("torn kind") else "draw" if "kind" in a.bad else a.M.kind
    def disk(a, **new): a.write(disk=a.s.disk._replace(**new))
    def rec(a, R): a.R = R; a.disk(rec=R)
    def passes(a): return a.M.kind == "draw" or a.s.disk.key == "w" and "key" not in a.bad

    def links(a, use=True):
        """The read of the key of the links."""
        if a.s.disk.link == "t" and not a.keeps("digest on the key of the links"):
            use and a.write(log=a.s.log._replace(thief=True))
            return True
        return a.s.disk.link is True and "link" not in a.bad

    def write(a, **new):
        s = a.s._replace(**new)
        R, L = s.disk.rec, s.log
        if R.deals != a.s.disk.rec.deals:
            bits = lambda test: sum(1 << i for i in range(len(R.deals)) if test(i))
            s = s._replace(log=L._replace(void=L.void | bits(lambda i: R.deals[i][1]), four=L.four | bits(lambda i: four(R, i)), lists=max(L.lists, tuple(x[0] for x in R.deals), key=len)))
        if s != a.s:
            a.s = s
            a.trail.append(s)

    def erase(a, key, spare=False):
        a.disk(key=None if key else a.s.disk.key, link=False, parts=0)
        a.s.copy and a.write(copy=a.s.copy._replace(key=a.s.copy.key if spare else None, link=False, parts=0))

    def unmark(a):
        a.disk(mark=None)
        a.s.copy and a.keeps("string goes with backups") and a.write(copy=a.s.copy._replace(mark=None))

    def void(a, i, shown=False):
        """False if the dealer stops."""
        if (a.mark is not None or four(a.R, i)) and a.keeps("no void under a mark or four matches"):
            return True
        if not a.passes():
            a.rec(a.R._replace(stop=a.keeps("stop stored"), given=a.R.given or shown and a.keeps("given up at a stop")))
            return False
        a.disk(parts=a.s.disk.parts & ~(1 << i), key=a.s.disk.key if a.M.kind == "import" else None)      # the part goes first, and its copies go at an erasure
        a.rec(put(a.R, i, 1, True)._replace(given=a.R.given or shown and a.M.kind == "import"))
        return True

    def lacks(a, i): return "part" in a.bad or not a.s.disk.parts >> i & 1 and a.keeps("absent part")

    def part(a, i):
        if a.lacks(i):
            return a.void(i) and False
        return a.s.disk.parts >> i & 1

    def drop(a, kd, key, shown, lifting=False):
        """The word to drop. False if it meets a stop."""
        if a.old:
            m = a.mark
            if shown and m is not None and (a.sort() == "import" or kd == m or key and key in LISTS[a.s.log.lists[m]]):
                a.erase(True), a.unmark()
            elif shown and m is None and a.keeps("word with no mark"):
                a.unmark()
            return True
        at = live(a.R)
        hit = at is not None and (at == kd or key and key in LISTS[a.R.deals[at][0]] and a.keeps("drop by link"))
        if shown and at is not None and (a.mark is not None or four(a.R, at)) and (hit or a.M.kind == "import"):
            a.rec(a.R._replace(given=True)), a.erase(a.M.kind == "draw" or a.mark is not None), a.unmark()
            return True
        if a.R.stop and not lifting:
            shown and a.keeps("word at a stop") and a.rec(a.R._replace(given=True))
            return False
        if hit and not a.void(at, shown):
            return False
        if shown and a.M.kind == "import" and a.keeps("given up on a void"):
            a.rec(a.R._replace(given=True))
        if key and a.R.list and key in LISTS[a.R.list] and a.keeps("list goes"):
            a.rec(a.R._replace(list=None))
        return True

    def ready(a):
        new = set(LISTS[a.R.list])
        for L, void, _, gone in a.R.deals:
            left = set(LISTS[L]) - gone
            if size(left) > 1 and a.keeps("three reports") or left & new and set(LISTS[L]) != new and a.keeps("all that stay"):
                return False
        return True


class Model:
    def __init__(M, kind, cap, lists, words, backups, reads, drop=(), only=None):
        M.kind, M.cap, M.lists, M.words, M.backups, M.reads, M.drop, M.only = kind, cap, lists, words, backups, reads, set(drop), only

    def broken(M, name):
        if M.only in (None, name):
            raise Broken(name)

    def keeps(M, rule): return rule not in M.drop
    def first(M): return State(Disk(Rec((), None, False, False, frozenset()), "w" if M.kind == "import" else None, True, 0, None), False, None, True, Held(0, 0, 0, 0, 0, 0, 0, 0, None), Log((), 0, 0, 0, False, False), ())
    def good(M, s, i): return [x for x in LISTS[s.log.lists[i]] if x != "J" and not (x == "h" and s.held.read)]
    def stored(M, s, i): return all(getattr(s.held, x) >> i & 1 for x in M.good(s, i)) and not s.held.word >> i & 1
    def gone(M, s): return not any(D and (D.key or D.link or D.parts) for D in (s.disk, s.copy))      # the dealer is erased
    def safe(M, s): return s.disk.key == "w" or s.copy and s.copy.key == "w" or any(s.log.four >> i & 1 and M.stored(s, i) for i in range(len(s.log.lists)))

    def test(M, s):
        L, marks = s.log, [D.mark for D in (s.disk, s.copy) if D and D.mark is not None]
        for name, ok in (("H1", len(L.lists) <= M.cap and not L.four & L.void and L.four in (0, 1 << len(L.lists) - 1 if L.lists else 0) and all(L.four >> m & 1 for m in marks)),
                         ("H5", all(M.stored(s, i) for i in range(len(L.lists)) if L.four >> i & 1)), ("H6", M.kind == "draw" or M.safe(s)), ("H7a", not any(L.shown >> m & 1 for m in marks))):
            ok or M.broken(name)

    def fails(M, s, reads):
        """The sets of failed reads that differ in their effect."""
        D = s.disk
        reads = [r for r in reads if not (M.reads or r == "mark" and D.mark is None or r == "key" and D.key != "w" or r == "part" and not D.parts or r == "link" and D.link is not True)]
        return [b for b in subsets(reads) if not ({"rec", "note"} <= b or "kind" in b and not (s.note or b & {"rec", "note"}))]

    def short(M, s):
        """Drops what no later step or test reads."""
        if M.drop & {"note at a load", "no mark under the note", "deal reads the key of the links", "digest on the key of the links"}:
            return s
        bare = lambda R: tuple((x[0], x[1], frozenset() if x[1] else x[2], frozenset()) for x in R.deals)
        cut = lambda D: D and D._replace(parts=D.parts and 1, rec=Rec(bare(D.rec) if four(D.rec, live(D.rec)) else (), None, D.rec.given, False, frozenset()))
        H, F, V, R = s.held, s.log.four, ~s.log.void | s.log.four, s.disk.rec
        s = s._replace(copy=cut(s.copy))      # the record of a backup is read under the note alone
        if s.note or not s.disk.link:      # no dealing gets a match, so only the files of one with four matches count
            return s._replace(disk=cut(s.disk), owed=(), held=Held(H.h & F, H.B & F, H.N & F, 0, 0, 0, H.word & F, 0, H.read))
        last = not M.reads and (len(R.deals) == M.cap or R.given)      # no dealing follows
        s = s._replace(disk=s.disk._replace(rec=R._replace(list=None, deals=bare(R)) if last else R._replace(deals=tuple(y[:3] + x[3:] for x, y in zip(R.deals, bare(R))))))
        if last or M.kind == "draw":
            return s._replace(held=Held(H.h & V, H.B & V, H.N & V, H.bar & V, H.flight & V, H.said & V, H.word & (V | ~H.bar), 0, H.read))
        if len(R.deals) == M.cap:      # only the count-out and the read of h still look at void dealings
            R, H = s.disk.rec, H._replace(B=H.B & V, N=H.N & V)
            s = s._replace(disk=s.disk._replace(rec=R._replace(deals=tuple(x[:3] + (x[3] & {"h"},) for x in R.deals))))
        return s._replace(held=H._replace(h=0, bar=0, flight=0, word=0) if H.read else H._replace(said=H.said & V))

    def steps(M, s):
        """Each step of the dealer: its name, the reads that may fail in it, and its body, which gives the change outside the store or None."""
        K, H, n, imp = M.keeps, s.held, len(s.log.lists), M.kind == "import"
        ok = lambda a: not a.old and not a.R.stop      # bytes, words, links for reports and the mark also need the key of the links
        held = lambda **new: dict(held=H._replace(**new))

        def give(a, L):
            if ok(a) and (M.reads or s.log.barred == ("h" not in LISTS[L])) and not (a.R.out & set(LISTS[L]) and K("out stays out")):
                a.rec(a.R._replace(list=L))

        def deal(a):
            if ok(a) and (a.links(False) or not K("deal reads the key of the links")) and a.R.list and live(a.R) is None and a.mark is None and not a.R.given and len(a.R.deals) < M.cap and a.passes() and (not imp or a.ready()):
                new = LISTS[a.R.list]
                if H.read == "stay" and "J" in new and "h" in new:      # the premise on reads
                    return
                for i, x in enumerate(a.R.deals if imp else ()):
                    left = [y for y in M.good(s, i) if (getattr(H, y) | (H.flight if y == "h" else 0)) >> i & 1]
                    if size(left) > 1 or set(left) & set(new) and x[0] != a.R.list:
                        M.broken("H2")
                a.rec(a.R._replace(deals=a.R.deals + ((a.R.list, False, frozenset(), frozenset()),)))
                a.disk(parts=a.s.disk.parts | 1 << len(a.R.deals) - 1, key=a.s.disk.key if imp else "w")      # the part follows the record

        def hand(a, x, what):
            i = live(a.R)
            if not (ok(a) and i is not None and x in LISTS[a.R.deals[i][0]]):
                return
            if not a.links():      # the read of the part may come first
                a.s.disk.link and a.lacks(i) and a.void(i)
                return
            if what == "refuse" and (a.void(i) or True) or x in a.R.deals[i][2] or not a.part(i):
                return
            if what == "send":
                if s.log.barred or H.read and "J" in LISTS[a.R.deals[i][0]]:
                    M.broken("H7b" if s.log.barred else "H3")
                return held(flight=H.flight | 1 << i)
            if H.said >> i & 1 if x == "h" else x == "J" or x not in a.R.deals[i][3]:      # the bar of B and N
                x in "BN" and a.write(**held(**{x: getattr(H, x) | 1 << i}))
                a.rec(put(a.R, i, 2, a.R.deals[i][2] | {x}))

        def words(a, i, x, what):
            if not (ok(a) and i < len(a.R.deals) and x in LISTS[a.R.deals[i][0]] and (a.R.deals[i][1] or not K("void only")) and a.links()):
                return
            if what == "word" and a.passes():
                if x == "h":
                    return held(word=H.word | 1 << i)
                a.write(**held(**{x: getattr(H, x) & ~(1 << i)})), a.rec(put(a.R, i, 3, a.R.deals[i][3] | {x}))
            if what == "gone" and (x == "J" or H.gone >> i & 1):
                a.rec(put(a.R, i, 3, a.R.deals[i][3] | {x}))

        def mark(a):
            i = live(a.R)
            if (not a.old or a.whole and not K("no mark under the note")) and not a.R.stop and a.mark is None and i is not None and not (a.R.given and K("no mark once given up")) and a.links():
                (four(a.R, i) or size(a.R.deals[i][2]) == 3 and not K("four reports")) and a.disk(mark=i)

        def string(a):
            if a.mark is not None and not (a.whole and a.R.given) and M.gone(a.s):
                if a.s.log.void >> a.mark & 1 or not M.stored(s, a.mark):
                    M.broken("H5")
                a.left = True

        def drop(a, w):
            kd, key, shown = w
            taken, L = a.drop(*w), a.s.log
            named = -1 if imp else 1 << kd | sum(1 << i for i, x in enumerate(L.lists) if key and key in LISTS[x])
            carried = key and not taken and K("carried words")      # its stop has stored that the job is given up
            return dict(log=L._replace(shown=L.shown | (named if shown else 0), barred=L.barred or bool(key)), owed=tuple(sorted({*s.owed, (kd, key, False)})) if carried else s.owed)

        def lift(a, fails):
            if a.old or not a.R.stop:
                return
            K("stop ends last") or a.rec(a.R._replace(stop=False))
            for j, w in enumerate(s.owed):
                a.bad = {"key"} if j == fails else set()
                if not a.drop(*w, lifting=True):
                    return
            a.rec(a.R._replace(stop=False))
            return dict(owed=())

        def end(a):
            if a.mark is None:      # the grounds of this word are not tested
                a.erase(a.sort() == "draw" if a.old else not imp, a.sort() == "import" and K("backups stay at the end"))

        def out(a):
            if not a.old and not a.R.stop and any("h" in LISTS[x[0]] for x in a.R.deals) and all(x[1] and "h" in x[3] or not K("report of a leaver") for x in a.R.deals if "h" in LISTS[x[0]]) and not (a.R.list and "h" in LISTS[a.R.list] and K("off the list")):
                a.rec(a.R._replace(out=a.R.out | {"h"}))

        store, key = ["rec", "note", "mark", "kind"], ["key"] * imp
        yield from ((("mark",), store + ["link"], mark), (("string",), store, string), (("end",), store, end), (("erase",), store, lambda a: a.mark is not None and a.erase(True)))
        yield from ((("drop", *w), store + key, lambda a, w=w: drop(a, w)) for w in ((i, *x) for i in range(n) for x in M.words))
        if s.note:      # the other steps refuse, and a failed read of record or note in them acts as one in the step "erase"
            return
        yield from ((("give", L), [], lambda a, L=L: give(a, L)) for L in M.lists)
        yield ("deal",), ["mark", "link"] + key, deal
        yield from (((w, x), ["mark", "part", "link"] + key, lambda a, x=x, w=w: hand(a, x, w)) for x, w in (("h", "send"), ("h", "match"), ("J", "match"), ("B", "match"), ("N", "match"), ("J", "refuse")))
        yield from (((w, x, i), ["link"] + key, lambda a, i=i, x=x, w=w: words(a, i, x, w)) for i in range(n) for x, w in (("h", "word"), ("B", "word"), ("N", "word"), ("h", "gone"), ("J", "gone")) if imp or x == "h" and w == "word")
        yield from ((("lift", j), [], lambda a, j=j: lift(a, j)) for j in range(len(s.owed) + 1))
        if M.reads:
            yield ("out",), [], out

    def moves(M, s, calm=False):
        K, H, D = M.keeps, s.held, s.disk
        fault = lambda name, t: [(name, t)] if M.kind == "draw" or M.safe(t) else []      # faults, loads and backups leave a whole form of a key that no holders keep
        if not calm:
            if M.backups and s.copy:
                yield from fault("load", s._replace(disk=s.copy, note=s.note or K("note at a load"), up=False))
            if M.kind == "import" and D.key == "w" and not M.reads:
                yield from fault("tear", s._replace(disk=D._replace(key="t")))
            if D.link is True and not M.reads:
                yield "tear link", s._replace(disk=D._replace(link="t"))
            for i, x in ((i, x) for i in range(len(s.log.lists)) for x in M.good(s, i) if s.log.thief):
                yield ("false word", x, i), s._replace(held=H._replace(word=H.word | 1 << i) if x == "h" else H._replace(**{x: getattr(H, x) & ~(1 << i)}))
        if not s.up:
            for bad in M.fails(s, ["rec", "note", "mark", "kind"]) if not calm else [set()]:
                a = Act(M, s, bad, True)
                if a.whole and a.R.given and K("start ends the word"):
                    (a.mark is not None or four(a.R, live(a.R))) and a.erase(a.sort() == "draw" or a.mark is not None)
                    a.unmark()
                yield from (("cut start", t) for t in a.trail)
                yield "start", a.s._replace(up=True, log=a.s.log._replace(shown=-1) if a.whole and a.R.given else a.s.log)
            return
        if not calm:
            yield from [("crash", s._replace(up=False))] * (not M.reads)
            yield "restart h", s._replace(held=H._replace(flight=0))
            if M.backups:
                yield from fault("backup", s._replace(copy=D))
        for name, reads, body in M.steps(s):
            for bad in M.fails(s, reads) if not calm else [set()]:
                a, full = Act(M, s, bad), name + tuple("(%s fails)" % x for x in sorted(bad))
                new = body(a)
                yield from ((("cut", *full), t._replace(up=False)) for t in a.trail if not M.reads)
                yield "left" if a.left else full, a.s._replace(**new) if isinstance(new, dict) else a.s
        for i in range(len(s.log.lists)) if not H.read else ():
            b = 1 << i
            if H.flight & b:
                yield ("take", i), s._replace(held=H._replace(flight=H.flight & ~b, gone=H.gone | b) if H.bar & b else H._replace(flight=H.flight & ~b, h=H.h | b, said=H.said | b))
            if H.word & b:
                yield ("erase h", i), s._replace(held=H._replace(h=H.h & ~b, bar=H.bar | b, gone=H.gone | b, flight=0 if not H.bar & b and K("handings go") else H.flight))
        last = LISTS[s.log.lists[-1]] if s.log.lists else ""
        how = "stay" if "h" in last and "J" not in last else "out" if "h" in D.rec.out else None
        if M.reads and how and not H.read:
            if any((H.h | H.flight) >> i & 1 and "J" in LISTS[x] for i, x in enumerate(s.log.lists)):
                M.broken("H3")
            yield "read h", s._replace(held=H._replace(read=how, said=-1, gone=-1))


def walk(M):
    """The number of states with the states, or the first broken statement with its course."""
    seen, queue = {M.first(): None}, deque([M.first()])
    course = lambda s: course(seen[s][0]) + [seen[s][1]] if seen[s] else []
    while queue:
        at = s = queue.popleft()
        try:
            for name, t in M.moves(s):
                M.gone(s) and not M.gone(t) and M.broken("H4")      # an erased dealer stays erased
                if (t := M.short(t)) not in seen:
                    seen[t], at = (s, name), t
                    M.test(t), queue.append(t)
                    at = s
        except Broken as e:
            return str(e), course(at)
    return len(seen), seen


def quiet(M, s, silent=False):
    """The steps with no fault: with no refusal and no word, or with J silent, words to drop and new lists."""
    for name, t in M.moves(s, True):
        if not (name[0] in ("cut", "refuse", "end", "out", "lift") + (() if silent else ("drop", "give")) or silent and "J" in name or name in ("cut start", "read h")):
            yield name, M.short(t)


def ends(M, s, memo, silent=False):
    """True if such steps lead to the string."""
    seen, queue = {s}, [s]
    while queue:
        for name, t in quiet(M, queue.pop(), silent):
            if name == "left" or t in memo:
                memo.add(s)
                return True
            if t not in seen:
                seen.add(t), queue.append(t)
    return False


def due(M, s):
    """The premises of Theorem H8, (a) or (b), on the state at which faults and words end."""
    D, R = s.disk, s.disk.rec
    i = live(R)
    return s.up and not (s.note or R.given or R.stop or s.held.read) and bool(D.mark is not None or D.link is True and (M.kind == "draw" or D.key == "w") and (D.parts >> i & 1 if i is not None else R.list and len(R.deals) < M.cap))


def bare(M, s):
    """A stop between two writes has left a live dealing with no part, under the cap and with all else as H8 asks."""
    D, R = s.disk, s.disk.rec
    i = live(R)
    return bool(s.up and not (s.note or R.given or R.stop) and D.mark is None and D.link is True and (M.kind == "draw" or D.key == "w") and i is not None and not D.parts >> i & 1 and R.list and len(R.deals) < M.cap)


STORE = dict(cap=2, lists="AE", words=(("", False), ("", True), ("h", False), ("h", True)), backups=True, reads=False)
READS = dict(cap=3, lists="ACE", words=(("", False),), backups=False, reads=True)
CONTROLS = (("draw", STORE, "H4", "deal reads the key of the links"), ("draw", dict(STORE, cap=1, words=()), "H5", "digest on the key of the links"),
            ("import", STORE, "H5", "four reports"), ("import", STORE, "H5", "void only"), ("import", STORE, "H5", "no void under a mark or four matches"), ("draw", dict(STORE, cap=1, words=()), "H5", "note at a load"),
            ("import", STORE, "H6", "torn kind"), ("import", STORE, "H6", "backups stay at the end"),
            ("import", STORE, "H7a", "note at a failed read"), ("import", dict(STORE, cap=1), "H7a", "no mark under the note"), ("import", STORE, "H7a", "no mark once given up"), ("import", STORE, "H7a", "word with no mark"),
            ("import", STORE, "H7a", "string goes with backups"), ("import", STORE, "H7a", "given up on a void"), ("import", STORE, "H7a", "word at a stop"), ("import", STORE, "H7a", "given up at a stop"), ("draw", STORE, "H7a", "start ends the word"),
            ("import", STORE, "H7b", "stop stored"), ("import", STORE, "H7b", "carried words"), ("import", STORE, "H7b", "stop ends last"), ("draw", STORE, "H7b", "drop by link"), ("draw", STORE, "H7b", "list goes"),
            ("import", READS, "H2", "three reports"), ("import", READS, "H2", "all that stay"), ("import", READS, "H2", "handings go"),
            ("import", READS, "H3", "report of a leaver"), ("import", READS, "H3", "off the list"), ("import", READS, "H3", "out stays out"))

WALKS = (("import", STORE, "two dealings, a backup and all words"), ("draw", dict(STORE, cap=3), "three dealings, a backup and all words"), ("import", READS, "three dealings on three lists, with reads of h and no fault at the dealer"))


def whole(kind, how, words):
    M = Model(kind, **how)
    n, seen = walk(M)
    if not isinstance(n, int):
        return [("%s, %s: %s breaks after %s" % (kind, words, n, seen), False)]
    memo, calm = set(), [s for s in seen if due(M, s)]
    out = [("%s, %s: no statement breaks in %d states" % (kind, words, n), True), ("  from each of the %d states that meet the premises of H8, each calm step leads to such a state, and a calm course gives the string" % len(calm), all(ends(M, s, memo) and all(due(M, t) for _, t in quiet(M, s)) for s in calm))]
    if not M.reads:
        memo, left = set(), [s for s in seen if bare(M, s)]
        out.append(("  from each of the %d states under the cap in which a live dealing has no part, a calm course gives the string" % len(left), bool(left) and all(ends(M, s, memo) for s in left)))
    if M.reads:
        memo, calm = set(), [s for s in calm if len(s.disk.rec.deals) < M.cap and not s.disk.rec.out]
        out.append(("  from each of the %d among them under the cap in which h is not counted out, a course with words to drop and new lists gives it beside a silent J" % len(calm), all(ends(M, s, memo, True) for s in calm)))
    return out


def control(kind, how, name, rule):
    got, course = walk(Model(kind, **how, drop=(rule,), only=name))
    return [("%s without the rule '%s': %s breaks after %s" % (kind, rule, name, ", ".join(" ".join(map(str, filter(lambda y: y != "", x))) if isinstance(x, tuple) else x for x in course)), True) if got == name else ("%s without the rule '%s': no break" % (kind, rule), False)]


def stall(kind):
    """With no rule for a part that is absent, a stop inside a deal leaves a dealing that no step ends without a word."""
    M = Model(kind, **dict(STORE, words=(), backups=False), drop=("absent part",))
    left = [s for s in walk(M)[1] if bare(M, s)]
    return [("%s without the rule 'absent part': no calm course gives the string from any of the %d states in which a live dealing has no part" % (kind, len(left)), bool(left) and not any(ends(M, s, set()) for s in left))]


if __name__ == "__main__":
    with Pool(4) as pool:
        jobs = [pool.apply_async(whole, w) for w in WALKS] + [pool.apply_async(control, c) for c in CONTROLS] + [pool.apply_async(stall, (k,)) for k in ("import", "draw")]
        lines = [x for j in jobs for x in j.get()]
    [print("%s  %s" % ("ok  " if ok else "FAIL", text)) for text, ok in lines]
    sys.exit(0 if all(ok for _, ok in lines) else 1)
