"""A dealer of Serac on a store that fails (proofs/serac-deals.md, sections 1, 3, 4, 6 and 7).

1. The record. A search visits all states of one dealer, one honest holder, one cheater, two draws whose bytes may repeat and one place for a backup.
   Reads fail or are changed, also at each copy of a unit, and processes end on command. Keys, signatures and digests are symbols.
   It runs on whole writes and on torn pointers, under all rules and with each rule dropped, and with words to retire that arrive late.
2. The disk. A search visits all states of two places under a pointer, and of a backup under its own, where a write that is cut leaves a torn place.
3. Plays on bytes: writes in place or copies with no test beside blind changes, and keys of links that are stolen while a deal is live.
4. Lemma 3 on all maps of links and strings, and the sizes of section 4.

Run:  python3 serac_deal_stores.py   (about four minutes on four cores, 2.5 GB)
"""
import hashlib
import itertools
import random
import sys
from collections import deque, namedtuple
from functools import cache
from math import cosh, log, log2, sinh, sqrt
from multiprocessing import Pool

ok = True


def say(good, text):
    global ok
    ok &= bool(good)
    print("ok   " if good else "FAIL ", text, flush=True)


class Cut(Exception):
    pass


class Done(Exception):
    pass


class Branch(Exception):
    def __init__(s, n): s.n = n


class Picks:
    """The list of picks fixes what each read gives and where the process ends."""

    def pick(s, n):
        if s.at == len(s.picks):
            raise Branch(n)
        s.at += 1
        return s.picks[s.at - 1]


def branches(make, name, args):
    left = [()]
    while left:
        picks = left.pop()
        a = make()
        a.picks, a.at = picks, 0
        try:
            getattr(a, name)(*args)
        except Branch as b:
            left += [picks + (i,) for i in range(b.n)]
            continue
        except Cut:
            a.up = False
        except Done:
            pass
        yield a


def search(first, moves, faults, want):
    """All states in order of depth, up to the first one with the fault that is wanted, or with any fault. It gives a shortest history."""
    seen, left = {first: None}, deque([first])
    while left:
        x = left.popleft()
        for n, y in moves(x):
            if y not in seen:
                seen[y] = (n, x)
                left.append(y)
                for bad in faults(y):
                    if want in (None, bad):
                        path = []
                        while seen[y]:
                            n, y = seen[y]
                            path.append(n)
                        return seen, f"{bad}, by {' '.join(path[::-1])}"
    return seen, None


# ---- 1. The record ----

RULES = ("digest on the key", "failed note stands", "key before a draw", "all deals on the disk", "count before the draw", "whole writes", "test at a copy",
         "statement on a key that passed", "a word names each share", "no void beside a clearance", "a start overwrites")
PATCH = ("mark again", "clearance last", "name first")      # orders of writes in place
HONEST, CHEAT = 0, 1
LIVE, DEAD = ("live", (), (), True), ("dead", (), (), False)      # state, marks on links, reports, whether it holds secrets
E = frozenset()
LOST, TWICE, DRAWS = "a key that was taken is lost", "a link gets a second string", "more draws than the cap"
STAYS, ENDED = "a secret stays after the clearance has left", "a secret stays after the last act"
State = namedtuple("State", "disk low copy made up draws sent words cleared void ended stolen twice had shares listed taken order")


def pack(disk): return tuple(sorted(disk.items(), key=lambda part: str(part[0])))
def place(disk): return pack({u: f for u, f in disk.items() if u != "note"})
def secret(units): return any(u in ("key", "junk") and True in f or isinstance(u, int) and any(d and d[3] for d in f) for u, f in units)
def junk(units): return (("junk", (secret(units),)),)      # a place that no pointer names


EMPTY = pack({"head": (None,), "key": (None,)})      # what a pointer on none gives


class Act(Picks):
    """After a cut on torn pointers, low holds the records that the pointer may name, and whether a place that it does not name holds a secret."""

    def __init__(s, disk, low, copy, made, rules, cap, names):
        s.disk, s.low, s.copy, s.made, s.rules, s.cap, s.names, s.real = dict(disk), low, copy, made, rules, cap, names, True
        s.up, s.draws, s.sent, s.words, s.cleared, s.void, s.ended, s.stolen = True, 0, E, E, E, False, False, False

    def on(s, rule): return rule in s.rules
    def units(s): return sorted(u for u in s.disk if isinstance(u, int))

    def read(s, unit):
        forms = s.disk.get(unit, (None,))
        k = s.pick(len(forms) + 1) if forms != (None,) else 0
        return forms[k] if k < len(forms) else None      # None is a failed test, or an erased or empty unit

    def write(s, *parts):
        """One write of Table B. In place, as for the note, it goes unit by unit, and a cut leaves the old forms beside the new one."""
        parts = [(u, f) for u, f in parts if s.disk.get(u, (None,)) != (f,)]
        if parts and s.on("whole writes") and parts[0][0] != "note":
            return s.put({u: (f,) for u, f in parts})
        for u, f in parts:
            if s.pick(2):
                s.disk[u] = tuple(sorted(set(s.disk.get(u, (None,))) | {f}, key=repr))
                raise Cut
            s.disk[u] = (f,)

    def carry(s, units):
        """The third clause of rule 5: a copy reads each unit, a changed read fails its test, and the unit goes as erased.
        With no test changes add up, and one copy stands here for the many that give a public unit any form."""
        out = dict(units)
        for u, (f,) in units.items():
            if s.on("test at a copy"):
                if s.on("changed copies") and f and s.pick(2):
                    out[u] = (None,)
            elif u == "head" and f and f[2] and s.on("head") and s.pick(2):
                out[u] = (f[:2] + (False,),)
            elif isinstance(u, int) and f == DEAD and s.on("deal") and s.pick(2):
                out[u] = (("live", (HONEST, CHEAT), (HONEST, CHEAT), False),)
            elif u == "key" and not f and s.on("key") and s.pick(2):
                out[u] = ("false",)
        return out

    def put(s, new, stay=True):
        """A whole write, or on torn pointers the second clause of rule 5: fill the free place, set the pointer, overwrite the old place."""
        torn, old = s.on("torn pointers"), place(s.disk)
        if s.pick(2):
            s.low = (frozenset({old}), secret(old) or secret(new.items())) if torn else None
            raise Cut
        new = (s.carry({u: f for u, f in old if u not in new and u != "junk"}) if stay else {}) | new
        if torn and (k := s.pick(3)):
            s.low = (frozenset({old, pack(new)}), False) if k == 1 else (frozenset({pack(new)}), secret(old))
            raise Cut
        s.disk = new | {"note": s.disk["note"]}

    def settle(s):
        """The last clause of rule 5."""
        if s.on("torn pointers"):
            named, left = s.low or (frozenset({place(s.disk)}), False)
            p = (sorted(named, key=repr) + [EMPTY])[s.pick(len(named) + 1)]
            s.low = (named | {p}, left)
            if s.pick(2):
                raise Cut
            s.low = (frozenset({p}), left or any(secret(q) for q in named - {p}))
            if s.low[1] and s.pick(2):
                raise Cut
            s.disk, s.low = dict(p, note=s.disk["note"]) | ({} if s.on("a start overwrites") else {"junk": (s.low[1],)}), None

    def key(s, h):
        if form := s.read("key"):
            s.real = form is True      # signatures under another key count nowhere
            return
        if not s.on("digest on the key") and True in s.disk["key"] and s.pick(2):      # it signs with changed bytes, and the signatures show the key
            s.stolen = True
            return
        s.purge(h[0] if h else s.units())

    def head(s):
        h = s.read("head")
        if h is None:
            s.purge((), passed=bool(s.read("key")))
        return h

    def deal(s, k):
        d = s.read(k)
        if d is None:
            s.write((k, DEAD))
        return d or DEAD

    def erasure(s, names):
        held = [k for k in s.units() if any(d and d[3] for d in s.disk[k]) and (k in names or s.on("all deals on the disk"))]
        if s.on("whole writes"):
            return [("key", None)] + [(k, DEAD) for k in held]
        parts = [(k, (s.read(k) or DEAD)[:3] + (False,)) for k in held]
        return parts + [("key", None)] if s.pick(2) else [("key", None)] + parts

    def wipe(s):
        if s.copy is not None:
            if k := s.pick(2 + s.on("torn pointers")):
                s.copy = junk(s.copy) if k == 2 else s.copy
                raise Cut
            s.copy = None

    def purge(s, names, passed=False):
        """All that clear erases, and all backups. The act ends here."""
        s.write(*s.erasure(names))
        s.wipe()
        s.write(("note", False))
        s.void, s.ended = passed, True
        raise Done

    def start(s):
        s.settle()
        n = s.read("note")
        if n or n is None and s.on("failed note stands"):
            s.purge(s.units(), passed=bool(s.read("key")))
        s.head()

    def begin(s):
        h = s.head()
        if h[0] or s.on("key before a draw"):
            s.key(h)
        if any(s.deal(k)[0] == "live" for k in h[0]) or h[1] >= s.cap:
            return
        raised = (h[0], h[1] + 1, h[2])
        if s.on("count before the draw"):
            s.write(("head", raised))
        s.draws += 1
        k = s.pick(min(s.made + 1, s.names))      # new bytes, or those of an earlier draw
        s.made = max(s.made, k + 1)
        if k in h[0]:
            return s.write(("head", raised))
        parts = [("head", (tuple(sorted(h[0] + (k,))),) + raised[1:]), (k, LIVE)]
        s.write(*(parts if s.on("name first") else parts[::-1]))

    def send(s, k, j):
        s.key(None)
        d = s.deal(k)
        if d[0] == "live" and d[3] and j not in d[1]:
            s.write((k, (d[0], tuple(sorted(d[1] + (j,))), d[2], True)))
            s.sent |= {(k, j)} if s.real else E

    def report(s, k, j):
        d = s.deal(k)
        if d[0] == "live" and d[3] and j not in d[2]:
            s.write((k, (d[0], d[1], tuple(sorted(d[2] + (j,))), True)))

    def refuse(s, k):
        if s.deal(k)[0] == "live":
            s.write((k, DEAD))

    def word(s, k):
        h = s.head()
        s.key(h)
        if k in h[0] and s.deal(k)[0] == "dead":
            if s.on("mark again"):
                s.write((k, DEAD))
            s.words |= {k} if s.real else E

    def clear(s, k):
        h = s.head()
        s.key(h)
        if s.real and k in h[0] and (d := s.deal(k))[0] == "live" and len(d[2]) == 2 and not h[2]:
            parts = [("clearance", k + 1)]
            s.write(*(s.erasure(h[0]) + parts if s.on("clearance last") else parts + s.erasure(h[0])))
            s.cleared, s.ended = s.cleared | {k}, True

    def again(s):
        if c := s.read("clearance"):
            s.cleared |= {c - 1}

    def backup(s):
        h = s.head()
        if s.copy is None or s.copy[0][0] == "junk":
            s.write(("head", (h[0], h[1], True)))
            if s.pick(2):
                s.copy = junk(place(s.disk) + (s.copy or ())) if s.on("torn pointers") else None
                raise Cut
            s.copy = pack(s.carry(dict(place(s.disk))))
            s.copy = bare(s.copy, s.rules) if s.on("failed note stands") else s.copy

    def unback(s):
        h = s.head()
        s.wipe()
        s.write(("head", (h[0], h[1], False)))

    def load(s):
        s.write(("note", True))
        s.settle()
        if s.copy[0][0] != "junk":
            s.put(s.carry(dict(s.copy)), stay=False)
        raise Cut

    def give_up(s):
        h = s.head()
        s.key(h)
        for k in h[0]:
            if s.deal(k)[0] == "live" or s.on("mark again"):
                s.write((k, DEAD))
            s.words |= {k} if s.real else E
        s.purge(h[0], passed=True)

    def look(s):
        """An operator reads the record."""
        if not s.on("statement on a key that passed") and not s.read("key") and not s.read("clearance"):
            s.void = True


def bare(units, rules):
    """What counts of a deal once no step can sign on it: whether it holds a secret. Under all rules no step then reads a field of the head or tells deals apart."""
    if rules >= set(RULES):
        deals = [part for part in units if isinstance(part[0], int)]
        return pack({u: f for u, f in units if u == "key" or u == "clearance" and f != (None,)} | {"head": (((), 0, False),), 0: (DEAD[:3] + (secret(deals),),)})
    return pack({u: (DEAD[:3] + (secret([(u, f)]),),) if isinstance(u, int) else f for u, f in units})


@cache
def ends(disk, low, copy, made, name, args, rules, cap, names):
    out = {}
    for a in branches(lambda: Act(disk, low, copy, made, rules, cap, names), name, args):
        note = a.disk["note"]
        named, left = a.low or ({place(a.disk)}, False)
        named = frozenset(bare(p, rules) if ("key", (None,)) in p or note == (True,) and a.on("failed note stands") else p for p in named)
        if len(named) == 1 and not left:
            a.disk, a.low = dict(*named, note=note), None
        else:
            a.disk, a.low = {"note": note}, (named, left)
        out[frozenset(a.disk.items()), a.low, a.copy, a.made, a.up, a.draws, a.sent, a.words, a.cleared, a.void, a.ended, a.stolen] = None
    return list(out)


def join(old, new): return old | new if new else old


def record(rules, cap, want=None, backup=False, thief=False, names=2, late=False, lie=False):
    """late: a word to retire is given in one move and taken in another. lie: the statement of rule 6 may be false."""
    rules = frozenset(rules)
    kept = "clearance bars words" in rules      # the holder that takes the key stores the clearance

    def moves(x):
        units = sorted(u for u, _ in x.disk if isinstance(u, int))
        acts = [("start", ())] + [("load", ())] * (x.copy is not None)
        if x.up:
            acts += [(n, ()) for n in ("begin", "again", "give_up", "look") + ("backup", "unback") * backup]
            acts += [(n, (k,)) for k in range(x.made) for n in ("word", "clear")] + [("refuse", (k,)) for k in units]
            acts += [("send", (k, j)) for k in units for j in (HONEST, CHEAT)]
            acts += [("report", (k, j)) for k in units for j in (HONEST, CHEAT) if (k in x.shares if j == HONEST else (k, j) in x.sent)]
        held = (("key", (secret(x.copy),)),) if x.copy and x.copy[0][0] != "junk" else x.copy      # only a load reads more of a backup
        for n, args in acts:
            for disk, low, copy, made, up, draws, sent, words, cleared, void, ended, stolen in ends(x.disk, x.low, x.copy if n == "load" else held, x.made, n, args, rules, cap, names):
                yield n, State(disk, low, x.copy if copy == held else copy, made, up, x.draws + draws, join(x.sent, sent), join(x.words, words), join(x.cleared, cleared), x.void | void, x.ended | ended,
                               x.stolen | stolen, bool(x.sent & sent), *x[13:])
        for k in range(x.made):
            if (k, HONEST) in x.sent and k not in x.had | x.listed:
                yield "store", x._replace(shares=x.shares | {k}, had=x.had | {k})
            if (k in x.words or x.stolen) and not (k in x.taken and kept):
                yield "erase", x._replace(shares=x.shares - {k}, listed=x.listed | {k} - x.had)
            if k in x.shares and (k in x.cleared or x.stolen):
                yield "take", x._replace(taken=x.taken | {k})
        word = x.shares if x.void else E      # the shares that an operator may name as void
        if late and (x.void or not x.shares):
            yield "give", x._replace(order=word)
        word = x.order if late else word
        if word is not None and (x.shares <= word or "a word names each share" not in rules) and not (kept and word & x.taken and "no void beside a clearance" in rules):
            yield "retire", x._replace(shares=E, order=None)
        if thief and x.cleared:
            yield "steal", x._replace(stolen=True)
        if lie:
            yield "lie", x._replace(void=True)

    def faults(x):
        note, (named, left) = dict(x.disk)["note"], x.low or ([x.disk], False)
        held = [part for p in named for part in p] + list(x.copy or ())
        if x.taken - x.shares:
            yield LOST
        if x.twice:
            yield TWICE
        if x.draws > cap:
            yield DRAWS
        if False in note and any(True in p["key"] and d and d[0] == "live" for p in map(dict, named) for k in x.words for d in p.get(k, ())):
            yield "a deal reads as live after a word on it"
        if len(x.cleared) > 1 or x.cleared & x.words:
            yield "two clearances, or a word on a cleared deal"
        if (x.cleared or x.ended) and (left or secret(held)):
            yield STAYS if x.cleared else ENDED
        if x.void and (x.cleared or any(u == "clearance" and f != (None,) for u, f in held)):
            yield "a clearance stands beside the statement that none does"

    ends.cache_clear()
    first = State(frozenset({"head": (((), 0, False),), "key": (True,), "note": (False,)}.items()), None, None, 0, True, 0, E, E, E, False, False, False, False, E, E, E, E, None)
    return search(first, moves, faults, want)


def job(a):
    text, rules, cap, want, how = a
    holds = how.pop("holds", want is None)
    seen, found = record(rules, cap, want, **how)
    if not holds:
        return bool(found), f"record {text}: {found}"
    taken, void = sum(bool(x.taken) for x in seen), sum(x.void for x in seen)
    return taken and void and not found, f"record, {text}: {len(seen)} states, {taken} with a key taken, {void} with the statement of rule 6, {found or ('no key lost' if want else 'no fault')}"


def part1():
    R, C, T, K = set(RULES), {"changed copies"}, {"torn pointers"}, {"clearance bars words"}
    jobs = [("two draws, one backup, changed copies, torn pointers", R | C | T, 2, None, dict(backup=True)),
            ("the same with rule 8, and a thief of the key of the links after the clearance", R | C | T | K, 2, None, dict(backup=True, thief=True)),
            ("two draws, one backup, changed copies, whole writes", R | C, 2, None, dict(backup=True)),
            ("two draws, words to retire that arrive late", R, 2, None, dict(late=True)),
            ("the same with rule 8, this thief and a statement that may be false", R | K, 2, LOST, dict(late=True, thief=True, lie=True, holds=True))]
    for r, want in zip(RULES, (LOST, TWICE, ENDED, ENDED, DRAWS, None, None, LOST)):
        jobs += [(f"without '{r}'", R - {r}, 1, want, dict(backup=want == TWICE))] * bool(want)
    for unit, cap, want in (("head", 1, STAYS), ("deal", 2, LOST), ("key", 1, LOST)):
        jobs.append((f"without 'test at a copy', changes on the {unit}", R - {"test at a copy"} | {unit}, cap, want, dict(backup=unit != "deal")))
    jobs += [("on torn pointers without 'a start overwrites'", R - {"a start overwrites"} | T, 1, STAYS, {}),
             ("without rule 8, with this thief", R, 1, LOST, dict(thief=True)),
             ("without 'a word names each share'", R - {"a word names each share"}, 1, LOST, dict(late=True)),
             ("without 'no void beside a clearance', with rule 8 and a false statement", R - {"no void beside a clearance"} | K, 1, LOST, dict(late=True, lie=True))]
    for more, cap, want in ((PATCH[::2], 1, STAYS), (PATCH[1:], 1, LOST), (PATCH, 2, LOST)):
        jobs.append((f"written in place, with {', '.join(more)}{', on bytes that repeat' * (cap > 1)}", R - {"whole writes"} | set(more), cap, want, dict(names=1)))
    with Pool(4) as pool:
        for good, text in pool.imap(job, jobs):
            say(good, text)


# ---- 2. The disk ----

CLAUSES = ("place before pointer", "pointer before overwrite", "old place overwritten", "pointer again at a start", "a start overwrites", "none at a failed read")
NONE, TORN = "none", "torn"
HOLDER, STOP = "holder", "a failed read stops the act"


class Disk(Picks):
    """A pointer with the forms that a read can give, and places that are empty, torn, or whole with the number of a form."""

    def __init__(s, x, rules):
        (s.ptr, places, s.up, s.floor, s.last, s.bad), s.rules = x, rules
        s.places = list(places)

    def state(s): return s.ptr, tuple(s.places), s.up, s.floor, s.last, s.bad

    def point(s, form):
        if s.pick(2):
            s.ptr |= {form}
            raise Cut
        s.ptr = frozenset({form})

    def fill(s, p, form):
        if s.places[p] != form:
            if s.pick(2):
                s.places[p] = TORN
                raise Cut
            s.places[p] = form

    def pointer(s):
        forms = sorted(s.ptr, key=str)
        k = s.pick(len(forms) + 1)
        return forms[k] if k < len(forms) else None

    def test(s, p):
        """The act goes on with the form that it reads, so its verdict shows."""
        if s.places[p] == TORN:
            s.bad = "a torn place is tested"
        elif s.places[p] is not None and s.places[p] < s.floor:
            s.bad = "an older form returns"
        if s.bad or s.places[p] is None:
            raise Done
        s.floor = s.places[p]

    def goes_on(s, p):
        if any(f is not None for i, f in enumerate(s.places) if i != p):
            s.bad = "replaced bytes stay"

    def named(s, again=False):
        p = s.pointer()
        if p is None and STOP in s.rules:
            raise Cut
        if "none at a failed read" in s.rules if p is None else p == NONE and again:
            s.point(NONE)
        if p in (None, NONE):
            s.fill(0, None)
            s.fill(1, None)
            raise Cut
        if again:
            s.point(p)
        return p

    def start(s):
        p = s.named("pointer again at a start" in s.rules)
        if "a start overwrites" in s.rules:
            s.fill(1 - p, None)
        s.up = True
        s.goes_on(p)
        s.test(p)

    def read(s): s.test(s.named())

    def write(s):
        p = s.named()
        s.test(p)
        s.last += 1
        if STOP in s.rules and s.pick(2):      # a unit fails its test in the copy
            s.places[1 - p] = TORN
            raise Done
        steps = {"f": lambda: s.fill(1 - p, s.last), "p": lambda: s.point(1 - p), "o": lambda: s.fill(p, None)}
        order = "pfo" if "place before pointer" not in s.rules else "fop" if "pointer before overwrite" not in s.rules else "fp" + "o" * ("old place overwritten" in s.rules)
        for step in order:
            steps[step]()
        s.floor = s.last
        s.goes_on(1 - p)

    def restore(s):
        """A load is a start, and then a write."""
        p = s.pointer()
        p = NONE if p is None else p
        s.point(p)
        q = 1 if p == 0 else 0
        s.last += 1
        for place, form in [(1, None)] * (p == NONE) + [(q, None), (q, s.last)]:
            s.fill(place, form)
        s.point(q)
        s.fill(1 - q, None)
        raise Cut

    def make(s):      # a backup
        if "pointer before overwrite" in s.rules:
            s.point(NONE)
        for step in ("fp" if "place before pointer" in s.rules else "pf"):
            s.fill(0, 1) if step == "f" else s.point(0)

    def erase(s):
        for step in ("pf" if "pointer before overwrite" in s.rules else "fp"):
            s.fill(0, None) if step == "f" else s.point(NONE)

    def load(s):
        if s.pointer() == 0:
            s.test(0)


def disk(rules, backup):
    def moves(x):
        for n in ("make", "erase", "load") if backup else ("start",) + ("read",) * x[2] + (("restore",) * (HOLDER not in rules) + ("write",) * x[2]) * (x[4] < 4):
            for a in branches(lambda: Disk(x, rules), n, ()):
                yield n, a.state()
    first = (frozenset({NONE}), (None,), False, 0, 0, None) if backup else (frozenset({0}), (0, None), False, 0, 0, None)
    def faults(x):
        lost = HOLDER in rules and any(p == NONE or x[1][p] in (None, TORN) or x[1][p] < x[3] for p in x[0])
        return filter(None, (x[5], lost and "the store is lost"))
    return search(first, moves, faults, None)


def part2():
    for backup in (False, True):
        what = "a backup" if backup else "the record, four writes or loads"
        seen, found = disk(CLAUSES, backup)
        say(not found and max(x[3] for x in seen) == (1 if backup else 4), f"disk, {what}, rule 5: {len(seen)} states, {found or 'no fault'}")
        for c in CLAUSES[:2] if backup else CLAUSES:
            found = disk(set(CLAUSES) - {c}, backup)[1]
            say(found, f"disk, {what}, without '{c}': {found}")
    seen, found = disk(CLAUSES + (HOLDER, STOP), False)
    say(not found and max(x[3] for x in seen) == 4, f"disk, a holder, four writes, rule 5 where {STOP}: {len(seen)} states, {found or 'no fault'}")
    found = disk(CLAUSES + (HOLDER,), False)[1]
    say(found, f"disk, a holder, without '{STOP}': {found}")


# ---- 3. Plays on bytes ----

rng = random.Random(1)
P = 251      # a coefficient of the key is a byte


def digest(b): return hashlib.shake_256(b).digest(64)


def points(key, f, n):
    c = [key] + [rng.randrange(P) for _ in range(f)]
    return [sum(a * pow(j + 1, i, P) for i, a in enumerate(c)) % P for j in range(n)]


def value(pts):
    out = 0
    for a, v in pts.items():
        for b in pts:
            if b != a:
                v = v * -(b + 1) * pow(a - b, -1, P) % P
        out += v
    return out % P


class Unit:
    """A unit that is written in place keeps all forms since the last write that ended, and a read takes each byte from one of them."""

    def __init__(s, body, whole): s.forms, s.whole, s.reads = [body + digest(body)], whole, 0

    def cut(s, body):
        if not s.whole and (f := body + digest(body)) not in s.forms:
            s.forms.append(f)

    def read(s, mix=(), change=None):
        s.reads += 1
        b = bytearray(s.forms[0])
        for i, k in dict(mix).items():
            b[i] = s.forms[k % len(s.forms)][i]
        if change:
            b[change[0]] ^= change[1]
        return bytes(b[:-64]) if digest(bytes(b[:-64])) == b[-64:] else None


class Refused(Exception):
    pass


def formed(body): return body + digest(body)
def head(handings, places, name): return handings.to_bytes(4, "little") + bytes([places, 0, 0, 0]) + name
def deal(dead, marks, reports, secret): return bytes([dead]) + marks.to_bytes(4, "little") + reports.to_bytes(4, "little") + secret


class Dealer:
    """Whole writes under a pointer, one deal. A write copies the units that stay, and each read takes one listed change on command."""

    def __init__(s, n, copies=True, raises=True):
        s.n, s.copies, s.raises, s.secret, s.name = n, copies, raises, rng.randbytes(96), rng.randbytes(64)
        s.units = {"head": formed(head(0, 0, s.name)), "key": formed(rng.randbytes(32)), "deal": formed(deal(0, 0, 0, s.secret))}
        s.next, s.backup, s.changes = {}, None, 0

    def raw(s, u):
        b = bytearray(s.units[u])
        if u in s.next:
            at, change = s.next.pop(u)
            s.changes += 1
            for i, v in enumerate(change):
                b[at + i] ^= v
        return bytes(b)

    def read(s, u, test=True):
        b = s.raw(u)
        if test and formed(b[:-64]) != b:
            raise Refused
        return b[:-64]

    def carry(s, units):
        return {u: b if not s.copies or formed(b[:-64]) == b else bytes(len(b)) for u in units for b in [s.raw(u)]}

    def write(s, **new): s.units = s.carry(sorted(set(s.units) - set(new))) | new

    def offer(s):
        h, _ = s.read("head", s.raises), s.read("key")
        s.write(head=formed(head(int.from_bytes(h[:4], "little") + 1, h[4], h[8:])))

    def field(s, at, bit):      # the mark as dead, which erases, a mark on a link, or a report
        d = bytearray(s.read("deal"))
        d[at] |= bit
        s.write(deal=formed(bytes(d if at else d[:9] + bytes(96))))

    def send(s, j): s.read("key"), s.field(1 + j // 8, 1 << j % 8)
    def report(s, j): s.field(5 + j // 8, 1 << j % 8)
    def drop(s): s.field(0, 1)
    def words(s): return [lambda i=i: s.copy(1 - i % 2) for i in range(80)]      # to make and to erase a backup

    def copy(s, make):
        h = s.read("head")
        s.backup = None
        s.write(head=formed(h[:4] + bytes([make]) + h[5:]))
        s.backup = s.carry(sorted(s.units)) if make else None

    def clear(s):
        h, _, d = s.read("head"), s.read("key"), s.read("deal")
        if h[4] or d[0] or int.from_bytes(d[5:9], "little") != (1 << s.n) - 1:
            raise Refused
        s.write(key=bytes(96), deal=formed(d[:9] + bytes(96)))

    def steer(s, u, aim, width, acts, last):
        """One change on the unit u in each of these acts, each inside one window of bytes. The sum gives the form aim with its digest."""
        d = bytes(a ^ b for a, b in zip(s.units[u], formed(aim)))
        left = [(o, d[o:o + width]) for o in range(0, len(d), width) if any(d[o:o + width])]
        for act in acts:
            if len(left) > 1:
                s.next[u] = left.pop()
            act()
        s.next[u] = left.pop()
        last()


def play_head(D, width):
    D.copy(1)
    for _ in range(D.n):
        D.offer()
    D.steer("head", head(D.n, 0, D.name), width, [lambda j=j, act=act: act(j) for act in (D.send, D.report) for j in range(D.n)], D.clear)
    return D.secret in D.backup["deal"] and "the deal is cleared, and a backup still holds its secrets"


def play_dead(D, width):
    for j in range(D.n):
        D.offer(), D.send(j)
    D.drop()      # all holders have stored, the reports are lost, and the words to erase leave, and the network keeps them
    D.steer("deal", deal(0, (1 << D.n) - 1, (1 << D.n) - 1, bytes(96)), width, D.words(), D.clear)
    return "a dead deal is cleared, so its words erase a key that can be taken"


def play_key(D, width):
    for j in range(D.n):
        D.offer(), D.send(j), D.report(j)
    D.clear()
    D.steer("key", bytes(32), width, D.words(), lambda: (D.read("head"), D.read("key")))
    return "after the clearance a give up ends on a key that passes"


def play_raise(D, width):
    D.copy(1)
    D.next["head"] = (4, b"\1")
    for j in range(D.n):
        D.offer(), D.send(j), D.report(j)
    D.clear()
    return D.secret in D.backup["deal"] and "the deal is cleared, and a backup still holds its secrets"


def copies():
    for play, n, width, rule in ((play_head, 9, 4, "copies"), (play_head, 25, 2, "copies"), (play_dead, 3, 1, "copies"), (play_key, 3, 1, "copies"), (play_raise, 3, 1, "raises")):
        D = Dealer(n, **{rule: False})
        what = play(D, width)
        try:
            play(Dealer(n), width)
            stopped = False
        except Refused:
            stopped = True
        say(what and stopped, f"bytes, {rule} with no test, {n} holders, none corrupt, {D.changes} change{'s' * (D.changes > 1)} of {width} byte{'s' * (width > 1)}: {what}; with the test the play is refused")
    D = Dealer(5)
    D.copy(1), D.copy(0)
    for j in range(5):
        D.offer(), D.send(j), D.report(j)
    D.clear()
    say(not D.backup and all(D.secret not in b for b in D.units.values()), "bytes, all tests, no change: the deal is cleared and no secret stays")


def part3():
    for whole in (False, True):
        for n, f in ((3, 1), (5, 2), (9, 4)):
            key = [rng.randrange(P) for _ in range(40)]
            cols = [points(k, f, n) for k in key]
            secret = rng.randbytes(64) + bytes(c[j] for j in range(n) for c in cols)
            deal = Unit(b"\0" + secret, whole)

            def asks(mix, change):      # an ask leaves if the read passes, and else the process ends inside the write of the mark
                if deal.read(mix, change) is None:
                    return deal.cut(b"\1" + bytes(len(secret)))
                return True
            asks({}, (0, 1))
            got = bytes(next(v for v in range(256) if asks({i: 1}, (i, v) if v else None)) for i in range(1, 65 + 40 * (f + 1)))
            shown = got[:64] == secret[:64] and key == [value({j: got[64 + 40 * j + k] for j in range(f + 1)}) for k in range(40)]
            live = deal.read() == b"\0" + secret
            say(live and (not any(got) if whole else shown), f"bytes, {'whole writes' if whole else 'in place'}, {n} holders, none corrupt: "
                + (f"{deal.reads} reads give the 64 bytes and {f + 1} strings, so the key, and the deal is still live" if shown else "only reads with no change pass"))
    need = []
    for _ in range(8):      # the head is public: count, number of places, two fields for places, one name
        name = rng.randbytes(64)
        body = lambda *places: bytes([1, len(places)]) + b"".join(places).ljust(32, b"\0") + name
        head = Unit(body(b"place 0".ljust(16)), False)
        aim = bytes([1, 0]) + head.forms[0][2:-64]
        want, mix = digest(aim), {}
        while len(mix) < 64:
            mix |= {len(aim) + i: len(head.forms) - 1 for i in range(64) if head.forms[-1][len(aim) + i] == want[i]}
            head.cut(body(b"place 0".ljust(16), (b"place %d" % len(head.forms)).ljust(16)))
        need.append(len(head.forms) - 2 if head.read(mix, (1, 1)) == aim else 0)
    say(all(need), f"bytes, in place: after {min(need)} to {max(need)} cut words to make a backup, one change lets the head pass with no backup named")
    for n, f in ((3, 1), (5, 2), (25, 8)):
        key = rng.randrange(P)
        s = points(key, f, n)
        say(value({j: s[j] for j in range(1, f + 2)}) == key, f"{n} holders, one has stored: the keys of {f + 1} other links, stolen while the deal is live, open strings that give the key")
    copies()


# ---- 4. Lemma 3, and sizes ----

def taken(n, hold, sigma, G, late):
    """hold[i] is the machine that drew the key of link i, -1 the adversary, -2 nobody. Lines in late are corrupted after they have stored and reported."""
    stored = {m for m in range(n) if (m not in G or m in late) and any(hold[i] == m == sigma[i] for i in range(n))}
    shown = {sigma[i] for i in range(n) if hold[i] == -1 or hold[i] in G} - {None}
    if all(j in stored for j in range(n) if j not in G) and all(hold[i] == i and i in stored or (hold[i] == -1 or hold[i] in G) and i in shown for i in range(n)):
        return shown


def subsets(items, most): return (set(c) for r in range(most + 1) for c in itertools.combinations(items, r))


def part4():
    for n, f, fixed in ((3, 1, False), (4, 1, False), (5, 2, True)):
        cases = bad = 0
        for G in subsets(range(n), f):
            free = [i for i in range(n) if i in G or not fixed]
            for h, s in itertools.product(itertools.product(range(-2, n), repeat=len(free)), itertools.product([*range(n), None], repeat=len(free))):
                hold, sigma = list(range(n)), list(range(n))
                for i, a, b in zip(free, h, s):
                    hold[i], sigma[i] = a, b
                for late in subsets(sorted(G), f):
                    if (shown := taken(n, hold, sigma, G, late)) is not None:
                        cases += 1
                        bad += not shown <= G or any(hold[j] != j or sigma[j] != j for j in range(n) if j not in G)
        say(cases and not bad, f"Lemma 3, {n} holders, f = {f}{', links outside G as in (a)' * fixed}: {cases} deals that are taken, {bad} against the lemma")
    Q, n, op, nf = 2.0 ** 128, 2.0 ** 110, 2.0 ** 30, 2.0 ** 40
    print(f"sizes at Q = 2^128, n = 2^110, n_op = 2^30, N_f = 2^40, as powers of 2; fixed strings: {log2(3) + 512 * log2(0.75):.1f} for each change on note and pointers")
    print(f"classical: eps_st {log2(nf * Q * 2.0 ** -512 + (nf + 1) * 2.0 ** -210):.1f}, e static {log2(Q * 2.0 ** -256 + op * 2.0 ** -174.8):.1f}, "
          f"e adaptive {log2(8 * Q * 2.0 ** -256 + op * op * 2.0 ** -256 + op * 2.0 ** -174.8):.1f}, eps_x {log2(op) - 512:.1f}, one more part {log2(4 / 3) / 256:.4f} bit")
    for d in (40, 64):
        D, s, delta = 2.0 ** d, Q + n, 2.0 ** -512
        theta = (2 * sqrt(D * Q) + sqrt(n)) ** 2
        col = 4 * (2 * sqrt(2 * D * Q) + sqrt(n)) ** 2 * (s * delta)
        x = 8 * s * sqrt(op * delta) + 8 * s * s * ((s + op + 1) * delta) + 4 * op * op * sqrt(delta) + col
        st = nf * theta * delta + (nf + 1) * 2.0 ** -210
        mu = 2.0 ** -256 / (1 - n * 2.0 ** -256)
        A = 2 * Q * mu / (1 - 8 * D * Q * mu)
        E_ = (2 * sqrt(D * A) + sqrt(2 * n * mu * (1 + 4 * D * A))) ** 2
        print(f"depth 2^{d}: eps_st {log2(st):.1f}, eps_x {log2(x):.2f}, e static {log2(theta * 2.0 ** -256):.1f}, x^2 adaptive {log2(16 * D * A):.1f}, E {log2(E_):.1f}")
        for name, b, xl, e in (("static, 3 of 5", -54.6, 0, theta * 2.0 ** -256), ("adaptive, 3 of 5", -53.2, 4 * sqrt(D * A), E_), ("adaptive, 17 of 25", -49.2, 4 * sqrt(D * A), E_)):
            b = 2.0 ** (b - 64 + d)
            print(f"  {name}: a bound of 2^{log2(b):.1f} rises by {log2((st + e + (xl + sqrt(x + b)) ** 2) / b):.2f} bit")
    for d, reserve in ((30, 52.4), (54, 31.1)):
        c = 1 + min(J * sinh(d * log(2) / (2 * J)) / sqrt(cosh(d * log(2) / (2 * J))) for J in range(1, 60))
        print(f"2^{d} calls in sequence: c_d^2 + 1 is {log2(c * c + 1):.1f} bits, so a reserve of {reserve} bits bears 2^{reserve - log2(c * c + 1):.1f} ciphertexts")


if __name__ == "__main__":
    for part in (part1, part2, part3, part4):
        part()
    sys.exit(0 if ok else 1)
