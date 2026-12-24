"""The owner of an import on a disk that tears (proofs/yedoma-imports.md, section 6).

1. A search visits all states of one owner, its honest holders taken as one, a cheater or the network that refuses, up to two splits and two places beside the record.
   A place takes a copy, or the record that a load leaves. Reads fail and processes end on command, and one fault may take a stored key for good.
   Written in place, a cut leaves the old form of a unit beside the new one until one of them stays.
   It runs on the steps of Table 5b of proofs/second-committees-seeds.md written in place, under rules (W1) to (W4), and with most clauses dropped in turn.
2. A play on bytes: the last erasure is cut, words repeat, and each word first tests the stored key.

Run:  python3 import_cut_writes.py   (about four minutes on four cores)
"""
import hashlib
import itertools
import random
import sys
from collections import namedtuple
from multiprocessing import Pool

import serac_deal_stores as kit
from serac_deal_stores import Cut, Done, Picks, branches, say, search

RULES = ("whole writes", "a failed read stops", "closing mark", "fields given up", "copies first", "head names copies", "failed note stands", "a start overwrites",
         "erasure beside a key", "source with a key", "source with no mark", "a load marks", "no start on a left record", "new position is empty", "word names copies", "word names left records", "end waits for the guard",
         "failed share at a word", "failed share at a question")
LOST, TORN, STAYS, STUCK, TWICE = "the key is lost", "a torn secret is tested", "a secret stays after the end", "a secret stays and no act can erase it", "a link gets a second string"
KEY, GONE, KEPT = "the torn secret key is tested", "shares are gone under the mark", "a split starts beside an earlier share"
SPARE = "the fault takes the last key after the final act has erased a copy"
CAP, E = 2, frozenset()
State = namedtuple("State", "disk junk places up count loads words sent shares listed ended torn twice kept rot fated wiped")
Head = namedtuple("Head", "names copies mark waits")      # mark: False, "closing" or "end"; waits after a load: "word", then "answer"
# split: state, link marked, reports and trials, secrets, report of erasure; note: "new" or "old", and whether the guard on names of copies is set
LIVE, DEAD = ("live", False, False, True, False), ("dead", False, False, False, False)
BLANK = Head((), (), False, False)


def pack(d): return tuple(sorted(d.items(), key=lambda x: str(x[0])))
def holds(u, f): return u in ("key", "link", "junk") and f in (True, "rot") or isinstance(u, int) and bool(f) and f[3]
def secret(units): return any(holds(u, f) for u, forms in units or () for f in forms)
def keys(x): return any(True in dict(units or ()).get("key", ()) for units in (x.disk,) + x.places)


JUNK = pack({"junk": (True,)})      # a copy that was cut holds secrets, and its reads fail
EMPTY = pack({"head": (BLANK,), "key": (None,), "link": (None,)})      # an erased copy reads well


class Act(Picks):
    def __init__(s, x, rules):
        s.disk, s.places, s.rules, s.x = dict(x.disk), list(x.places), rules, x
        s.junk, s.up, s.count, s.loads, s.words, s.out, s.ended, s.torn, s.kept = x.junk, True, x.count, x.loads, x.words, None, x.ended, False, False
        s.wiped = x.wiped

    def on(s, rule): return rule in s.rules

    def read(s, u, units=None):
        forms = (s.disk if units is None else units).get(u, (None,))
        if forms == ("rot",):
            return None
        s.torn = s.torn or len(forms) > 1 and any(holds(u, f) for f in forms) and ("key" if u == "key" else "other")
        k = s.pick(len(forms) + 1) if forms != (None,) else 0
        return forms[k] if k < len(forms) else None

    def need(s, u, units=None):
        f = s.read(u, units)
        if not f:
            raise Done
        return f

    def write(s, *parts, give=False):
        parts = [(u, f) for u, f in parts if s.disk.get(u, (None,)) != (f,)]
        if not parts:
            return
        if s.on("whole writes") and parts[0][0] == "note":      # the second record holds no secret
            k = s.pick(3)
            s.disk["note"] = s.disk["note"] if k == 1 else (parts[0][1],)
            if k:
                raise Cut
            return
        if s.on("whole writes"):
            return s.put(s.carry(s.disk, dict(parts), give))
        for u, f in parts:
            if s.pick(2):
                s.disk[u] = tuple(sorted(set(s.disk.get(u, (None,))) | {f}, key=repr))
                raise Cut
            s.disk[u] = (f,)

    def carry(s, units, new, give=False):
        """A write reads each field that it carries over. A failed read stops it, or gives the field up. Head and live split are never given up under the rules."""
        out = {}
        if s.pick(2):
            raise Done
        for u, (f, *_) in units.items():
            if u not in new and u not in ("note", "junk", "left"):
                lost = not s.on("a failed read stops") or give and u != "head" and not (isinstance(u, int) and f and f[0] == "live")
                if f == "rot" and not lost:
                    raise Done
                out[u] = (None if f == "rot" or f and lost and s.pick(2) else f,)
        return out | {u: (f,) for u, f in new.items()}

    def put(s, new):
        """Fill the free room, set the pointer, clear the old room."""
        old = pack({u: f for u, f in s.disk.items() if u != "note"})
        k = s.pick(3)
        if k == 1:
            s.junk = s.junk or secret(new.items())
            raise Cut
        s.disk = new | {"note": s.disk["note"]}
        if k == 2:
            s.junk = s.junk or secret(old)
            raise Cut
        s.junk = False

    def noted(s):
        n = s.read("note")
        return s.on("failed note stands") if n is None else n[0] == "old"

    def guarded(s): return s.on("end waits for the guard") and s.need("note")[1]

    def open(s):
        h = s.need("head")
        if s.on("closing mark") and h.mark:
            raise Done
        return h

    def mark(s, k):
        s.open()
        s.need("key")
        s.write((k, DEAD))

    def split(s, k):
        d = s.read(k)
        if d is None:
            s.mark(k)
            raise Done
        return d

    def mark_live(s, h): return [s.mark(k) for k in h.names if (s.read(k) or LIVE)[0] == "live"]

    def start(s):
        if s.on("a start overwrites"):
            if s.junk and s.pick(2):
                raise Cut
            s.junk = False
        h = s.need("head")
        if h.mark == "closing":
            return s.close(h, lambda: None)
        if h.mark == "end":
            s.ended |= not s.guarded()
        elif (s.read("note") or ("",))[0] == "old":
            s.mark_live(h)

    def elsewhere(s, p):
        """A process starts on the record that a load has left."""
        old, note = dict(s.places[p]), s.disk.pop("note")
        s.places[p] = pack(s.disk | ({"junk": (True,)} if s.junk else {}))
        s.junk, s.disk = bool(old.pop("junk", False)), old | {"note": note}
        s.start()

    def begin(s):
        h, n = s.open(), s.need("note")
        s.need("key"), s.need("link")
        old = [s.split(k) for k in h.names]
        if any(d[0] == "live" or not d[4] for d in old) or s.count >= CAP - s.on("one split") or h.waits:
            return
        k, s.count, s.kept = s.count, s.count + 1, bool(s.x.shares)
        s.write((k, LIVE), ("head", h._replace(names=h.names + (k,))))
        s.write(("note", ("new", n[1])))

    def answer(s):
        """The holders name their share. One whose read fails says nothing, or, with this clause dropped, that it has none."""
        h = s.open()
        if h.waits == "answer":
            new = () if not s.on("failed share at a question") and s.pick(2) else tuple(sorted(s.x.shares - set(h.names)))
            s.need("key"), s.need("link")
            s.write(("head", h._replace(names=h.names + new, waits=False)), *[(k, DEAD) for k in new])

    def send(s, k):
        if not s.noted():
            s.open()
            d = s.split(k)
            if d[0] == "live" and not d[1]:
                s.need("link")
                s.write((k, d[:1] + (True,) + d[2:]))
                s.out = k

    def report(s, k):
        if not s.noted() and (d := s.split(k))[0] == "live":
            s.write((k, d[:2] + (True,) + d[3:]))

    def refuse(s, k):
        if s.split(k)[0] == "live":
            s.mark(k)

    def word(s, k):
        d = s.split(k)
        if d[0] == "dead":
            s.open()
            s.need("key")
            s.write((k, d))
            s.need("link")
            s.words |= {k}

    def erased(s, k):
        if (d := s.split(k))[0] == "dead":
            s.write((k, d[:4] + (True,)))

    def backup(s, p):
        h = s.open()
        if s.on("head names copies"):
            s.write(("head", h._replace(copies=tuple(sorted({p, *h.copies})))))
        if all(len(f) == 1 for u, f in s.disk.items() if u != "note"):
            s.places[p] = pack(s.carry(s.disk, {}))
            if k := s.pick(3):
                s.places[p] = JUNK if k == 2 and secret(s.places[p]) else s.places[p]
                raise Cut

    def wipe(s, p):
        if secret(s.places[p]):
            if k := s.pick(3):
                s.places[p] = JUNK if k == 2 else s.places[p]
                raise Cut
            s.places[p] = EMPTY

    def discard(s, p):
        """A copy goes outside the final act."""
        h = s.need("head")
        if s.on("erasure beside a key"):
            s.need("key")
        s.wipe(p)
        s.write(("head", h._replace(copies=tuple(c for c in h.copies if c != p))))

    def load(s, p):
        h, source = s.read("head"), dict(s.places[p])
        if s.on("closing mark") and h and h.mark:      # it goes on if the head fails to read
            raise Done
        g = s.need("head", source)
        if s.on("source with no mark") and g.mark:
            raise Done
        key = s.need("key", source) if s.on("source with a key") else s.read("key", source)
        if not key and source["key"] != (None,):
            raise Done
        s.loads += s.on("one load")
        s.write(("note", ("old", s.on("word names copies"))))
        if not s.on("whole writes"):
            s.disk = source | {"note": s.disk["note"], "head": (g._replace(waits="answer"),)}
            if s.pick(2):
                raise Cut
            return s.mark_live(g)
        copies, free = {p, *g.copies} if s.on("head names copies") else set(), [q for q, c in enumerate(s.places) if q != p and (c in (None, EMPTY) or not s.on("new position is empty"))]
        how = s.pick(3)
        if how == 1:      # the record cannot be overwritten, so it stays as a copy and the load takes a new position
            if not (free and s.on("leave")):
                raise Done
            note, there = s.disk.pop("note"), dict(s.places[free[0]] or EMPTY)
            s.places[free[0]] = pack(s.disk | {"left": (True,)} | ({"junk": (True,)} if s.junk else {}))
            s.junk, copies = bool(there.pop("junk", False)), copies | {free[0]}
            s.disk = {u: f for u, f in there.items() if u != "left"} | {"note": note}
        new = {"key": key, "head": g._replace(copies=tuple(sorted(copies)), waits="word" if s.on("word names copies") else "answer")}
        if s.on("a load marks") and key:
            new |= {k: DEAD for k in g.names if (s.read(k, source) or LIVE)[0] == "live"}
        new = s.carry(source, new)
        if how == 2 and not h:      # a suspended record is dropped first
            s.junk, s.disk = s.junk or secret(s.disk.items()), {"note": s.disk["note"]}
            if s.pick(2):
                raise Cut
            s.junk = False
        s.put(new)

    def places_named(s):
        """The operator names each place on the string of the guard. The names are stored, and then the guard is lifted."""
        n = s.need("note")
        if n[1]:
            h = s.need("head")
            named = {*h.copies} | {p for p, c in enumerate(s.places) if c not in (None, EMPTY) and (s.on("word names left records") or "left" not in dict(c))}
            s.write(("head", h._replace(copies=tuple(sorted(named)), waits=h.waits and "answer")))
            s.write(("note", (n[0], False)))

    def finish(s, k):
        h = s.open()

        def test():
            d = s.split(k)
            if s.noted() or d[0] != "live" or not d[2]:
                raise Done
        test()
        if not s.on("whole writes"):      # the row as printed: any order of its erasures
            parts = [("key", None), ("link", None), (k, None), ("copy", None)]
            for u, f in list(itertools.permutations(parts))[s.pick(24)]:
                s.wipe(0) if u == "copy" else s.write((u, f))
            s.ended = True
            return
        if s.on("closing mark"):
            h = h._replace(mark="closing")
            s.write(("head", h), give=s.on("fields given up"))
            test = lambda: None
        s.close(h, test)

    def close(s, h, test):
        """The copies go first, and then one write takes all secrets of the record."""
        named = h.copies if s.on("head names copies") else [p for p, c in enumerate(s.places) if secret(c) and s.pick(2)]      # with no list the operator may forget a copy
        if s.on("copies first"):
            [s.wipe(p) for p in named]
            s.wiped |= s.on("note wipes") and tuple(s.places) != s.x.places
            test()
        if s.guarded():
            raise Done
        s.write(("key", None), ("link", None), ("head", Head(h.names, (), "end", False)), *[(j, None) for j in h.names])
        [s.wipe(p) for p in named]
        s.ended = True


def model(rules):
    """Settings beside the rules: "rot" allows one lasting fault, "two copies" gives both places to copies, "leave" lets a load leave the record, "one split" lowers the cap, "one load" bounds the loads, and "note wipes" keeps whether the final act has erased a copy."""
    first = State(pack({"key": (True,), "link": (True,), "head": (BLANK,), "note": (("new", False),)}), False, (None, None), True, 0, 0, E, E, E, E, False, False, False, False, False, False, False)

    plain = {"a load marks", "source with a key", "source with no mark", "no start on a left record", "new position is empty", "word names left records"} <= rules

    def short(c):
        """Under these clauses only a load reads a place. It reads neither the wait nor the fields of a live split, and it refuses some places whatever else they hold."""
        d = {u: f for u, (f,) in c} if plain and secret(c) else None
        if d is None:
            return EMPTY if plain and c is not None else c
        if d.get("key") is not True or not d.get("head") or d["head"].mark:
            return pack({"junk": (True,)} | ({"key": (True,)} if d.get("key") is True else {}))
        return pack({u: (f._replace(waits=False) if u == "head" else LIVE if isinstance(u, int) and f and f[0] == "live" else f,) for u, f in d.items() if u not in ("left", "junk")})

    def run(x, name, *args):
        for a in branches(lambda: Act(x, rules), name, args):
            y = x._replace(disk=pack(a.disk), junk=a.junk, places=tuple(map(short, a.places)), up=a.up, count=a.count, loads=a.loads, words=a.words, ended=a.ended, torn=a.torn, kept=a.kept, wiped=a.wiped)
            if a.out is not None:
                take = a.out not in y.listed and not y.shares
                y = y._replace(twice=a.out in y.sent, sent=y.sent | {a.out}, shares=y.shares | {a.out} if take else y.shares, listed=y.listed | {a.out} if take else y.listed)
            yield name, y

    def moves(x):
        for u, forms in x.disk:      # one form of a torn unit stays
            for f in forms if len(forms) > 1 else ():
                yield "stay", x._replace(disk=pack(dict(x.disk) | {u: (f,)}))
        for p, units in enumerate(x.places + (x.disk,)) if "rot" in rules and not x.rot else ():
            if dict(units or ()).get("key") == (True,):
                hit = pack(dict(units) | {"key": ("rot",)})
                y = x._replace(disk=hit) if p == 2 else x._replace(places=x.places[:p] + (hit,) + x.places[p + 1:])
                yield "rot", y._replace(rot=True, fated=not keys(y) and y.shares <= y.words)
        for k in x.words:
            yield "erase", x._replace(shares=x.shares - {k}, listed=x.listed | {k})
        for p, c in enumerate(x.places):
            if c and not x.loads:
                yield from run(x, "load", p)
            if c and "left" in dict(c) and "no start on a left record" not in rules:
                yield from run(x, "elsewhere", p)
        if not x.up:
            yield from run(x, "start")
            return
        yield "end", x._replace(up=False)
        for name in ("begin", "answer", "places_named"):
            yield from run(x, name)
        for p, c in enumerate(x.places):
            if c in (None, EMPTY):
                yield from run(x, "backup", p) if p == 0 or "two copies" in rules else ()
            else:
                yield from run(x, "discard", p)
        for k in (u for u, _ in x.disk if isinstance(u, int)):
            told = k in x.words and (k in x.listed and k not in x.shares or "failed share at a word" not in rules)
            for name in ("send", "refuse", "word", "finish") + ("report",) * (k in x.shares) + ("erased",) * told:
                yield from run(x, name, k)

    def faults(x):
        d = dict(x.disk)
        if not keys(x) and not x.shares and not x.fated:
            yield LOST
        if not keys(x) and not x.shares and x.wiped:
            yield SPARE
        if x.torn:
            yield TORN
        if x.torn == "key":
            yield KEY
        if any(h and h.mark for h in d.get("head", ())) and not x.shares:
            yield GONE
        if x.twice:
            yield TWICE
        if x.kept:
            yield KEPT
        if x.ended and x.up and (secret(x.disk) or any(map(secret, x.places)) or x.junk):
            yield STAYS
        if d.get("key") == (None,) and not x.ended and all(f == (None,) for u, f in x.disk if isinstance(u, int)) and x.sent and d["link"] == (True,) and not any(x.places) and "whole writes" not in rules:
            yield STUCK
    return first, moves, faults


def mark(x): return (dict(x.disk).get("head", (None,))[0] or BLANK).mark


def ready(x):
    """A live split has its reports and trials, the note is new and no mark stands."""
    d = dict(x.disk)
    return d["note"] == (("new", False),) and any(isinstance(u, int) and f[0] and f[0][0] == "live" and f[0][2] for u, f in x.disk) and not mark(x)


def reach(seen, moves, goal):
    back = {}
    for x in seen:
        for name, y in moves(x):
            if name not in ("load", "rot"):
                back.setdefault(y, []).append(x)
    found = {x for x in seen if goal(x)}
    left = list(found)
    while left:
        for x in back.get(left.pop(), ()):
            if x not in found:
                found.add(x), left.append(x)
    return found


def job(task):
    kind, rules, want = task
    first, moves, faults = model(rules)
    seen, bad = search(first, moves, faults, want)
    if kind == "find":
        return bad
    ends = [x for x in seen if x.ended]
    can = reach(seen, moves, lambda x: x.ended) if kind == "end" else seen
    return bad, len(seen), len(ends), sum(ready(x) and x not in can for x in seen), sum(mark(x) == "closing" and x not in can for x in seen)


def records():
    full, one = set(RULES), "one split"
    alls = [("two splits, one copy, one lasting fault", "end", {"rot"}), ("two splits, one copy, one load, which may leave the record", "all", {"leave", "one load"}),
            ("one split, two copies", "all", {"two copies", one}), ("one split, one copy, loads that may leave the record", "all", {"leave", one}),
            ("one split, two copies, one lasting fault, one load, which may leave the record", "all", {"leave", "two copies", one, "rot", "one load"}),
            ("one split, one copy, one lasting fault, with erased copies noted", "all", {"rot", one, "note wipes"})]
    printed = [LOST, TORN, KEY, STUCK]
    drops = [("a failed read stops", LOST, {one}), ("closing mark", SPARE, {one, "rot", "note wipes"}), ("copies first", STAYS, {one}), ("head names copies", STAYS, {one}),
             ("a start overwrites", STAYS, {one}), ("erasure beside a key", LOST, {one, "rot"}), ("source with a key", LOST, {one}), ("source with no mark", GONE, {one, "leave"}),
             ("no start on a left record", LOST, {one, "leave", "one load"}), ("new position is empty", GONE, {one, "leave"}), ("word names copies", STAYS, {one, "two copies"}),
             ("word names left records", STAYS, {one, "leave"}), ("failed share at a word", KEPT, set()), ("failed share at a question", KEPT, set())]
    spare = [("closing mark", {one, "rot"}), ("a load marks", {one}), ("failed note stands", {one}), ("end waits for the guard", {one, "leave"})]
    tasks = [(kind, full | more, None) for _, kind, more in alls] + [("end", full - {"fields given up"} | {one, "rot"}, None)]
    tasks += [("find", {"a failed read stops", "failed note stands", "failed share at a word", "failed share at a question", "source with a key", "erasure beside a key"}, want) for want in printed]
    tasks += [("find", full - {rule} | more, want) for rule, want, more in drops]
    tasks += [("find", full - {"a load marks", "failed note stands"} | {one}, TWICE)] + [("all", full - {rule} | more, None) for rule, more in spare]
    with Pool(4) as pool:
        out = iter(pool.map(job, tasks, 1))
    for text, kind, _ in alls:
        bad, n, ends, ready_stuck, closing_stuck = next(out)
        say(bad is None and ends, f"rules (W1) to (W4), {text}: {n} states, {ends} after the end, {bad or 'no fault'}")
        if kind == "end":
            say(ready_stuck == closing_stuck == 0, "the same: with no load the final act can end from each state with reports and trials or with the mark closing")
    bad, n, _, stuck, _ = next(out)
    say(bad is None and stuck, f"without 'fields given up', beside the lasting fault: from {stuck} states with reports and trials only a load goes on")
    for _ in printed:
        bad = next(out)
        say(bad, f"Table 5b written in place: {bad}")
    for rule, _, _ in drops:
        bad = next(out)
        say(bad, f"without '{rule}': {bad}")
    bad = next(out)
    say(bad, f"without 'a load marks' and 'failed note stands': {bad}")
    for rule, more in spare:
        bad, n, *_ = next(out)
        say(bad is None, f"without '{rule}' alone, on {', '.join(sorted(more))}: {n} states, {bad or 'no fault'}")


def digest(x): return hashlib.shake_256(b"kept" + x).digest(64)


def words(torn):
    """The erasure of the key was cut. A read gives the old bytes, but for one bit that may read as erased. A word leaves if the digest holds."""
    key = random.Random(1).randbytes(4032)
    end, found = digest(key), bytearray(640)
    for at in range(8 * 640):      # the packed s_1
        x = bytearray(key)
        x[128 + at // 8] &= ~(torn << at % 8)
        found[at // 8] |= (digest(bytes(x)) != end) << at % 8
    return bytes(found) == key[128:768], not any(found)


if __name__ == "__main__":
    records()
    say(words(True)[0], "bytes, a cut erasure in place, nobody corrupt: the words that leave give all 640 bytes of the packed s_1")
    say(words(False)[1], "bytes, whole writes: each word leaves, whatever the key")
    sys.exit(0 if kit.ok else 1)
