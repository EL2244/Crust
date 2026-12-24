"""A host of Glaze with two processes and one disk: names, drops and approvals under interleaved steps (section 11 of specs/glaze.md).

Run: python3 attacks-glaze-host-races.py   (about three minutes on four cores)
X is a true deal, and Y a false one under the same public key. The application approves one message, for Y alone, once the host has taken Y.
The adversary picks which words arrive, in which process, and how the steps interleave. It may crash a process once. In the second part the
record of the name may be lost once. A forgery is a Reveal that passes on a pool of X, which gives a signature beside T - 1 cheaters. A loss is
an entry or name of X that is gone with no word to drop X since X was last taken outside a drop of X.
The host has one party and one set. Pools, tags and the lock are ideal, and the reservation is left out, so Y comes whenever the host would take it, but once only.
A drop erases its parts in one of two orders, and no drop starts under a mark. The locks on a load, on the start of a drop and on an erasure always
hold, and so does the word of one process to the other. The search visits each state within the bounds below. It runs under all rules, with each
one or two rules dropped, and with three where Reveal does not compare names (one fewer in the second part). For each smallest set with a gain it
prints a shortest order of steps. While an approval comes with its name and Reveal compares it, no forgery can occur, so the run without this
comparison is the test of the other rules.
"""
import sys
from itertools import combinations
from multiprocessing import Pool

RULES = {
    "compare": "Reveal compares the name of the approval with that of the pool",
    "one name": "a taking is refused while another deal is held",
    "take lock": "test and write of a taking are one act",
    "sweep": "a write of a name ends what a lost or dropped name or entry has left",
    "approve list": "an approval comes with dealer and list, and else the host files it under the name that it holds",
    "approve name": "an approval is taken only while its deal is held",
    "approve lock": "test and write of an approval are one act",
    "load name": "a load tests the name",
    "end loads": "a drop ends each load that has begun",
    "end pools": "a drop ends the pools of each process",
    "drop name": "a drop acts on its own deal alone",
    "mark disk": "the mark of a drop outlasts a crash",
    "bar take": "no taking of a key or an approval under a mark",
    "bar load": "no load under a mark",
    "erase mark": "an erasure runs only while the mark of its name stands",
    "erase name": "an erasure takes what belongs to its name alone",
    "bytes": "the mark holds fresh bytes, which the clearing tests",
    "bytes first": "the bytes are read before the tests that parts are gone",
}
X, Y = 1, 2
GAINS = ("forgery, Y held", "forgery, X held", "forgery, none held", "loss")
WORDS = dict(takeX=2, takeY=1, approve=1, load=1, drop=2, resume=1, crash=1, lose=0)  # how often each can come
ORDERS = (("name", "entry", "approval", "pools", "clear"), ("pools", "approval", "entry", "name", "clear"))
KEYS, LIVE = list(WORDS), 2  # at most two calls are open at a time


def moves(s, off):
    """Each next state, with the step that leads to it. A state holds names, entries, the name of the approval, the mark (name, bytes, process), the pools by process,
    the open calls (kind, process, place, deal, bytes, order), the words that are left, and whether X is owed."""
    held, entries, approved, mark, pools, calls, left, owed = s
    keeps = lambda r: r not in off
    spend = lambda k: left[:KEYS.index(k)] + (left[KEYS.index(k)] - 1,) + left[KEYS.index(k) + 1:]
    has = lambda k: left[KEYS.index(k)] > 0
    add = lambda cs, c: tuple(sorted(cs + (c,)))
    met = not has("takeY") and ("take", 0, 1, Y, 0, 0) not in calls  # words on Y exist once the host has taken it

    def took(d, cs, lf):
        sweep = keeps("sweep") and not held & entries  # lost or dropped
        cs = tuple(c for c in cs if not (sweep and c[0] == "load"))
        return (d if keeps("one name") else held | d, entries | d, 0 if sweep else approved, mark, (0, 0) if sweep else pools, cs, lf, owed or d == X and not (mark and mark[0] == X))

    for p in (0, 1):
        if has("crash"):
            yield f"crash {p}", (held, entries, approved, mark if keeps("mark disk") or not mark or mark[2] != p else None, (0, pools[1]) if p == 0 else (pools[0], 0), tuple(c for c in calls if c[1] != p), spend("crash"), owed)
        if len(calls) == LIVE:
            continue
        if has("load") and entries & X:
            yield f"load {p} reads X", (held, entries, approved, mark, pools, add(calls, ("load", p, 1, X, 0, 0)), spend("load"), owed)
        for o in (0, 1):
            if has("resume") and mark and not any(c[0] == "drop" and c[1] == p for c in calls):
                yield f"process {p} finds the mark", (held, entries, approved, mark, pools, add(calls, ("drop", p, 0, mark[0], mark[1], o)), spend("resume"), owed)
            for d in (X, Y):
                aim = d & held if keeps("drop name") else held
                if has("drop") and aim in (X, Y) and not mark and (met if d == Y else left[KEYS.index("takeX")] < WORDS["takeX"]):
                    fresh = left[KEYS.index("drop")] if keeps("bytes") else 0
                    yield f"drop {'XY'[d - 1]} starts in {p}", (held, entries, approved, (aim, fresh, p), pools, add(calls, ("drop", p, 0, aim, fresh, o)), spend("drop"), owed and d != X)
    barred = mark and keeps("bar take")
    if len(calls) < LIVE:
        for d, k in ((X, "takeX"), (Y, "takeY")):
            if has(k) and not barred and not entries & d and not (keeps("one name") and held & ~d):
                if keeps("take lock"):
                    yield f"take {'XY'[d - 1]}", took(d, calls, spend(k))
                else:
                    yield f"take {'XY'[d - 1]} tests", (held, entries, approved, mark, pools, add(calls, ("take", 0, 1, d, 0, 0)), spend(k), owed)
        name = Y if keeps("approve list") else held
        if has("approve") and met and not barred and name and (held & entries & name or not keeps("approve name")):
            if keeps("approve lock"):
                yield "approve", (held, entries, name, mark, pools, calls, spend("approve"), owed)
            else:
                yield "approve tests", (held, entries, approved, mark, pools, add(calls, ("approve", 0, 1, name, 0, 0)), spend("approve"), owed)
    if has("lose") and held:
        yield "the name is lost", (0, entries, approved, mark, pools, calls, spend("lose"), False)
    for i, (kind, p, at, d, seen, o) in enumerate(calls):
        rest = calls[:i] + calls[i + 1:]
        on = add(rest, (kind, p, at + 1, d, seen, o))
        if kind == "take":
            yield f"take {'XY'[d - 1]} writes", took(d, rest, left)
        elif kind == "approve":
            yield "approve writes", (held, entries, d, mark, pools, rest, left, owed)
        elif kind == "load" and at == 1:
            ok = (held & X or not keeps("load name")) and not (mark and keeps("bar load"))
            yield f"load {p} tests", (held, entries, approved, mark, pools, on if ok else rest, left, owed)
        elif kind == "load":
            yield f"load {p} starts a pool", (held, entries, approved, mark, (X, pools[1]) if p == 0 else (pools[0], X), rest, left, owed)
        else:
            part, stands = ORDERS[o][at], mark and mark[0] == d
            gone = ~d if keeps("erase name") else 0
            if part == "pools":
                cs = tuple(c for c in on if not (keeps("end loads") and c[0] == "load" and (keeps("end pools") or c[1] == p)))
                yield f"drop in {p} ends pools", (held, entries, approved, mark, tuple(0 if keeps("end pools") or q == p else pools[q] for q in (0, 1)), cs, left, owed)
            elif part == "clear":
                own = stands and (mark[1] == seen or not keeps("bytes first"))
                yield f"drop in {p} clears", (held, entries, approved, None if own else mark, pools, rest, left, owed)
            elif not stands and keeps("erase mark"):
                yield f"drop in {p} stops", (held, entries, approved, mark, pools, rest, left, owed)
            else:
                stays = approved if part != "approval" or keeps("compare") and keeps("erase name") and d != approved else 0
                yield f"drop in {p} erases the {part}", (held & gone if part == "name" else held, entries & gone if part == "entry" else entries, stays, mark, pools, on, left, owed)


def search(off, lose=0):
    """The shortest order of steps to each gain, and the count of states."""
    start = (0, 0, 0, None, (0, 0), (), tuple(dict(WORDS, lose=lose).values()), False)
    before, layer, found = {start: None}, [start], {}
    while layer and len(found) < len(GAINS):
        after = []
        for s in layer:
            for step, t in moves(s, off):
                if t in before:
                    continue
                before[t] = (s, step)
                after.append(t)
                forged, lost = bool(any(t[4]) and (t[2] & X or t[2] and "compare" in off)), t[7] and not t[0] & t[1] & X
                for gain in (GAINS[0 if t[0] & Y else 1 if t[0] else 2],) * forged + (GAINS[3],) * lost:
                    if gain not in found:
                        path, u = [], t
                        while before[u]:
                            u, path = before[u][0], [before[u][1]] + path
                        found[gain] = path
        layer = after
    return off, found, len(before)


if __name__ == "__main__":
    print("\n".join(f"{name}: {text}" for name, text in RULES.items()))
    least, safe = {gain: [] for gain in GAINS}, True
    new = lambda off, gain: not any(set(x) <= set(off) for g in (GAINS[:3] if gain == GAINS[2] else [gain]) for x in least[g])
    with Pool(4) as pool:
        for lose in (0, 1):
            for off in ((), ("compare",)):
                _, found, count = search(off, lose)
                safe &= not found
                print(f"names that can be lost: {lose}; dropped: {', '.join(off) or 'none'}; {count} states, gains: {sorted(found) or 'none'}")
            for size in (1, 2, 3)[:3 - lose]:
                sets = [off for off in combinations(RULES, size) if (size < 3 - lose or "compare" in off) and any(new(off, gain) for gain in GAINS[:3 + (size < 3)])]
                for off, gains, _ in pool.starmap(search, [(off, lose) for off in sets]):
                    for gain, path in sorted(gains.items()):
                        if new(off, gain):
                            least[gain].append(off)
                            print(f"{gain} | {', '.join(off)} | {'; '.join(path)}")
                print(f"sets of {size} searched: {len(sets)}")
    print("rules in no smallest set:", ", ".join(r for r in RULES if not any(r in off for x in least.values() for off in x)) or "none")
    sys.exit(not safe or not least["loss"] or not least["forgery, X held"])
