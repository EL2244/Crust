#!/usr/bin/env python3
# python3 code/calc/security/false-committees.py   (under a minute on four cores)
# A search on section 4 of proofs/false-committees.md: all schedules of the second form of trigger, on lists of 2 of 3 with f = 1.
# The true lists share three machines, or each has three of its own. Signatures are ideal: a line signs by its own step, or the
# adversary signs for it once it was read while live. A read shows all live places of a machine, and at most f places of a list
# are read. False lists hold keys of the adversary alone. A misled word to take puts one on the record of a machine.
# LOST: no true list has T places with true shares, not counting a place that was read before the first trigger of its list.
# STAYS: a true list of higher order has a trigger, and nothing can be shown on which a live place goes.
# Under chains no record exists, so the cases there test which triggers of false lists can join a chain.
# Left out: crashes, several keys or names, give-ups, cold lists, places in false lists and the designs' tests of shares.
import sys
from collections import deque
from functools import lru_cache
from multiprocessing import Pool

T, F = 2, 1
BOUND, TRUE, JUNK, GONE, ABSENT = range(5)
EARLY, LATE = 1, 2
NONE = frozenset()
lines = []


def search(true, false, rule, claim, apart, reads):
    # true, false: name -> (parent, order). The first true list holds the key.
    names = list(true)
    every = dict(true, **false)
    every.update({z + "*": (z, 99) for z in false})  # a list of the adversary's own keys above each false list
    if rule == "a parent in the first description":
        every[names[0]] = (min(false), 0)
    pos = {k: i for i, k in enumerate(names)}
    need = F if rule == "f signatures" else F + 1

    def close(ms, trig):  # add the triggers that can now be formed, and forget signatures that have served
        new = set(trig)
        for k, (par, _) in every.items():
            if k in new or not par or k == names[0]:
                continue
            signed = par not in pos or sum(k in m[2] or m[1][pos[par]] > 0 for m in ms) >= need
            if signed and (k not in pos or all(m[0][pos[k]] == ABSENT or k in m[3] or m[1][pos[k]] for m in ms)):
                new.add(k)
        new = frozenset(new)
        ms = [(s, x, sg - new, ack - new, rec) for s, x, sg, ack, rec in ms]
        return tuple(sorted(ms, key=lambda v: (v[0], v[1], sorted(v[2]), sorted(v[3]), sorted(v[4])))), new

    def reach(start, trig):  # ends of chains of triggers that start at a list of start
        seen, queue = set(), list(start)
        while queue:
            a = queue.pop()
            for k in trig:
                if every[k][0] == a and k not in seen:
                    seen.add(k)
                    queue.append(k)
        return seen

    @lru_cache(maxsize=None)
    def ends(rec, k, trig):  # lists on whose triggers a place in k may go
        up = [k]
        while every[up[-1]][0]:
            up.append(every[up[-1]][0])
        if rule.startswith("record"):
            e = reach(set(up) | rec, trig)
        elif rule == "any ancestor that is claimed":
            e = reach(set(up) | set(false), trig)
        elif rule == "one step":
            e = {c for c in trig if every[c][0] in up[:2]}
        else:
            e = reach(up, trig)
        return {c for c in e if c != k and (rule == "no test of the order" or every[c][1] > every[k][1])}

    def steps(st):
        ms, trig = st
        for j, m in enumerate(ms):
            if j and ms[j - 1] == m:
                continue
            s, x, sg, ack, rec = m

            def put(*new):
                return close(ms[:j] + (new,) + ms[j + 1:], trig)
            live = [i for i in range(len(names)) if s[i] < GONE and not x[i]]
            if live and sum(any(n[1]) for n in ms) < reads and all(sum(n[1][i] > 0 for n in ms) < F for i in live):
                seen = tuple(x[i] or (i in live) * (LATE if i == 0 or names[i] in trig else EARLY) for i in range(len(names)))
                yield "read a machine with " + "+".join(names[i] for i in live), put(s, seen, sg, ack, rec)
            if rule.startswith("record"):
                for z in false:
                    if z not in rec:
                        yield "a misled word brings " + z, put(s, x, sg, ack, rec | {z})
            for k in names:
                i, par = pos[k], true[k][0]
                if s[i] in (TRUE, JUNK) and (not par or k in trig or rule == "moves from a list with no trigger"):
                    for c in names:
                        if true[c][0] == k and c not in sg and c not in trig:
                            yield k + " gives to " + c, put(s, x, sg | {c}, ack, rec)
                    if rule == "one misled word to give" and not any(n[2] & set(false) for n in ms):
                        for c in false:
                            if false[c][0] == k and c not in trig:
                                yield k + " is misled to give to " + c, put(s, x, sg | {c}, ack, rec)
                if s[i] == BOUND and k not in trig:
                    good = sum(k in n[2] for n in ms)
                    if good and good + sum(n[1][pos[par]] > 0 and k not in n[2] for n in ms) > F:
                        yield k + " stores", put(s[:i] + (TRUE,) + s[i + 1:], x, sg, ack | {k}, rec)
                    if rule == "a store with no dealer of the parent":
                        yield k + " stores from strangers", put(s[:i] + (JUNK,) + s[i + 1:], x, sg, ack | {k}, rec)
                if s[i] < GONE and ends(rec, k, trig):
                    yield k + " is erased on " + min(ends(rec, k, trig)), put(s[:i] + (GONE,) + s[i + 1:], x, sg, ack, rec)

    def bad(st):
        ms, trig = st
        if claim == "LOST":
            return not any(sum(m[0][i] == TRUE and m[1][i] != EARLY for m in ms) >= T for i in range(len(names)))
        return any(m[0][pos[k]] < GONE and not ends(m[4], k, trig) and any(c in trig and true[c][1] > true[k][1] for c in names) for m in ms for k in names)

    n = len(names)
    born = [TRUE] + [BOUND] * (n - 1)
    rows = [tuple(born[i] if i == g else ABSENT for i in range(n)) for g in range(n)] if apart else [tuple(born)]
    first = close(tuple((r, (0,) * n, NONE, NONE, NONE) for r in rows for _ in range(3)), NONE)
    back, queue = {first: None}, deque([first])
    while queue:
        st = queue.popleft()
        if bad(st):
            path = []
            while back[st]:
                st, act = back[st]
                path.append(act)
            return len(back), path[::-1]
        for act, new in steps(st):
            if new not in back:
                back[new] = (st, act)
                queue.append(new)
    return len(back), None


def case(text, true, false, rule, claim, breaks, apart=False, reads=9):
    lines.append((text, true, false, rule, claim, breaks, apart, reads))


def run(line):
    if isinstance(line, str):
        return None, line
    text, true, false, rule, claim, breaks, apart, reads = line
    n, path = search(true, false, rule, claim, apart, reads)
    good = (path is not None) == breaks
    text += {True: ", machines apart", False: ""}[apart] + {9: "", 0: ", no read"}.get(reads, ", up to %d read" % reads)
    return good, "%s  %-66s %s" % ("ok  " if good else "FAIL", text, "%s in %d steps: %s" % (claim, len(path), "; ".join(path)) if path is not None else "kept in %d states" % n)


TWO = {"K0": (None, 0), "K1": ("K0", 1)}
SIBLINGS = {"K0": (None, 0), "K1": ("K0", 1), "K2": ("K0", 2)}
LINE = {"K0": (None, 0), "K1": ("K0", 1), "K2": ("K1", 2)}
FORK = {"K0": (None, 0), "K1": ("K0", 1), "K2": ("K0", 2), "K3": ("K1", 3)}
FIRST = {"Z0": (None, 0)}
SOURCE = {"Z1": (None, 1)}
CHILD = {"C": ("K0", 1)}
ALL = {"Z0": (None, 0), "C": ("K0", 1), "D": ("K1", 2)}
lines.append("Chains for each place, beside a false first list and false children of two true lists")
for apart in (False, True):
    for text, true in (("one move", TWO), ("two targets of one source", SIBLINGS), ("two moves in a row", LINE)):
        case(text, true, ALL, "chains", "LOST", False, apart)
case("a fork and a further move", FORK, ALL, "chains", "LOST", False)
case("a fork and a further move", FORK, ALL, "chains", "LOST", False, True, 2)
case("each lower place can be ended", FORK, {}, "chains", "STAYS", False, reads=0)
lines.append("One record for the machine")
case("a false first committee", TWO, FIRST, "record", "LOST", True, reads=0)
case("a false source", TWO, SOURCE, "record", "LOST", True, reads=0)
case("a false own list that names the true source", TWO, CHILD, "record", "LOST", True, reads=0)
case("no misled word", SIBLINGS, {}, "record", "LOST", False)
lines.append("Controls")
case("a parent in the first description", TWO, FIRST, "a parent in the first description", "LOST", True, reads=0)
case("ancestors are not tested on hashes", TWO, FIRST, "any ancestor that is claimed", "LOST", True, reads=0)
case("f signatures of dealers", TWO, CHILD, "f signatures", "LOST", True)
case("one misled word to give, beside f reads", TWO, CHILD, "one misled word to give", "LOST", True)
case("the same word alone", TWO, CHILD, "one misled word to give", "LOST", False, reads=0)
case("a store with no dealer of the parent", TWO, {}, "a store with no dealer of the parent", "LOST", True, reads=0)
case("no test of the order", SIBLINGS, {}, "no test of the order", "LOST", True, reads=0)
for rule, text in (("one step", "chains of one step from the own list or its parent"), ("moves from a list with no trigger", "moves from a list with no trigger")):
    case(text, FORK, {}, rule, "STAYS", True, reads=0)
    case("the same loses no key", FORK, {}, rule, "LOST", False, True, 1)
with Pool(4) as pool:
    out = pool.map(run, lines, 1)
ok = [g for g, _ in out if g is not None]
print("\n".join(t for _, t in out))
print("%d of %d checks hold" % (sum(ok), len(ok)))
sys.exit(not all(ok))
