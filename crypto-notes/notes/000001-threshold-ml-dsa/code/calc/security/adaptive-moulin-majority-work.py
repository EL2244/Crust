#!/usr/bin/env python3
"""Work of the Lean reductions for majority and helped Moulin under adaptive corruption, as their definitions evaluate.

Run: python3 adaptive-moulin-majority-work.py
It serves proofs/adaptive-moulin-majority.md (section 10) and lean/GUIDE-moulin.md.
A step is one drawn pair of values, one read of a table, or one entry of a list that is built, walked or tested. A map that is written by
update, and the table of a private oracle, are read in one step, and the last line walks such a table as a chain. Definitions evaluate
strictly and share no value, so both parts of a pair are formed at each read. Section 2 also counts an evaluation that forms only the part
that is read. The forms of section 3 are no Lean definitions: each keeps the searches that its function names.
The counts are read from the definitions in lean/MoulinMajority/Adaptive and lean/MoulinHelped/Adaptive, which each section names.
They are the work at one strategy of the adversary that keeps the caps, so they show a count at which the work has passed a price,
and no earlier count is excluded. Toys run these definitions at small sizes, on numbers in place of transcripts and digests, and must
meet the formulas.
The prices of ML-DSA-65 are the stored ones of margins/tables.out, with a step read as one unit.
"""
import random
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith("| ML-DSA-65, MLWE |")).split("|")
CLASSICAL, QUANTUM = float(row[4]), float(row[5])  # the columns Core and Core, quantum
N, F = 128, 63                                     # a committee, and the falls that it bears
BATCHES = PHASES = 2 ** 64
KEYS, MOVES, CALLS = 2 ** 23, 2 ** 90, 128         # the caps of Sized in Adaptive/Statement.lean; log2 of the calls on bytes
USES = [("point", 0), ("point", 1), ("deal", 0), ("deal", 1)] + [("opening", n) for n in range(32)] + [("rounding", 0), ("online", 0)]
STREAM = 2 ** 21                                   # Use and PairStreams in Static/Model/Task.lean
FORMS = (("six rounds", 0), ("helped, four rounds", 4))
verdict = lambda b: "pass" if b else "WRONG"
control = lambda b: "DID NOT FAIL" if b else "fails, as it must"
print("prices: 2^%.1f classical, 2^%.1f quantum" % (CLASSICAL, QUANTUM))


# 1. Draws. coinLaw (Model/Simulator.lean) draws two tables for a session, and one more for each party, first attempt and round.
def draws(n, rounds):
    return (2 + 32 * rounds * n) * n * n * len(USES) * STREAM


def committees(rounds, price):
    lo, hi = 0.0, 60.0
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if log2(draws(N * 2 ** mid, rounds) * BATCHES) >= price else (mid, hi)
    return hi


print("\n== 1. Pairs of values drawn")
print("form | a session; 2^64 batches, among 128 | the same with 2^23 committees | committees of 128 from which 2^64 batches pass the prices")
for name, rounds in FORMS:
    one, many = log2(draws(N, rounds)), log2(draws(N * KEYS, rounds))
    print("%s | 2^%.2f; 2^%.2f | 2^%.2f; 2^%.2f | 2^%.1f; 2^%.1f" % (name, one, one + 64, many, many + 64, committees(rounds, CLASSICAL), committees(rounds, QUANTUM)))


# 2. Tables as functions. Patch.coins, the same in both forms, defines the new table by reads of the old one. The least party h never
# falls, and the falls come from the top of the dealers, so the stream from h to a dealer b moves at each fall (movePads in Model/Moves.lean).
P, Q = 10007, 7681


def toy_tower(f, use, strict, stored):
    """Gives the reads of the drawn value under one value of the stream from h to the last party that falls, the views that these reads
    form (holds), and whether each patch kept the messages of the parties other than h. A party's points stand in one stream.
    A read names the parts of the pair that it needs, mod P (0) or mod q (1)."""
    rng, count, on = random.Random(f), {"read": 0, "view": 0}, [False]
    parties = list(range(1, 2 * f + 3))
    dealers, h = parties[:-1], 1
    falls = dealers[:-f - 1:-1]
    drawn = {(a, b, u): (rng.randrange(P), rng.randrange(Q)) for a in parties for b in parties for u in ("point", "opening", "rounding")}
    add = lambda x, y, s=1: ((x[0] + s * y[0]) % P, (x[1] + s * y[1]) % Q)
    want = lambda part: (0, 1) if strict else (part,)

    def first(a, b, u, parts):
        count["read"] += on[0] and (a, b, u) == (h, falls[-1], use)
        return drawn[a, b, u]

    def patch(old, named, gone, move):
        def holds(table, i):
            count["view"] += on[0]
            return lambda a, b, u, part: named.get(a if b == i else b, table)(a, b, u, want(part))[part]

        pad_over = lambda i, o, u, part: sum(o(i, j, u, part) if i < j else -o(j, i, u, part) for j in dealers if j != i)
        point = lambda i, o, part: o(i, parties[-1], "point", part)
        speech = lambda table, i: (lambda o: (point(i, o, 0) ** 2 + pad_over(i, o, "opening", 0)) % P)(holds(table, i))
        additive = lambda i, o: (point(i, o, 0) + pad_over(i, o, "rounding", 0)) % P
        share = lambda table, i: additive(i, holds(table, i))
        told = lambda table, i: (lambda o: (additive(i, o) // 3 - point(i, o, 1) + pad_over(i, o, "rounding", 1)) % Q)(holds(table, i))

        def moved(table, u, part, v):
            def read(a, b, w, parts):
                x = table(a, b, w, parts)
                if w == u and part in parts and a == h and b in dealers and b not in gone and b != h:
                    return add(x, (0, v(b)) if part else (v(b), 0), -1)
                return x
            return read

        t2 = lambda a, b, u, parts: add(old(a, b, u, parts), move) if u == "point" and a not in gone else old(a, b, u, parts)
        t3 = moved(t2, "opening", 0, lambda i: speech(old, i) - speech(t2, i))
        t4 = moved(t3, "rounding", 0, lambda i: share(old, i) - share(t3, i))
        t5 = moved(t4, "rounding", 1, lambda i: told(old, i) - told(t4, i))
        new = (lambda a, b, u, parts, kept={z: t5(*z, (0, 1)) for z in drawn}: kept[a, b, u]) if stored else t5
        kept = all(m(old, i) == m(new, i) for i in dealers if i != h and i not in gone for m in (speech, share, told))
        return new, kept

    table, named, right = first, {}, True
    for k, j in enumerate(falls):
        table, kept = patch(table, dict(named), falls[:k], (rng.randrange(1, P), rng.randrange(1, Q)))
        right, named[j] = right and kept, table
    on[0] = True
    table(h, falls[-1], use, want(int(use == "rounding")))
    return count["read"], count["view"], right


BRANCH = {"opening": (3, 2), "rounding": (11, 8)}  # reads of the old table, and views formed, for one read of the new one
tower = lambda f, use: (BRANCH[use][0] ** f, BRANCH[use][1] * (BRANCH[use][0] ** f - 1) // (BRANCH[use][0] - 1))
print("\n== 2. The patch as written")
lazy = lambda f: 3 ** f + 4 * f * 3 ** (f - 1)  # a read mod q takes three such reads of the old table and four mod P, and a read mod P three
meets = lambda stored: all(toy_tower(f, use, True, stored) == (*tower(f, use), True) for f in (1, 2, 3) for use in BRANCH)
print("toy: each patch keeps the messages, and a value takes 3^f reads on the pads of an opening and 11^f on those of the rounding, f = 1 to 3:", verdict(meets(False)))
print("control, each patch stores its table:", control(meets(True)))
meets = lambda stored: all(toy_tower(f, "rounding", False, stored)[::2] == (lazy(f), True) for f in (1, 2, 3, 4))
print("toy that forms only the part that is read, on the pads of the rounding, f = 1 to 4:", verdict(meets(False)))
print("control, each patch stores its table:", control(meets(True)))
searches = N * BATCHES * (BATCHES - 1) // 2  # each view searches the runs up to its session (sessionView, peerRun), summed over the sessions
for use, where in (("opening", "an opening"), ("rounding", "the rounding")):
    reads, views = tower(F, use)
    since = [next((k for k in range(1, F + 1) if log2(tower(k, use)[0]) >= price), None) for price in (CLASSICAL, QUANTUM)]
    print("one value on the pads of %s, after %d falls: 2^%.1f reads%s; one such value in each of 2^64 batches, with the searches of its views: 2^%.1f steps"
          % (where, F, log2(reads), ", which pass the prices from falls %d and %d on" % tuple(since) if all(since) else "", log2(views * searches)))
print("the same value if only the part that is read is formed: 2^%.1f reads; the count on the pads of an opening stays" % log2(lazy(F)))
# World.put (Static/Model/Steps.lean), the state that the proofs name, finds the session of each run by a pass over the tables. World.rewrite
# (Model/Simulator.lean), which the simulator runs, finds it once for a patch.
print("finding the session in the patches of 2^64 batches at %d falls: 2^%.1f steps for each run apart (World.put, which no reduction runs); 2^%.1f once for a patch (World.rewrite)"
      % (F, log2(F * BATCHES * N * BATCHES * BATCHES), log2(F * BATCHES * (N + 3) * BATCHES)))


# 3. Plain forms that store their tables and build the view of a session from the runs of this session alone.
class Walks:
    def __init__(self):
        self.steps = 0

    def whole(self, l):
        self.steps += len(l)
        return l

    def find(self, l, test):
        for x in l:
            self.steps += 1
            if test(x):
                return x

    def at(self, l, k):
        self.steps += k + 1
        return l[k]


def sessions(n, f, b, phases, views, once):
    """Stand.patchAt on each session at each fall, with World.rewrite and Stand.without. For a view, the first form searches all runs for
    each party (peerRun) and the tables for each pair with a fallen end (World.own in World.frozen). The other form passes over the runs
    and searches the tables once for a view."""
    up, online, total = b * (b + 1) // 2, n * (b + phases), 0
    for k in range(f):
        pairs = n * (n - 1) - (n - k) * (n - k - 1)
        view = n * b * b + up if once else n * n * (up - b) + pairs * up
        total += 6 * up + (n * (up - b) + b) + views * (view + b * n * (n + 1) // 2) + b * ((5 + n) * b + online)
        total += n * b + (1 if once else 2 * (n - 1)) * up + online
    return total


def toy_sessions(n, f, b, phases, views, once, indexed):
    w = Walks()
    runs, tables, order = [(s, p) for s in range(b) for p in range(n)], list(range(b))[::-1], list(range(b))
    online = [None] * (n * (b + phases))
    look = (lambda l, x: w.at(l, 0)) if indexed else (lambda l, x: w.find(l, lambda y: y == x))
    for k in range(f):
        gone, j = range(n - k, n), n - k - 1
        for s in order:
            for _ in ("committed", "moved", "coins", "coins.set"):
                w.at(order, s)
            w.find(runs, lambda a: a[0] == s)
            for _ in range(views):
                among = [a for a in w.whole(runs) if a[0] == s] if once else runs
                if once:
                    look(tables, s)
                for p in range(n):
                    look(among, (s, p))
                    for i in range(n):
                        if i != p and (i in gone or p in gone) and not once:
                            look(tables, s)
            for l in (tables, tables, tables, tables, tables, runs, online):
                w.whole(l)
            w.at(order, s), w.find(order, lambda y: y == s)
        for s, p in w.whole(runs):
            for i in range(n):
                if i != p and j in (i, p) and (not once or (p, i) == (j, 0)):
                    look(tables, s)
        w.whole(online)
    return w.steps


def rounds_at_falls(n, f, b, phases, rounds):
    """Stand.patchRound on each transcript at each fall. Stand.sender forms the list of marks once for each round and searches it."""
    marks, tri, total = n * rounds * phases, phases * (phases - 1) // 2, 0
    for k in range(f):
        total += rounds * phases * (rounds * phases + 1)
        for i in [n - k - 1, 0] + list(range(n - k - 1)):
            for r in range(rounds):
                hits = sum(phases * (marks - s * n - i) - tri * rounds * n for s in range(r + 1))
                total += phases * marks * (2 * rounds - r - 1) + hits + phases * (n * b + i + 1) + tri * n
    return total


def last_sender(n, phases, rounds):
    """State.Last at each message: it forms the list of marks for each other signer, up to the first that has not sent."""
    links, total = rounds * phases, 0
    for p in range(n):
        total += (p + 2 if p < n - 1 else p) * (n * links * (links - 1) // 2 + p * links) + links * p * (p + 1) // 2
    return total


def toy_rounds(n, f, b, phases, rounds, indexed):
    w, marks, links = Walks(), [], [(x, r) for x in range(phases) for r in range(rounds)]
    has = (lambda y: w.at([y in marks], 0)) if indexed else (lambda y: w.find(w.whole(marks), lambda z: z == y))
    for d in links:
        for p in range(n):
            all(has((j, d)) for j in range(n) if j != p)
            marks.insert(0, (p, d))
    sent, w.steps = w.steps, 0
    online = [("batch", s, p) for s in range(b) for p in range(n)] + [("phase", x, p) for x in range(phases) for p in range(n)]
    for k in range(f):
        for place, (x, r) in enumerate(links):
            w.at(links, place), w.at(links, place)
            for i in [n - k - 1, 0] + list(range(n - k - 1)):
                has((i, (x, r))), w.find(online, lambda a: a == ("phase", x, i))
                for back in range(1, rounds):
                    has((i, (x, r - back)))
    return w.steps, sent


print("\n== 3. Plain forms that store their tables and read the runs of one session alone")
sizes = [(n, f, b, x) for n, f in ((4, 1), (6, 2), (7, 3)) for b, x in ((2, 3), (5, 4))]
meets = lambda indexed: all(toy_sessions(*s, v, once, indexed) == sessions(*s, v, once) for s in sizes for v in (1, 2) for once in (False, True))
print("toy of the patches of sessions, in both forms at 12 sizes:", verdict(meets(False)))
print("control, runs and tables under an index:", control(meets(True)))
meets = lambda indexed: all(toy_rounds(*s, r, indexed) == (rounds_at_falls(*s, r), last_sender(s[0], s[3], r)) for s in sizes for r in (3, 4))
print("toy of the patches of rounds and of the test for the last sender, at 12 sizes:", verdict(meets(False)))
print("control, marks under an index:", control(meets(True)))
keys = lambda work, terms: (QUANTUM - work - log2(terms)) * 511 / 512 - log2(1.07)  # lossFalls in Adaptive/Statement.lean reaches 1
print("form | searches for a view | patches of 2^64 batches | patches of the rounds of 2^64 phases | test for the last sender | sum | keys from which the sum of the"
      " losses at the quantum price reaches 1, for one and for two advantages")
for name, rounds, once in [(*form, once) for form in FORMS for once in (False, True)]:
    parts = [sessions(N, F, BATCHES, PHASES, 2 if rounds == 4 else 1, once)]  # the helped form builds the view twice
    parts += [rounds_at_falls(N, F, BATCHES, PHASES, rounds), last_sender(N, PHASES, rounds)] if rounds else [0, 0]
    whole = log2(sum(parts))
    print("%s | %s | %s | 2^%.1f | 2^%.1f; 2^%.1f" % (name, "once" if once else "for each party and pair", " | ".join("2^%.1f" % log2(x) if x else "none" for x in parts), whole, keys(whole, 1), keys(whole, 2)))
print("at 2^90 moves, most of them starts that fill the list of runs, and %d falls in each of 2^23 committees, the search that comes before the"
      " test on the committee: 2^%.1f" % (F, log2(F * KEYS * BATCHES * MOVES)))


# 4. The relay on bytes (OnBytes/Model/Reduction.lean and Wire.lean, with the same definitions in both forms).
def has_input(use, mod_q):  # StreamId.input
    return use[0] in ("point", "deal", "rounding") or use[0] == "opening" and not mod_q


def toy_stated(n, f, each, abort, indexed):
    """Each of f hosts starts 'each' batches, takes one reply, may abort, and then all f fall. Gives moves, and the tests of one call of G
    under a shown name on the stated values (HiddenStore.fixed, own)."""
    told = lambda link, i, o: [(link, a, b, u, q) for a, b in ((i, o), (o, i)) for u in USES for q in (0, 1) if has_input(u, q)]
    made, fixed, moves, w = [(i, c) for i in range(f) for c in range(each)], [], 0, Walks()
    for link in made:
        moves += 3 if abort else 2
        fixed += [x for o in range(n) if o != link[0] and abort for x in told(link, link[0], o)]  # Link.discloseKeys
    for j in range(f):  # Link.fixes, on each link before a commit point, closed or not
        for link in made:
            i = link[0]
            for o in range(j, n):
                if i >= j and o != i and j in (i, o):
                    fixed += told(link, i, o) + [(link, a, b, "pad", q) for a, b in ((i, o), (o, i)) for q in (0, 1)]
    w.at(fixed, 0) if indexed else w.find(fixed, lambda x: x == "new")
    return moves, w.steps


def toy_capsules(n, f, each, everyone, indexed):
    """Starts of key generation, by the f hosts that fall or by all hosts, the others first. Gives moves, and the cells that one call of the
    PRF walks in HiddenStore.kemOf, which indexes two lists for each shown encapsulation."""
    hosts = (list(range(f, n)) if everyone else []) + list(range(f))
    made = [(g, h) for g in hosts for _ in range(each) for h in range(n) if h != g]
    w = Walks()
    for c, (g, h) in enumerate(made):
        if min(g, h) < f:
            w.at(made, 0 if indexed else c), w.at(made, 0 if indexed else c)
    return len(hosts) * each, w.steps


STREAMS = 2 * sum(has_input(u, q) for u in USES for q in (0, 1))
stated = lambda n, abort: (n - 1) * (STREAMS + 4 + STREAMS * abort)


def walked(n, f, each, everyone):
    starts = (n - f) * each if everyone else 0  # by the hosts that stand, each with f shown encapsulations
    before, made = starts * (n - 1), (starts + f * each) * (n - 1)
    return f * (n - 1) * starts * (starts - 1) + starts * f * (f + 1) + made * (made + 1) - before * (before + 1)


print("\n== 4. The relay on bytes, among %d hosts, at 2^%d calls" % (N, CALLS))
sizes = [(n, f, e, x) for n, f in ((3, 1), (5, 2), (7, 3)) for e in (1, 3) for x in (False, True)]
meets = lambda indexed: all(toy_stated(*s, indexed) == ((2 + s[3]) * s[1] * s[2], s[1] * s[2] * stated(s[0], s[3])) for s in sizes)
print("toy of the stated values, at 12 sizes:", verdict(meets(False)))
print("control, stated values under an index:", control(meets(True)))
meets = lambda indexed: all(toy_capsules(*s, indexed)[1] == walked(*s) for s in sizes)
print("toy of the scan of encapsulations, at 12 sizes:", verdict(meets(False)))
print("control, an index as one step:", control(meets(True)))
print("moves for a run | stated values for a move | at 2^64 moves | work there | moves from which the work passes the prices")
for what, rate in (("start, reply and abort, with no fall", (N - 1) * STREAMS / 3), ("start and reply, then the fall", stated(N, False) / 2),
                   ("start, reply and abort, then the fall", stated(N, True) / 3)):
    r = log2(rate)
    print("%s | 2^%.2f | 2^%.1f | 2^%.1f | 2^%.1f; 2^%.1f" % (what, r, r + 64, r + 64 + CALLS, CLASSICAL - CALLS - r, QUANTUM - CALLS - r))
print("hosts that start key generations | moves from which the scan of encapsulations passes the price, at the cap r: classical; quantum")
for what, everyone in (("the %d that fall" % F, False), ("all, those that stand first", True)):
    cells = []
    for price in (CLASSICAL, QUANTUM):
        r = next(r / 100 for r in range(3000) if CALLS + log2(walked(N, F, 2 ** (r / 100), everyone)) >= price)
        cells.append("2^%.1f at r = 2^%.1f" % (r + log2(N if everyone else F), r))
    print("%s | %s" % (what, "; ".join(cells)))
print("if the table of the relay's private oracles is walked as a chain (keeps in lean/Common/Oracle.lean), n new calls take n (n - 1) / 2 steps,"
      " which pass the classical price from 2^%.1f calls, with no move" % ((CLASSICAL + 1) / 2))


# 5. The counts of sections 1 to 4 at the sizes of the running example: one committee of 25, for 2^60 batches and phases.
print("\n== 5. Helped Moulin among 25 parties, at 2^60 batches and phases")
print("f | pairs drawn | the patch as written, one value on the pads of an opening; of the rounding, in each batch | the form that stores its tables"
      " | moves from which the relay on bytes passes the prices at 2^%d calls" % CALLS)
for n, f, b in ((25, 8, 2 ** 60), (25, 12, 2 ** 60)):
    written = [log2(tower(f, use)[1] * n * b * (b - 1) // 2) for use in ("opening", "rounding")]
    stores = sessions(n, f, b, b, 2, False) + rounds_at_falls(n, f, b, b, 4) + last_sender(n, b, 4)
    r = log2(stated(n, True) / 3)
    print("%d | 2^%.1f | 2^%.1f; 2^%.1f | 2^%.1f | 2^%.1f; 2^%.1f" % (f, log2(draws(n, 4) * b), *written, log2(stores), CLASSICAL - CALLS - r, QUANTUM - CALLS - r))
