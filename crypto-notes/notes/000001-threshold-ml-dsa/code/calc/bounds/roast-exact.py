"""Sessions that open before one ends under ROAST's rule (proofs/lower-bounds/robust.md, sections 3 and 4), by formula,
by runs of the schedules and by a search of all sequences of left-out sets in small groups; and the lemma on rules with coins.

Run:  python3 roast-exact.py              prints the tables and checks each printed figure (about two minutes)
      python3 roast-exact.py --controls   takes away a round, the lies or the haste, or changes a constant; each check must then fail

Parties are bits of a mask. A schedule is the first list (None: all parties owe a first message) and the sets held in turn.
"""
import random
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

import numpy as np

sys.setrecursionlimit(100000)
CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        failed.append(name)


def ctl(true, wrong):
    return wrong if CONTROLS else true


def mask(parties):
    return sum(1 << p for p in parties)


# ---- formulas


def cap(n, t, r):
    return comb(n - t + min(r, t), n - t)


def loss(a, w):
    """The triangle has w - i + 1 cells of size binom(a - 2 + i, i). The 2w - 1 largest and two single sessions are kept."""
    if w <= 1:
        return 0
    cells = sorted((comb(a - 2 + i, i) for i in range(w + 1) for _ in range(w - i + 1)), reverse=True)
    return sum(cells[2 * w - 1:]) - 2


def exact(n, t, r, first):
    """Part (b) and the proposition, for R <= T and a first list of the given length."""
    return cap(n, t, r) - loss(n - t, n - t + r - first)


# ---- schedules


def walk(ground, k):
    """The k-subsets of ground. V follows U if the first element of their symmetric difference lies in V."""
    return [sum(c) for c in combinations([1 << p for p in ground], k)][::-1]


def schedule_owing(n, t, r):
    return None, walk(range(n - t + min(r, t)), n - t)


def schedule_free(n, t, r, first):
    """Part (b) and the proposition. The first list is 0 .. first - 1, and B, E, C are as in the proof."""
    a, r = n - t, min(r, t)
    w = a + r - first
    if w <= 1:
        y = list(range(r)) + [first if w == 1 else a + r - 1] + list(range(r, a + r - 1))
        return mask(range(first)), walk(y, a)[1:]
    b, e, c = list(range(a)), list(range(a, first)), list(range(first, n))
    h = max(k for k in range(1, w + 1) if k * (k + 1) // 2 <= 2 * w - 1)
    rows = [k + (k <= 2 * w - 1 - h * (h + 1) // 2) for k in range(1, h + 1)]  # cells of each row, earliest row first
    extra = [rows[0] - 1] + [x - 2 for x in rows[1:]]
    need, side = sum(extra) // 2, [0] * h  # side 0: the centre lies in B and the leaves in C
    for k in sorted(range(h), key=lambda k: -extra[k]):
        if extra[k] <= need:
            side[k], need = 1, need - extra[k]
    assert need == 0
    fresh, cells = [iter(b), iter(c)], []
    pair = [next(fresh[0]), next(fresh[1])]
    for k in range(h):
        if k:
            pair[side[k]] = next(fresh[side[k]])
        for j in range(rows[k]):
            if j:
                pair[1 - side[k]] = next(fresh[1 - side[k]])
            cells.append((k, pair[side[k]], pair[1 - side[k]]))
    held = [mask(b)]
    for i, (k, centre, leaf) in enumerate(cells):
        later = {x[2] if x[0] == k else x[1] for x in cells[i + 1:]}
        ground = [p for p in b + c if p not in later | {centre, leaf}][:a - 2 + w - len(later)]
        held += [u | mask([centre, leaf]) for u in walk(ground, a - 2)]
    return mask(range(first)), held + common_rows(a, w, b + c, e)


def common_rows(a, w, core, e):
    return [u | 1 << p for i, p in enumerate(e) for u in walk((core + e[:i])[:a + w + i], a - 1)]


def schedule_cycle(n, t, r):
    """For R > T and a first list of T: cells along a cycle through B and C, less the sessions that would end too early."""
    a = n - t
    w = a + r - t
    ring = [p for i in range(a) for p in (t + i, i)]
    edges = [mask([ring[k], ring[(k + 1) % (2 * a)]]) for k in range(2 * a)]
    ends = [mask(range(t, n)), mask(range(a))]
    cells = [[] for _ in edges]
    for u in walk(ring, a):
        if u not in ends:
            cells[max(k for k, x in enumerate(edges) if u & x == x)].append(u)
    order = list(ends)
    for k, cell in enumerate(cells):
        rank = ring[:k] + ring[:k + 1:-1]
        order += sorted(cell, key=lambda u: [u >> p & 1 for p in rank])
    kept, run = [], []  # from the end; run[j][p] is where the stretch in which p is held from kept[j] on stops
    for u in reversed(order):
        at, members = len(kept) - 1, [p for p in ring if not u >> p & 1]
        for _ in range(w):
            at = min(run[at][p] for p in members) if at >= 0 else at
        if at < 0:
            run.append({p: (run[-1][p] if run else -1) if u >> p & 1 else len(kept) for p in ring})
            kept.append(u)
    assert kept[:-3:-1] == ends
    return mask(range(t)), kept[-2::-1] + common_rows(a, w, ring, list(range(a, t)))


def schedule_gray(f, radices):
    """The walk of Theorem 2, with the smallest radix on top."""
    n, radices = 3 * f + 1, sorted(radices)
    rest = iter(range(f, n))
    pools = [[l] + [next(rest) for _ in range(x - 1)] for l, x in enumerate(radices)]
    codes = [[]]
    for x in radices:
        codes = [c + [d] for i, c in enumerate(codes) for d in (range(x - 1, -1, -1) if i % 2 else range(x))]
    always = mask(range(len(radices), f))
    return mask(range(2 * f + 1)), [always | mask(pools[l][d] for l, d in enumerate(c)) for c in codes]


# ---- runs


def play(n, t, r, first, held, liars=0, rushing=0, batches=False, seed=1):
    """One answer at a time, in a random order. Returns the sessions that open before one ends.
    liars: parties 0 .. liars - 1 lie in the last round of a session in which they stand first, and are named when it is whole.
    rushing: parties 0 .. rushing - 1 answer before all others.
    batches: all answers that are due and not held arrive together."""
    rng = random.Random(seed)
    owed, sessions, free, named, ready, u = [[] for _ in range(n)], [], set(range(n)), set(), [], 0

    def ask(s, members):
        for p in members:
            if not owed[p] and not u >> p & 1:
                ready.append(p)
            owed[p].append(s)
            free.discard(p)

    def opens(members):
        sessions.append([members, 1, len(members)])
        ask(len(sessions) - 1, members)

    def ends(p, s):
        """Takes the answer of p for session s, which has left owed[p]."""
        if not owed[p] and p not in named:
            free.add(p)
        if s is None:
            return False
        members = sessions[s][0]
        sessions[s][2] -= 1
        if sessions[s][2] == 0:
            if sessions[s][1] < r:
                sessions[s][1:] = sessions[s][1] + 1, len(members)
                ask(s, members)
            elif members[0] < liars:
                named.add(members[0])
                free.discard(members[0])
            else:
                return True
        return False

    if first is None:
        ask(None, range(n))
    else:
        opens([p for p in range(n) if first >> p & 1])
    for phase in range(1 << 60):
        u = held[phase] if phase < len(held) else 0
        ready[:] = [p for p in range(n) if owed[p] and not u >> p & 1]
        while len(free) < t:
            if batches:
                due = [(p, s) for p in ready for s in owed[p]]
                for p in ready:
                    owed[p] = []
                ready.clear()
            else:
                i = min(range(len(ready)), key=ready.__getitem__) if rushing else 0
                i = i if ready[i] < rushing else rng.randrange(len(ready))
                p = ready[i]
                due = [(p, owed[p].pop(rng.randrange(len(owed[p]))))]
                if not owed[p]:
                    ready[i] = ready[-1]
                    ready.pop()
            if any([ends(*x) for x in due]):
                return len(sessions)
        assert batches or len(free) == t
        opens(sorted(free))


def opened(n, t, r, first, held):
    """The same count up to the end of the schedule, phase by phase on arrays. A round ends in the first phase
    by which each party of the list has been free to answer."""
    out = np.array(([] if first is None else [~first & (1 << n) - 1]) + held, dtype=np.int64)
    m = len(out)
    assert first is None or held[0] & ~first == 0, "a party that owes nothing cannot be held"
    assert all(bin(u).count("1") <= n - t for u in held)  # fewer than N - T only if answers arrive in batches
    inside = [(out >> p & 1) == 0 for p in range(n)]
    index = np.arange(m + 1, dtype=np.int32)
    release = [np.minimum.accumulate(np.where(np.append(x, True), index, m)[::-1])[::-1].astype(np.int32) for x in inside]
    at = index[1:]
    for _ in range(r):
        end = np.zeros(m, dtype=np.int32)
        for p in range(n):
            np.maximum(end, release[p][at] * inside[p], out=end)
        at = end
    return int(at.min())


def search(n, t, r, first, prune):
    """The longest sequence of left-out sets in which the sets after each one fall into at most r stretches of parties
    outside it, over all sequences, built from the end. For each set that can still be put in front, the state holds
    the stretches that it needs and the parties that can extend the earliest of them. prune: cut branches by part (a)."""
    a = n - t
    heads = [] if first is None else [mask(range(first, n)), mask(range(a))]
    alike = [p for p in range(1, n) if all((u >> p & 1) == (u >> p - 1 & 1) for u in heads)]
    best, seen = [0], {}

    def before(state, v):
        new = []
        for u, k, common in state:
            if common & v:
                new.append((u, k, common & v))
            elif k < r and v & ~u:
                new.append((u, k + 1, v & ~u))
        return tuple(new)

    def go(state, length, used):
        if heads and ([x[0] for x in state[:2]] != heads or not before(state[:1], heads[1])):
            return
        best[0] = max(best[0], length + len(heads))
        room = len(state)
        if prune and length:  # sets with at most j stretches left for what comes before, and the set in front, number binom(a + j, j) at most
            room = min([room] + [comb(a + j, j) - 1 + sum(k <= r - j for _, k, _ in state) for j in range(1, r + 1)])
        if length + room <= best[0] or seen.get(state, -1) >= length:
            return
        seen[state] = length
        steps = [(before(state, v), used | v) for v, _, _ in state[len(heads):]
                 if all((used | v) >> p - 1 & 1 or not v >> p & 1 for p in alike)]  # unused parties of one kind enter in order
        for s, now in sorted(steps, key=lambda x: sum(k - r - 1 for _, k, _ in x[0])):
            go(s, length + 1, now)

    go(tuple((u, 0, 0) for u in heads + [u for u in walk(range(n), a) if u not in heads]), 0, 0)
    return best[0]


less = ctl(0, 1)  # the controls run each schedule on sessions with one round fewer

print("1. The counts")
for t, n, r in [(5, 7, 4), (3, 5, 3), (17, 25, 3), (67, 100, 3), (17, 25, 10), (17, 25, 11), (17, 25, 12), (17, 25, 17), (17, 25, 19), (67, 100, 19)]:
    print(f"   {t} of {n}, {r} rounds: cap {cap(n, t, r):,}; first list of {t}: {'' if r <= t else 'at least '}{exact(n, t, min(r, t), t):,};"
          f" cheaters alone {sum(comb(n - t, j) for j in range(r + 1)):,}")
check("caps 15, 165, 7,140, 125,970, 1,081,575 and 7.6e13",
      [cap(n, t, r - ctl(0, 3)) for t, n, r in [(5, 7, 4), (17, 25, 3), (67, 100, 3), (17, 25, 12), (17, 25, 19), (67, 100, 19)]]
      == [15, 165, 7140, 125970, 1081575, 76360380541900])
check("the loss is 0, 1 and a + 1 at w = 1, 2, 3", all([loss(a, w + less) for w in (1, 2, 3)] == [0, 1, a + 1] for a in range(3, 40)))
check("first list of 17 among 25: 125,961 for 12 rounds, 1,080,812 for 17", [exact(25, 17, r, ctl(17, 18)) for r in (12, 17)] == [125961, 1080812])
check("the triangle sums to the cap", all(sum((w - i + 1) * comb(a - 2 + i, i) for i in range(w + 1)) == comb(a + w + less, a)
                                          for a in range(2, 40) for w in range(40)))
check("at N = 3f + 1 the loss is under a twentieth of the cap, for f up to 42",
      all(ctl(20, 22) * loss(f, r - f - 1) < comb(f + r, f) for f in range(2, 43) for r in range(1, 2 * f + 2)))
check("and under a thousandth from f = 8",
      all(1000 * loss(f, r - f - 1) < comb(f + r, f) for f in range(ctl(8, 7), 43) for r in range(1, 2 * f + 2)))
check("lists of any length, 19 rounds among 25: at most 1,739,375", sum(comb(25, j) for j in range(25 - 19 + less, 9)) == 1739375)
check("all lists of 17 or more among 25 are fewer than twice the lists of 17", sum(comb(25, j) for j in range(ctl(9, 10))) < 2 * comb(25, 8))

print("\n2. Runs, one answer at a time and on arrays")
small = [(n, t, r) for n in range(3, 12) for t in range((n + 1) // 2, n) for r in range(2, t + 1)]
check(f"all owe at the start: the cap, at {len(small)} sizes to 11 parties",
      all(play(n, t, r - less, *schedule_owing(n, t, r)) == opened(n, t, r - less, *schedule_owing(n, t, r)) == cap(n, t, r) for n, t, r in small))
lists = [(n, t, r, l) for n, t, r in small for l in range(t, n + 1)]
check(f"all free at the start: the count of part (b) or the proposition, in {len(lists)} cases, with w up to 5",
      all(play(n, t, r - less, *schedule_free(n, t, r, l)) == opened(n, t, r - less, *schedule_free(n, t, r, l)) == exact(n, t, r, l) for n, t, r, l in lists))
check("the same on arrays at a of 2a with w rounds, for a up to 9",
      all(opened(2 * a, a, w - less, *schedule_free(2 * a, a, w, a)) == exact(2 * a, a, w, a) for a in range(2, 10) for w in range(2, a + 1)))
check("a first list of N or N - 1 parties and T + 1 rounds: one more than the sets of T",
      all(play(n, t, t + 1 - less, mask(range(n)) & ~out, walk(range(n), n - t)) == comb(n, t) + 1
          for t, n in [(3, 5), (5, 7), (7, 10)] for out in (0, 1 << t - 1)))
check("165 at 17 of 25 and 7,140 at 67 of 100 in three rounds, from a first list of T",
      [play(n, t, 3 - less, *schedule_free(n, t, 3, t)) for t, n in [(17, 25), (67, 100)]] == [165, 7140])
check("3 of 5 in three rounds: 10 if all owe, 9 if nobody does",
      [play(5, 3, 3 - less, *s) for s in (schedule_owing(5, 3, 3), schedule_free(5, 3, 3, 3))] == [10, 9])
check("25 parties, 12 rounds: 125,970 if all owe, 125,961 from a first list of 17",
      [opened(25, 17, 12 - less, *s) for s in (schedule_owing(25, 17, 12), schedule_free(25, 17, 12, 17))] == [125970, 125961])
check("25 parties, 17 rounds: 1,081,575 and 1,080,812",
      [opened(25, 17, 17 - less, *s) for s in (schedule_owing(25, 17, 17), schedule_free(25, 17, 17, 17))] == [1081575, 1080812])
check("25 parties, 19 rounds, first list of 17, cells along a cycle: 1,081,362", opened(25, 17, 19 - less, *schedule_cycle(25, 17, 19)) == 1081362)

long_walk = lambda n, t, r: sorted(u for j in range(max(0, n - r), n - t + 1) for u in walk(range(n), j))  # party n - 1 comes first
check("answers in batches, lists of all free parties, R > T: every set of N - R to N - T parties, 1,739,375 at 25",
      all(play(n, t, r - less, None, long_walk(n, t, r), batches=True) == len(long_walk(n, t, r)) for t, n in [(3, 4), (5, 7), (7, 10)] for r in range(t + 1, n + 1))
      and opened(25, 17, 19 - less, None, long_walk(25, 17, 19)) == 1739375)

check("answers in batches, 3 of 5 in three rounds from a first list of 3: 10",
      play(5, 3, 3 - less, 7, [mask(x) for x in [[0], [0, 3], [2], [0, 2], [2, 3], [1], [1, 2], [0, 1], [1, 3]]], batches=True) == 10)

print("\n3. A search of all sequences of sets")
plain = [(4, 2, 2, None), (5, 3, 2, None), (5, 3, 3, None), (6, 4, 2, None), (6, 3, 2, None), (4, 2, 2, 2), (5, 3, 2, 3), (5, 3, 3, 3),
         (5, 3, 3, 4), (6, 3, 2, 3), (6, 4, 4, 4), (4, 2, 3, 2), (5, 3, 4, 3), (5, 3, 4, 5)]
pruned = [(6, 4, 3, 4), (6, 3, 3, 3), (6, 3, 3, 4), (6, 3, 3, 5), (7, 5, 4, 5), (7, 5, 5, 5), (7, 4, 3, 4)]
found = [(x, search(*x, prune=x in pruned)) for x in plain + pruned]
for (n, t, r, l), v in found:
    print(f"   {t} of {n}, {r} rounds, {'all owe' if l is None else f'first list of {l}'}: search {v}, cap {cap(n, t, r)}"
          + (", cut by part (a)" if (n, t, r, l) in pruned else ""))
check("up to T rounds the search meets the theorem and the proposition",
      all(v == (cap(n, t, r) if l is None or CONTROLS else exact(n, t, r, l)) for (n, t, r, l), v in found if r <= t))
check("past T rounds it stays within part (a)", all(v <= cap(n, t, r) + ctl(l > t, 0) for (n, t, r, l), v in found if r > t))

print("\n4. Cheaters")
check("cheaters alone, who answer first: the sum of binom(f, j), 93 and 256 at 17 of 25",
      all(play(n, t, r, None, [u for u in sorted(range(1 << f), key=lambda u: [u >> p & 1 for p in range(f)])
                                               if f - bin(u).count("1") <= r], rushing=ctl(f, 0), seed=s) >= sum(comb(f, j) for j in range(r + 1))
          for t, n, f, r in [(3, 5, 2, 2), (5, 7, 2, 4), (7, 10, 3, 2), (9, 13, 3, 2), (17, 25, 8, 3), (17, 25, 8, 8)] for s in range(3))
      and [sum(comb(8, j) for j in range(r + 1)) for r in (3, 8)] == [93, 256])
check("tests on whole rounds, three rounds, all owe: 10, 35, 495 and 66,045",
      [play(n, t, 3, *schedule_owing(n, t, 4), liars=ctl(n - t, 0)) for t, n in [(3, 5), (7, 10), (17, 25), (67, 100)]] == [10, 35, 495, 66045])

print("\n5. The walk of Theorem 2 among 25 parties")
gray = [([2] * 4 + [3] * 4, 12), ([3] * 7 + [4], 19), ([2] * 5 + [3] * 3, 11), ([2] * 3 + [4] * 4, 15), ([3] * 6, 12)]
ran = [(play(25, 17, r, *schedule_gray(8, x)), play(25, 17, sum(x) - len(x) - 1, *schedule_gray(8, x))) for x, r in gray]
for (x, r), (full, short) in zip(gray, ran):
    print(f"   radices {x}: product {prod(x):,}; {r} rounds: {full:,} open; {sum(x) - len(x) - 1} rounds: {short:,}")
check("each walk opens its product of sessions after the first, and ends early with a round fewer than the radices ask",
      all(ctl(full, short) > prod(x) >= short for (x, r), (full, short) in zip(gray, ran)))

print("\n6. Rules with coins, at f = N - T")


def best_rule(n, f, draws, reveal):
    """The least mean of failed sets over all rules, against a uniform draw of the cheaters. Coins cannot beat it."""
    @lru_cache(None)
    def left(draws):
        totals = []
        for out in walk(range(n), f):
            parts = {}
            for c in draws:
                parts.setdefault(reveal(c, out), []).append(c)
            if None in parts or len(parts) > 1:
                totals.append(sum(len(x) + left(tuple(x)) for shown, x in parts.items() if shown is not None))
        return min(totals)
    return Fraction(left(tuple(draws)), len(draws))


def first_of(u, among):
    def reveal(c, out):
        shown = mask([p for p in range(among) if not out >> p & 1][:u])
        return shown if shown & c else None
    return reveal


games = [(n, f, u) for n, f in [(4, 1), (7, 2)] for u in (1, 2, 3)] + [(10, 3, 1), (10, 3, 2)]
check("the best rule against the first draw loses (binom(f + u, u) - 1)/2, in eight games up to 7 of 10",
      all(best_rule(n, f, walk(range(f + u), f), first_of(u, f + u)) == Fraction(comb(f + u, u) - ctl(1, 0), 2) for n, f, u in games))
grouped = [best_rule(3 * f + 1, f, [mask(x) for x in product(*[range(3 * i, 3 * i + 3) for i in range(f)])],
                     lambda c, out: (c & ~out & -(c & ~out)) or None) for f in (1, 2, 3)]
print(f"   one cheater in each group of three, f = 1, 2, 3: the best rule loses {[round(float(x), 3) for x in grouped]}")
check("which is 2f/3 or more", all(x >= Fraction(ctl(2, 3) * f, 3) for f, x in zip((1, 2, 3), grouped)))
check("17 of 25: 5.3 for names, 22 for pairs, 540,787 with no finding",
      [round(8 * (1 - 1 / (25 // ctl(8, 9))), 1)] + [Fraction(comb(8 + u, u) - 1, 2) for u in (2, 17)] == [5.3, 22, 540787])
check("17 of 25, with no coins: at most 8 for names and 44 for pairs", [comb(ctl(8, 9) + u, u) - 1 for u in (1, 2)] == [8, 44])

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
