#!/usr/bin/env python3
"""The choice of survivors against check C9 of unaided Moulin, up to the key that cannot be loaded (proofs/adaptive-moulin-unaided.md, section 7, "Why six values").

Run: python3 adaptive-moulin-unaided-survivors.py   (about four minutes on four cores, 2 GB)

The parties run the second program of the crate at full size, on the plain engine (see _moulin_unaided_plays.py). A key moves from 2 of 3 to 25 of 48. With three values the move needs
far more runs than a test can make, so C9 is cut to one value, where the number of sets of 25 among 48 is about P. The last lines test the rule (sets) x P^-(values) at other sizes.
The adversary is the coordinator. It holds no party until toss 4 is open, and then 23 new parties fall. A valid key file makes the old committee erase (section 9, step 3), which the play does not run.
"""
from itertools import combinations
from math import comb, exp, log2

import numpy as np
from sympy import discrete_log, primitive_root

from _moulin_unaided_plays import WHOLE, Group, P, Rule, build, each, judge_file, judge_key, judge_secret, lagrange, mul, pack, q, shifted, table

NK, T, N = WHOLE.deal.NK, 25, 48
ONE = build(Rule("six values in C9", ("deal", "C9 = 6 ", "C9 = 1 "), ("layout", "C9 = 6 ", "C9 = 1 ")))
ROOT, POLES = primitive_root(P), [1000 + 7 * k * k for k in range(7)]


def log(x): return discrete_log(P, x % P, ROOT)
def error(j, k): return j * pow(j - POLES[k], -1, P) % P


class Tables:
    """Sums of logarithms of (j - a0) / (j - a1) over all subsets of each half, by size. They serve all runs."""

    def __init__(s, n):
        s.n, s.logs = n, [log((j - POLES[0]) * pow(j - POLES[1], -1, P)) for j in range(1, n + 1)]
        s.half = []
        for part in (s.logs[:n // 2], s.logs[n // 2:]):
            total, size = np.zeros(1, np.int64), np.zeros(1, np.int8)
            for x in part:
                total, size = np.concatenate([total, (total + x) % (P - 1)]), np.concatenate([size, size + 1])
            s.half.append((total, [np.sort(total[size == k]) for k in range(len(part) + 1)]))

    def find(s, t, target):
        """A set of t parties whose product is the element with this logarithm, or None."""
        (all_a, a), (all_b, b) = s.half
        for k in range(max(0, t - len(b) + 1), min(t, len(a) - 1) + 1):
            want = (target - a[k]) % (P - 1)
            hit = np.flatnonzero(b[t - k][np.searchsorted(b[t - k], want) % len(b[t - k])] == want)
            if len(hit):
                x, y = int(np.flatnonzero(all_a == a[k][hit[0]])[0]), int(np.flatnonzero(all_b == want[hit[0]])[0])
                return [j + 1 for j in range(s.n) if (x | y << s.n // 2) >> j & 1]


def play(b, errors=True, search=True, mend=True):
    values, old = b.deal.C9, Group(b, "old", 2, 3)
    old.keygen()
    true, e = judge_secret(old), np.random.default_rng(1).integers(0, P, NK) * errors
    cut = len(pack(np.zeros(NK + values, np.int64), P))
    for runs in range(1, 9):
        new = Group(b, "new %d" % runs, T, N, order=runs)
        s = old.open_reshare([1, 2], new).run(until=2)
        dealt = dict(s.message(2, 1, "dealt"))
        for j in range(1, N + 1):
            delta = np.concatenate([mul(e, error(j, 0)), [error(j, k) * errors for k in range(1, values + 1)]])
            dealt[128 + j] = shifted(dealt[128 + j][:cut], delta) + dealt[128 + j][cut:]
        s.put(2, 1, "dealt", dealt)
        s.run(until=4)
        weight = int(mul(s.memory(0)["deal"].cv[0], e).sum() % P)
        U = TABLES.find(T, log(-weight)) if search else list(range(1, T + 1))
        if U:
            break
    base = [0] + U[:T - 1]
    points = [sum(s.values(4, i, "c9/open") for i in (1, 2)) % P] + [s.values(4, 128 + j, "c9/points") for j in base[1:]]
    for j in set(range(1, N + 1)) - set(U):      # these parties fall, and their lists are moved onto the polynomial of the others
        new[j].corrupt = True
        entry = pack(sum(mul(v, w) for v, w in zip(points, lagrange([(x - j) % P for x in base], P))) % P, P)
        s.put(4, 128 + j, "c9/points", entry)
        s.memory(128 + j)["deal"].listed.own = entry
    if not s.run(lie=lambda rno, to, reply: reply).passed():
        return False, "run %d stops at %s" % (runs, sorted(set(s.aborts.values())))
    new.name = s.out[0]
    miss = mul(e, sum(int(w) * error(j, 0) for j, w in zip(U, lagrange(U, P))) % P)

    def lie(rno, to, reply):
        if "load" in reply and mend:
            size = 8 * len(reply["load"]) // (P - 1).bit_length()
            reply = reply | {"load": shifted(reply["load"], np.concatenate([-miss, np.zeros(size - NK, np.int64)]))}
        return reply
    batch = new.open_batch(U).run(lie=lie)
    if not batch.passed():
        return False, "the batch for the key file stops at %s" % sorted(set(batch.aborts.values()))
    k = new.public
    file = b.party.key_file(new.com, new.name, k.rho, k.t)
    signed = new.sign(U, batch.out[0], sorted(new.coord.batches[batch.out[0]].att), file)
    if not any(judge_file(new.pk, file, x) for x in signed.values()):
        return False, "no key file"
    # From here on the coordinator is honest, and the fallen parties are silent.
    last = each([lambda: sorted(set(new.open_batch(U).run().aborts.values())), lambda: sorted(set(new.open_reshare(U, Group(b, "next", 2, 3, order=20)).run().aborts.values()))])
    held = lambda part, m: sum(mul(getattr(new[j].shares[new.name], part), w) if m == P else getattr(new[j].shares[new.name], part) * w % m for j, w in zip(U, lagrange(U, m))) % m
    return all(last), "valid key file after run %d; a batch stops at %s and a move at %s; the shares of the 25 are true modulo P: %s, and give s1 modulo q: %s" % (
        runs, last[0] or "no check", last[1] or "no check", bool((held("sh", P) == true).all()), judge_key(new.pk, held("sq", q)))


def rate(n, t, trials):
    tables, rng = TABLES if n == N else Tables(n), np.random.default_rng(n)
    return sum(tables.find(t, int(x)) is not None for x in rng.integers(0, P - 1, trials))


def small(p, values, n, t):
    """The number of tuples of weights on which some set of t among n passes, for uniform errors over F_p."""
    rng, found = np.random.default_rng(p), set()
    e = rng.integers(1, p, (values + 1, n))
    for U in combinations(range(n), t):
        at0 = e[:, U] @ np.array(lagrange([j + 1 for j in U], p)) % p
        if at0[0]:
            found.add(tuple(-at0[1:] * pow(int(at0[0]), -1, p) % p))
    return len(found)


TABLES = Tables(N)
words = ("the key cannot be loaded", "the key stays")
table([("event", "one value; errors on all points, and the survivors are chosen after toss 4", lambda: play(ONE), words),
       ("control", "one value; no errors, and the same number of falls", lambda: play(ONE, errors=False, search=False), words),
       ("control", "one value; the loading of the batch for the key file is not mended", lambda: play(ONE, mend=False), words),
       ("control", "six values; the survivors are chosen for the first", lambda: play(WHOLE), words),
       ("control", "one value; the survivors are fixed ahead", lambda: play(ONE, search=False), words)])
print("one value, P = 2^%.1f: runs in which a set passes" % log2(P))
sizes = ((44, 23, 60), (46, 24, 40), (48, 25, 24))
for (n, t, trials), got in zip(sizes, each([lambda x=x: rate(*x) for x in sizes], 3)):
    mean = trials * (1 - exp(-comb(n, t) / P))
    print("  %d of %d, 2^%.1f sets: %d of %d, and %.1f by the rule" % (t, n, log2(comb(n, t)), got, trials, mean))
    assert abs(got - mean) < 3 * mean ** .5
print("more values, small primes: tuples of weights on which a set passes")
for p, values, n, t in ((1009, 1, 10, 7), (101, 2, 12, 7), (101, 3, 16, 9), (31, 3, 12, 7)):
    got = small(p, values, n, t)
    print("  p = %d, %d value(s), %d of %d: %d of %d tuples, for %d sets" % (p, values, t, n, got, p ** values, comb(n, t)))
    assert 0.9 * comb(n, t) < got <= comb(n, t)
