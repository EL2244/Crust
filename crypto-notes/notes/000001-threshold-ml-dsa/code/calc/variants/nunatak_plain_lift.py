"""Lemma 1 of proofs/nunatak-plain-cores.md, the range of the lift with a public remainder, on chains with several lines.

Run:  python3 nunatak_plain_lift.py

It runs step 4 of section 1 there on words: the dealers' indices, the chain of additions with complements and shifts, the carry of J through
the middle digits, the dithers and the top. No share, pad or check is played. The chains are those of Table 1 and of the slots in
specs/nunatak-cores.md, leaders, and the chain of _cores.py for each matrix of _cores_matrices.txt, from which all priced rows take theirs.
Each line runs at each b' from 13 to 18 and b2 from b' - 3 to b', the range of the search in _plain_cores.py. In two thirds of the draws all
dealers enter the bits that push the lift furthest toward one end, and D puts the middle digits at the turn. The other draws are uniform.
"""
import sys
from fractions import Fraction
from math import ceil

import numpy as np

from _cores import MATRICES, Q, network

DRAWS, KEEP, rng, bad = 3000, 32, np.random.default_rng(1), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def printed(dealers, inner, lines):
    """A chain as the specification prints it. A minus sign stands for the bar."""
    read = lambda text: [[(-1 if w[0] == "-" else 1, int(w.lstrip("-"))) for w in x.split()] for x in text.split(",") if x]
    return dealers, read(inner), read(lines)


def found(m):
    """The chain of _cores.py: equal columns are added first, then the shared sums."""
    inner, word, at = [], {}, 0
    for i, (_, c) in enumerate(m["cols"]):
        word[i] = at if c == 1 else m["dealers"] + len(inner)
        inner += [[(1, at + j) for j in range(c)]] * (c > 1)
        at += c
    steps, rows = network(m)
    for new, a, x, b, y in steps:
        word[new] = m["dealers"] + len(inner)
        inner.append([(x, word[a]), (y, word[b])])
    return m["dealers"], inner, [[(v, word[i]) for i, v in r.items()] for r in rows]


def run(chain, words, places):
    """The lines on words of this many places. A negative entry complements its word, and a 2 then shifts it."""
    top, words = (1 << places) - 1, list(words)
    add = lambda terms: sum(((words[w] ^ top if c < 0 else words[w]) << abs(c) - 1) & top for c, w in terms) & top
    for terms in chain[1]:
        words.append(add(terms))
    return [add(terms) for terms in chain[2]]


def entries(chain):
    words = list(np.eye(chain[0], dtype=np.int64))
    for terms in chain[1]:
        words.append(sum(c * words[w] for c, w in terms))
    return [sum(c * words[w] for c, w in terms) for terms in chain[2]]


print("1. The gap of one dealer, over all 2^23 words: its value less q / 2^b' times its index")
WORDS = np.arange(2 ** 23, dtype=np.int64)
ENDS, inside = {}, True
for b in range(13, 19):
    gap = ((WORDS - (WORDS >> 10)) << b) - Q * (WORDS >> 23 - b)      # times 2^b'
    inside &= -2 ** b < gap.min() and gap.max() < 2 ** 23
    parts = [np.flatnonzero((WORDS >> 23 - b) % 8 == j) for j in range(8)]      # by the low digits of the index, so that each sum of them comes up
    ENDS[b] = [np.concatenate([p[np.argpartition(s * gap[p], KEEP)[:KEEP]] for p in parts]) for s in (1, -1)]
    print("   b' %d: %.4f to %.4f, inside (-1, %d)" % (b, gap.min() / 2 ** b, gap.max() / 2 ** b, 2 ** (23 - b)))
check("each gap lies in the interval of the proof of Lemma 3 on cores", inside)
del WORDS, gap, parts


def line(chain, r, e, f, b, b2, side):
    """Places outside the range, and under each control; the least room below and above. side: 0 low end, 1 high end, 2 uniform."""
    P, N, cell, zero = int(e[e > 0].sum()), int(-e[e < 0].sum()), 2 ** (23 - b), run(chain, [0] * chain[0], b + 4)[r]
    short = (2 ** (b + 3) - zero) % 2 ** (b + 4) - 2 ** (b + 3)      # n_c of Lemma 3 on cores
    ranges = lambda n: (ceil(P + N * cell - Fraction(n * Q, 2 ** b)), ceil(P * cell + N + Fraction((n - 1) * Q, 2 ** b)))
    B = rng.integers(0, 2 ** 23, (chain[0], DRAWS))
    if side < 2:
        for p in np.flatnonzero(e):
            B[p] = rng.choice(ENDS[b][side ^ int(e[p] < 0)], DRAWS)
    xi = B - (B >> 10)
    I = run(chain, ((-xi % 16) << b) + (B >> 23 - b), b + 4)[r]
    middle = (I >> b - b2) % 2 ** b2
    if side < 2:      # a D whose index turns the middle digits to all zeros or all ones
        aim = (-middle - side) % 2 ** b2 + (rng.integers(0, 16, DRAWS) << b2)
        first, last = -(-(2 * aim - 1) * Q >> b2 + 5), (2 * aim + 1) * Q >> b2 + 5
        D = np.maximum(np.where(rng.integers(0, 2, DRAWS), first, last), 0)
    else:
        D = rng.integers(0, Q, DRAWS)
        D[:4] = 0, 1, Q - 2, Q - 1
    J = ((D << b2 + 5) + Q) // (2 * Q)
    assert side == 2 or (J == aim).all()
    U = rng.integers(0, 15 * (f + 1) + 1, DRAWS)
    x = ((e @ xi) + 16 * D) % Q
    X = x + Q * ((U - x) % 16)      # x modulo q and U modulo 16, since q is 1 modulo 16

    def lift(J):
        w1 = ((I >> b) + (middle + J % 2 ** b2 >> b2) + U + (J >> b2)) % 16
        return (X - Q * w1 + 7 * Q) % (16 * Q) - 7 * Q
    rest = (D << b2 + 4) - J * Q      # the remainder, times 2^b2
    outside = lambda t, k: int(((t < -k[0] << b2) | (t >= Q + k[1] << b2)).sum())
    true, k = (lift(J) << b2) - rest, ranges(short)
    counts = [outside(true, k), outside(lift(J) << b2, k), outside((lift(J + 1) << b2) - rest, k), outside(true, ranges(N)), outside(true, (k[0] - 2, k[1] - 2))]
    return counts, true.min() / 2 ** b2 + k[0], Q + k[1] - true.max() / 2 ** b2, short != N


SPEC = {"f 4": (4, 9, "1 2,4 5,7 8", "10 6 11,9 3 -10,0 -9 11"),
        "f 6": (6, 13, "4 5,6 7,8 9,10 11,12 16,3 13", "14 15 17,2 17 18,1 13 15 -16,0 14 -10 18"),
        "f 8": (8, 17, "0 1,2 3,5 6 7,8 9,14 15 16,20 13,12 22,17 -10", "10 11 21 23,4 19 -20 21,18 23 24,19 22 -24"),
        "f 2, slots": (2, 4, "", "1 2 3,0 -1 3"), "f 3, slots": (3, 6, "0 1,2 3,4 5", "7 8,6 -7"), "f 4, slots": (4, 7, "0 1,2 3,4 5", "8 9 6,7 -8 6"),
        "f 8, slots": (8, 14, "1 2 3,5 6,7 8,9 10,11 12,18 13,15 16", "17 19 20,14 4 13 -20,0 -14 -15 19")}
CHAINS = [("specification, " + name, f, printed(*x)) for name, (f, *x) in SPEC.items()]
CHAINS += [("leaders, f %d" % f, f, (f + 1, [], [[(1, p) for p in range(f + 1)]])) for f in (1, 2, 3, 4, 6, 8, 10, 12)]
for m in sorted(MATRICES, key=lambda m: (m["f"], m["k"], m["dealers"], m["weight"])):
    chain = found(m)
    assert (np.array(entries(chain)).T == [p for p, c in m["cols"] for _ in range(c)]).all()
    CHAINS.append(("matrix, f %d, %d lines, %d dealers, weight %d" % (m["f"], m["k"], m["dealers"], m["weight"]), m["f"], chain))

print("\n2. Each chain: places run, places outside the range, least room below and above in points")
total, places, lines, odd, room = np.zeros(5, dtype=np.int64), 0, 0, 0, []
for name, f, chain in CHAINS:
    got = [line(chain, r, e, f, b, b2, side) for r, e in enumerate(entries(chain)) for b in range(13, 19) for b2 in range(b - 3, b + 1) for side in range(3)]
    total += np.sum([g[0] for g in got], axis=0)
    places, lines, odd = places + DRAWS * len(got), lines + len(chain[2]), odd + sum(g[3] for g in got) // 72
    room.append((min(g[1] for g in got), min(g[2] for g in got)))
    print("   %s: %d, %d, %.2f, %.2f" % (name, DRAWS * len(got), sum(g[0][0] for g in got), *room[-1]), flush=True)
check("%d chains with %d lines: %d of %d places lie outside the range of Lemma 1" % (len(CHAINS), lines, total[0], places), total[0] == 0)
print("   least room over all chains %.2f below and %.2f above; no chain leaves more than %.2f and %.2f" % (*np.min(room, axis=0), *np.max(room, axis=0)))
for name, n in zip(("no remainder in the range", "an index one above that of D", "the sum of the negative entries for the chain's own constant (they differ on %d lines)" % odd, "both ends two points closer"), total[1:]):
    check("control, %s: %d places lie outside" % (name, n), n > 0)
sys.exit(1 if bad else 0)
