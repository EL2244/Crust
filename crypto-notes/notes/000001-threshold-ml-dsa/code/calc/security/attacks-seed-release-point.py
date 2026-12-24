"""Dealt seeds that cannot wait for all parties: each late honest party brings the release one vote forward (proofs/seed-forms.md).

Run: python3 attacks-seed-release-point.py
A seed should stay hidden until T = 2f + 1 votes, so beside f corrupt parties until f + 1 honest votes. The network
delays j honest parties past the deadline of the set-up, which no form can tell from silence.
  opened:   the seed is P(0) for a polynomial of degree 2f, and the point of a party with no commitment is made public
            (commit, check, and open the absent; escrowed pair keys open it from the shares of its keys).
  left out: each of f + 1 dealers lays its polynomial through the pads of the parties on its list, less the f highest,
            and posts corrections for these. A vote shows its party's pads. The seed hashes all dealings
            (dealings opened one by one).
The move: the corrupt parties take part, collect what is public and the first honest votes, and interpolate.
The judge gives the least number of honest votes at which their value equals the seed.
Ideal: commitments and channels, and in the first form also the dealing, the check and the opening, so that only the
count of points is left. The second form takes the degree and the corrections of Table C, with one list for all dealers.
Control: nobody is late.
"""
import random

from _mldsa65 import interpolate, shake256

P, N, F = 2 ** 127 - 1, 25, 8
CORRUPT, HONEST = range(1, F + 1), range(F + 1, N + 1)


def opened(late, votes, rng):
    poly = [rng.randrange(P) for _ in range(2 * F + 1)]
    point = lambda i: sum(a * i ** e for e, a in enumerate(poly)) % P
    known = [*CORRUPT, *HONEST[:late], *HONEST[late:late + votes]]
    return interpolate(known, [point(i) for i in known], 0, P) == poly[0]


def left_out(late, votes, rng):
    listed, seed, guess = [*CORRUPT, *HONEST[late:]], [], []
    voters = HONEST[late:late + votes]
    for _ in range(F + 1):  # honest dealers, which is the hardest case
        pad = {i: rng.randrange(P) for i in listed}
        base = listed[:-F]
        correction = {i: (interpolate(base, [pad[b] for b in base], i, P) - pad[i]) % P if i not in base else 0 for i in listed}
        seed.append(interpolate(base, [pad[b] for b in base], 0, P))
        known = [*CORRUPT, *voters]
        guess.append(interpolate(known, [(pad[i] + correction[i]) % P for i in known], 0, P))
    return shake256(repr(guess).encode(), 16) == shake256(repr(seed).encode(), 16)


for name, form in (("opened", opened), ("left out", left_out)):
    least = [next(v for v in range(N) if form(late, v, random.Random(f"{late} {v}"))) for late in range(F + 1)]
    print(f"control | {name}, N = 25, nobody late: the seed shows after {least[0]} honest votes")
    print(f"event   | {name}, N = 25, 1 to 8 honest parties late: after {', '.join(map(str, least[1:]))} honest votes")
    assert least == [F + 1 - late for late in range(F + 1)]
