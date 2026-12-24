#!/usr/bin/env python3
"""multiple.py: the least multiple k p that keeps the recombined limbs of a P-521 product from going negative.
The lower bounds come from the signs of the low words; operands that reach them are run through the recombination."""
import random

L, p = 2**58 - 1, 2**521 - 1
P = [L] * 8 + [L >> 1]
# The product as a polynomial in t = 2^58, by powers of t: signs of P0, P1, P2, P01, P12, P02; column c of a part at t^e goes to limb e + 3 c.
PARTS = [dict(P0=1), dict(P01=1, P0=-1, P1=-1), dict(P02=1, P0=-1, P2=-1, P1=1), dict(P12=1, P1=-1, P2=-1), dict(P2=1)]
below = [0] * 9
for e, part in enumerate(PARTS):
    for c in range(3):
        i = e + 3 * c
        below[i % 9] += (1 + i // 9) * sum(s < 0 for s in part.values())
print("low words subtracted, by limb:", below)
least = [-(-n * L // q) for n, q in zip(below, P)]
print("least k with k p_i >= that many times 2^58 - 1, by limb:", least)

PIECES = dict(P0=(0,), P1=(1,), P2=(2,), P01=(0, 1), P12=(1, 2), P02=(0, 2))


def limbs(a, b, k):
    """The recombined limbs: each column of each small product, in Z[u] / (u^3 - 2) with u = t^3, is cut into its low 58 bits and the rest."""
    r = [k * q for q in P]
    for e, part in enumerate(PARTS):
        for name, sign in part.items():
            x, y = ([sum(v[i + 3 * c] for i in PIECES[name]) for c in range(3)] for v in (a, b))
            for c in range(3):
                column, i = sum((1 + (j > c)) * x[j] * y[(c - j) % 3] for j in range(3)), e + 3 * c
                r[i % 9] += sign * (1 + i // 9) * (column & L)
                r[(i + 1) % 9] += sign * (1 + (i + 1) // 9) * (column >> 58)
    value = lambda l: sum(x << 58 * i for i, x in enumerate(l))
    assert (value(r) - value(a) * value(b)) % p == 0
    return r


sparse = lambda **w: [w.get(f"i{i}", 0) for i in range(9)]
assert limbs(sparse(), sparse(), 5) == [5 * q for q in P]
rng = random.Random(1)
for _ in range(200):
    assert min(limbs(*[[rng.randrange(q + 1) for q in P] for _ in "ab"], 0)) >= -4 * L
for limb, a, b in ((0, sparse(i1=1, i5=1), sparse(i4=2, i5=L, i7=L)), (8, sparse(i0=1, i5=1), sparse(i3=2, i5=L, i6=L))):
    show = lambda x: "(" + ", ".join("2^58-1" if w == L else str(w) for w in x) + ")"
    print(f"a = {show(a)}, b = {show(b)}: limb {limb} for k = 3, 4, 5:", [limbs(a, b, k)[limb] for k in (3, 4, 5)])
word = lambda q: rng.choice((0, 0, 0, 1, 2, q, q - 1, rng.randrange(q + 1)))
worst = min(min(limbs([word(q) for q in P], [word(q) for q in P], 5)) for _ in range(3000))
print("k = 5, 3000 sparse operands: least limb", worst)
