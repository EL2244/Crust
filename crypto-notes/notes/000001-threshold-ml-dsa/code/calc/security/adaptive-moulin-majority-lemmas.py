#!/usr/bin/env python3
# Checks two algebraic steps of the adaptive proofs for majority Moulin, each with a control that must fail.
# (1) The step after Lemma 4 of proofs/adaptive-moulin-majority.md: f + 1 roundings add up to one rounding, on the summed dither and f residues.
#     One coordinate at a time, with the true q and P and the parameter set small. Round is step 2 of Lift (specs/moulin-signing.md, section 4.2), by division.
#     Each dither is a normal draw cut to an integer, with 1/(f + 1) of the nominal variance, where the specification has a chain of draws.
#     In a second series each dither is moved so that its residue is the largest or the least one.
# (2) The count in the proof of Lemma 14(c) of proofs/adaptive-moulin-majority-ahead.md, new role: given the secret and |C'| < f' rows of a symmetric polynomial,
#     a further row is free in f' + 1 - |C'| dimensions, and at |C'| = f' it is fixed. Ranks modulo 10007, for one coordinate with no blinding value.
# Run: python3 adaptive-moulin-majority-lemmas.py
import random

q = 8380417
P = 240 * q * 2**13 + 1
random.seed(7)


def centre(x, m):
    x %= m
    return x - m if x > m // 2 else x


def residue(lift, x, e):
    return centre(-q * (lift * x % P) - e, P)


def rounded(lift, x, e):
    return (q * (lift * x % P) + e + P // 2) // P % q


holds = control = edge = 0
for _ in range(20000):
    (lift, width), f = random.choice([(196608, 11432), (49152, 1810)]), random.choice([1, 2, 8, 33, 63])
    xs = [random.randrange(P) for _ in range(f + 1)]
    es = [int(random.gauss(0, width * P / (f + 1) ** 0.5)) for _ in range(f + 1)]
    total = sum(rounded(lift, x, e) for x, e in zip(xs, es)) % q
    residues = sum(residue(lift, x, e) for x, e in zip(xs[:f], es))
    holds += total == rounded(lift, sum(xs) % P, sum(es) + residues)
    control += total == rounded(lift, sum(xs) % P, sum(es))
    ends = [random.choice([-1, 1]) * (P // 2) for _ in xs]
    es = [e + residue(lift, x, e) - r for x, e, r in zip(xs, es, ends)]
    total = sum(rounded(lift, x, e) for x, e in zip(xs, es)) % q
    edge += [residue(lift, x, e) for x, e in zip(xs, es)] == ends and total == rounded(lift, sum(xs) % P, sum(es) + sum(ends[:f]))
print("rounding identity: %d of 20000, and %d of 20000 with residues at the ends, %s; control with no residues: %d of 20000, %s"
      % (holds, edge, "pass" if holds == edge == 20000 else "FAIL", control, "fails on the rest, as wanted" if control < 10000 else "DID NOT FAIL"))

p = 10007


def rank(rows):
    rows, r = [x[:] for x in rows], 0
    for c in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inverse = pow(rows[r][c], -1, p)
        rows[r] = [x * inverse % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                k = rows[i][c]
                rows[i] = [(x - k * y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


for f in (1, 2, 3, 4):
    places = [(k, l) for l in range(f + 1) for k in range(l + 1)]

    def row(j):  # the coefficients of M(j, Y) as linear forms in the symmetric coefficients
        return [[(pow(j, k, p) if l == y else 0) + (pow(j, l, p) if k == y != l else 0) for k, l in places]
                for y in range(f + 1)]

    free = []
    for c in range(f + 1):
        known = [[int(x == (0, 0)) for x in places]] + sum((row(v) for v in range(1, c + 1)), [])
        free.append(rank(known + row(c + 1)) - rank(known))
    good = free[:f] == [f + 1 - c for c in range(f)]
    print("f' = %d: free dimensions %s, %s; control at |C'| = f': %s"
          % (f, free, "pass" if good else "FAIL", "fixed, as wanted" if free[f] == 0 else "DID NOT FAIL"))
