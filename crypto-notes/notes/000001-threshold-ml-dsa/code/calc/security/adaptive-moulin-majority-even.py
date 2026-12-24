#!/usr/bin/env python3
"""Errors on two coordinates of the coin at even T (security/adaptive-attacks-majority.md, section 2, row 86 of 128 of Table 1).

Run:  python3 adaptive-moulin-majority-even.py      (two to three minutes, 5 GB)

Among m = 2f + 2 holders a set J of k = f + 2 survives. Let h1, h2, h3 be the complete symmetric sums of its indices. Errors
x^k - s x^(k-1) fit degree f if h1 = s, and shift one coordinate by the product of the indices, so the coins lie on one line.
Errors x^(k+2) - E x^(k+1) - D x^(k-1) on a second coordinate fit if h3 - E h2 = D, and shift it by the product times h2 - E s.
So each value of h2 gives a line of its own.

Products of indices collide as integers, so it matters which holders the coordinator names. Part 1 searches at the true prime
for sets that put the shift on random points of one line. For two coordinates no such search is in reach, and part 3 is an
estimate for this choice of errors, with no bound on others. A local normal law for three power sums counts the sets on a line.
The chance c that two of them have one product is computed for random sets, and a normal law carries it to sets with fixed
power sums. Then n sets have between n/(1 + n c) and n products, which are taken as random modulo P. Part 2 sets both laws
beside full counts among 32 to 44 holders. The law for c is mostly too low there, and its miss at 86 holders is not bounded.
The first figure of part 3 is charged with the worst misses of part 2.
"""
from math import comb, gcd, log2, pi, prod, sqrt

import numpy as np
from _index_products import P, search, shift

PRIMES = [r for r in range(2, 128) if all(r % d for d in range(2, r))]


def val(j, r):
    return 0 if j % r else 1 + val(j // r, r)


def collide(S, sums):
    """The chance that two sets with the same size and the same first power sums have one product."""
    sizes = (64, 32, 24, 16)        # the difference of exponents of 2, 3, 5 and 7 is read modulo these, which can only raise the chance
    axes = np.meshgrid(*[np.arange(n) * pi / n for n in sizes], indexing="ij", sparse=True)
    angle = lambda j: sum(val(j, r) * a for r, a in zip(PRIMES, axes))
    out = np.ones(sizes)
    for r in [1] + PRIMES[4:]:      # up to 128 no index has two prime factors above 7 but 121
        group = [j for j in S if (j % r == 0 if r > 1 else all(j % s for s in PRIMES[4:]))]
        n = 1 + sum(val(j, r) for j in group if r > 1)
        out = out * sum(prod(np.cos(angle(j) + (val(j, r) * t * pi / n if r > 1 else 0)) ** 2 for j in group) for t in range(n)) / n
    X = np.array([[val(j, r) for r in PRIMES] for j in S], float)
    Y = np.array([[((j - np.mean(S)) / 40) ** e for e in range(sums + 1)] for j in S])
    U, size, _ = np.linalg.svd(X, full_matrices=False)
    U = U[:, size > 1e-9]
    rest = Y - U @ (U.T @ Y)        # the part of the power sums that the product leaves free
    return out.mean() * sqrt(np.linalg.det(Y.T @ Y) / np.linalg.det(rest.T @ rest))


def design(S, k):
    """The integers s, E, D, the weight e and value of 2 p3 - 3 e p2 that the second condition fixes, and the expected sets for each h2."""
    m, V = len(S), np.array([[j, j * j, j**3] for j in S], dtype=float)
    step = V[1:] - V[0]
    assert gcd(*(round(np.linalg.det(step[[a, a + b, a + c]])) for a in range(9) for b in range(1, 9) for c in range(b + 1, 12))) == 12
    mean, cov = V.mean(0) * k, np.cov(V.T, bias=True) * k * (m - k) / (m - 1)       # power sums p1, p2, p3 fill a lattice of index 12
    slope, s = np.linalg.solve(cov[:2, :2], cov[:2, 2]), round(mean[0])
    e = 2 * round(slope[1] / 3 - 1e-6)                                              # even, so that every h2 serves; a tie goes down
    p2 = round(mean[1] + cov[0, 1] / cov[0, 0] * (s - mean[0]))
    p2 += (p2 - s) % 2
    p3 = round(mean[2] + slope @ [s - mean[0], p2 - mean[1]])
    p3 -= (p3 - s) % 6
    wide = 2 * int(4 * sqrt(cov[1, 1] - cov[0, 1] ** 2 / cov[0, 0]))
    at = np.arange(-wide, wide + 1, 2)
    y = np.stack([np.full(len(at), s), p2 + at, p3 + 3 * e // 2 * at], 1) - mean
    due = comb(m, k) * 12 / sqrt((2 * pi) ** 3 * np.linalg.det(cov)) * np.exp(-np.einsum("ui,ij,uj->u", y, np.linalg.inv(cov), y) / 2)
    return s, s + e, (s**3 + 3 * s * p2 + 2 * p3) // 6 - (s + e) * ((s * s + p2) // 2), e, 2 * p3 - 3 * e * p2, due


def rough(n, m):
    """The m indices up to n with the largest prime factors."""
    return sorted(sorted(range(1, n + 1), key=lambda j: (max([1] + [r for r in PRIMES if j % r == 0]), j))[n - m:])


def count(S, k):
    """All sets of k holders of S that meet both conditions, by two lists that meet in the middle."""
    s, E, D, e, fixed, due = design(S, k)
    mark = dict(zip(PRIMES, np.random.default_rng(1).integers(1, 2**62, len(PRIMES)).tolist()))
    code = lambda size, p1, rest: (size << 56) + (p1 << 43) + rest
    halves = []
    for part in (S[0::2], S[1::2]):
        key, name, p2 = np.zeros(1, dtype=np.int64), np.zeros(1, dtype=np.uint64), np.zeros(1, dtype=np.int64)
        for j in part:      # the conditions; a hash of product and p2; p2
            key = np.concatenate([key, key + code(1, j, 2 * j**3 - 3 * e * j * j)])
            name = np.concatenate([name, name + np.uint64((sum(val(j, r) * mark[r] for r in PRIMES) + j * j * 0x9E3779B97F4A7C15) % 2**64)])
            p2 = np.concatenate([p2, p2 + j * j])
        order = np.argsort(key)
        halves.append((key[order], name[order], p2[order], order, part))
    (left, lname, l2, lmask, lpart), (right, rname, r2, rmask, rpart) = halves
    need = (code(k, s, fixed) - right)[::-1]
    a = np.searchsorted(left, need)
    hits = np.searchsorted(left, need, "right") - a
    r = np.repeat(np.arange(len(right))[::-1], hits)
    i = np.repeat(a - np.cumsum(hits) + hits, hits) + np.arange(len(r))
    times, line = np.unique(lname[i] + rname[r], return_counts=True)[1], np.bincount(l2[i] + r2[r]).astype(float)
    sets, pairs = len(r) / due.sum(), (times * (times - 1)).sum() / ((line * (line - 1)).sum() * collide(S, 3))
    slopes, misfits = set(), 0
    for t in np.random.default_rng(2).integers(0, len(r), 20).tolist():
        J = sorted([j for b, j in enumerate(lpart) if lmask[i[t]] >> b & 1] + [j for b, j in enumerate(rpart) if rmask[r[t]] >> b & 1])
        x, y = shift(J, k - 2, k, [(k - 1, s)]), shift(J, k - 2, k + 2, [(k + 1, E), (k - 1, D)])
        slopes.add((sum(j * j for j in J), y * pow(x, -1, P) % P))       # stops if a set does not fit
        misfits += shift(J, k - 2, k + 2, [(k + 1, E), (k - 1, D + 1)]) is None
    assert len(slopes) == len({a for a, _ in slopes}) == len({b for _, b in slopes})    # one line for each h2
    return f"{len(r):,}, {np.count_nonzero(line):,}, {len(times):,}; {sets:.2f}, {pairs:.1f}; {misfits}", sets, pairs


print("1. 86 of 128, one coordinate: random nonzero values modulo P that a fitting set of 44 gives as its shift")
for name, S, samples, targets in (("the 86 holders with the largest prime factors", rough(128, 86), 100000, 100), ("holders 1 to 86", list(range(1, 87)), 70000, 50)):
    parts = [S[r::4] for r in range(4)]
    wanted = [round(11 * np.mean(parts[r]) + 11 * np.mean(parts[r + 1])) for r in (0, 2)]
    bits, found = search(parts, (11,) * 4, wanted, samples, targets, np.random.default_rng(1))
    reached = sum(J is not None and len(set(J)) == 44 and shift(J, 42, 44, [(43, sum(wanted))]) == P - t for t, J in found)
    misfits = sum(J is not None and shift(J, 42, 44, [(43, sum(wanted) + 1)]) is None for _, J in found)
    print(f"{name}, lists of 2^{bits[0]:.1f} and 2^{bits[1]:.1f}: {reached} of {targets}; control, another sum: {misfits} do not fit", flush=True)

print("\n2. Two coordinates, full counts: sets, lines, points; sets and colliding pairs over their laws;"
      " control, of 20 sets that fit modulo P, those that do not fit D + 1")
fewer, closer = 1, 1
for m in (32, 36, 40, 44):
    for n in (m, m * 5 // 4, m * 3 // 2):
        text, a, b = count(rough(n, m), m // 2 + 1)
        fewer, closer = min(fewer, a), max(closer, b)
        print(f"{m} holders among 1 to {n}: {text}", flush=True)
print(f"worst misses: {fewer:.2f} of the expected sets, {closer:.1f} times the expected pairs")

print("\n3. 86 of 128, two coordinates, log2: all sets; gain over the P coins of one line, charged, by the laws, and with no collision")
coins, gain = (lambda n: (P * -np.expm1(-n / P)).sum()), {}
for name, S in (("holders 1 to 86", list(range(1, 87))), ("holders 43 to 128", list(range(43, 129))), ("largest prime factors", rough(128, 86))):
    c, n = collide(S, 3), design(S, 44)[-1]
    gain[name] = [log2(coins(x / (1 + d * x)) / P) for x, d in ((fewer * n, closer * c), (n, c), (n, 0))]
    print(f"{name}: {log2(n.sum()):.1f}, with more than P sets on {(n > P).sum():,} lines; " + ", ".join(f"{x:+.1f}" for x in gain[name]))

# Roots as in adaptive-moulin-majority-survivor-counts.py. With 22 slots 127 parties take part, so the signers are about 1 to 86.
# The holders with large prime factors leave out party 128, so they can sign a batch with two slots.
ORDER = P**4 - 1
best = lambda bound: max(d for d in range(1, bound) if ORDER % d == 0)
assert 128 not in rough(128, 86)
for name, kappa, holders in (("resharing", 0, "largest prime factors"), ("packed batch, 22 slots", 22, "holders 1 to 86"), ("packed batch, 2 slots", 2, "largest prime factors")):
    roots = best(49 * 11 * -(-256 // kappa) * 32 + 3701 * -(-32 // kappa) - 1 if kappa else 2944)
    cell = log2(roots) - 3 * log2(P)
    print(f"{name}, {holders}: {roots:,} roots, a whole line {cell:.1f}, two coordinates " + ", ".join(f"{cell + x:.1f}" for x in gain[holders]))
