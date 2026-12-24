#!/usr/bin/env python3
"""The sum of Section 4 at a toy size: commitments, Split, the verifier and the merge.

Vectors over R = Z[X]/(X^d + 1) are integer arrays whose last axis holds the d coefficients."""

import hashlib
import random
from math import gcd

import numpy as np

# degree, rank, rows of B_0, tag digits, classes in a sum, norm bound
d, r, r0, L, N, beta = 8, 3, 3, 4, 48, 2
g = 2 * N * beta + 1
q = g * g
while not (q % 8 == 5 and all(q % i for i in range(3, int(q**0.5) + 1, 2))):
    q += 1

rng = np.random.default_rng(1)
random.seed(2)
products = 0  # matrix-vector products so far


def uniform(*shape):
    return rng.integers(0, q, shape).astype(object)


def small(rows):
    return rng.integers(-beta, beta + 1, (rows, d)).astype(object)


def extreme(rows):
    """Coefficients of size exactly beta, the worst case for rounding."""
    return beta * (2 * rng.integers(0, 2, (rows, d)) - 1).astype(object)


B = [uniform(r0, r, d)] + [uniform(r, r, d) for _ in range(L)]
ZERO = np.zeros((r, d), dtype=object)


def shift(a, u):
    """X^u a."""
    u %= 2 * d
    sign = -1 if u >= d else 1
    u %= d
    return sign * np.concatenate([-a[..., d - u :], a[..., : d - u]], axis=-1)


def times(M, k):
    """The product M k modulo q."""
    global products
    products += 1
    return sum(shift(M[:, j], u) * int(k[j, u]) for j in range(r) for u in range(d)) % q


def centre(a):
    return (a + q // 2) % q - q // 2


def norm(a):
    return max(abs(int(x)) for x in a.flat)


def cls(c):
    """The class c_0, as a dictionary key."""
    return tuple(c[0].flat)


def name(c):
    return tuple(x for block in c for x in block.flat)


def tag(c0):
    digest = hashlib.sha256(repr(tuple(c0.flat)).encode()).digest()
    return tuple(x % (2 * d) for x in digest[:L])


def commit(k, e0=None, noise=small):
    c0 = (times(B[0], k) + (noise(r0) if e0 is None else e0)) % q
    return [c0] + [(times(B[l], k) + g * shift(k, u) + noise(r)) % q for l, u in enumerate(tag(c0), 1)]


def valid(c, k):
    residues = [c[0] - times(B[0], k)]
    residues += [c[l] - times(B[l], k) - g * shift(k, u) for l, u in enumerate(tag(c[0]), 1)]
    return norm(k) <= beta and all(norm(centre(e)) <= beta for e in residues)


def dec(y):
    """Maps g a + b to a, for |a|, |b| <= N beta, and fails on anything else."""
    y = centre(y)
    a = (y + g // 2) // g
    return a if norm(a) <= N * beta else None


def divide(y, u, v):
    """y / (X^u - X^v) in R, or None. If X^w has order 2h, then (X^w - 1)(1 + X^w + ... + X^(w(h-1))) = -2."""
    w = (u - v) % (2 * d)
    z = -sum(shift(y, w * i - v) for i in range(d // gcd(w, 2 * d)))
    return None if any(x % 2 for x in z.flat) else z // 2


def solve(us, P):
    """The K_v in R with sum_v X^(v j) K_v = P_j for all j, or None, by the Bjorck-Pereyra algorithm.
    Every intermediate value lies in R if the solution does."""
    P, n = list(P), len(us)
    for k in range(n - 1):
        for i in range(n - 1, k, -1):
            P[i] = P[i] - shift(P[i - 1], us[k])
    for k in range(n - 2, -1, -1):
        for i in range(k + 1, n):
            P[i] = divide(P[i], us[i], us[i - k - 1])
            if P[i] is None:
                return None
        for i in range(k, n - 1):
            P[i] = P[i] - P[i + 1]
    return P


def descend(T, P0, l, atoms):
    """Steps 1 to 5 of Split."""
    if len(T) == 1:
        atoms[cls(T[0])] = P0
        return True
    if l > L:
        return False
    parts = {}
    for c in T:
        parts.setdefault(tag(c[0])[l - 1], []).append(c)
    us = sorted(parts)
    C = {v: sum(c[l] for c in parts[v]) for v in us}
    P = [P0]
    for j in range(len(us) - 1):
        P.append(dec(sum(shift(C[v], v * j) for v in us) - times(B[l], P[j])))
        if P[-1] is None:
            return False
    K = solve(us, P)
    if K is None or any(norm(x) > N * beta for x in K):
        return False
    return all(descend(parts[v], x, l + 1, atoms) for v, x in zip(us, K))


def split(S, K):
    """The atoms by class, or None."""
    least = {}
    for c in sorted(S, key=name):
        least.setdefault(cls(c), c)
    atoms = {}
    if len(least) > N or norm(K) > N * beta or not descend(list(least.values()), K, 1, atoms):
        return None
    return atoms if all(valid(c, atoms[cls(c)]) for c in S) else None


def kept(S, drop=True):
    """S without every class that shares its tag with another class of S. The control drop=False keeps all of S."""
    classes = {}
    for c in S:
        classes.setdefault(tag(c[0]), set()).add(cls(c))
    return [c for c in S if len(classes[tag(c[0])]) == 1 or not drop]


def opened(S, K, drop=True):
    """The verifier: the atoms of the kept classes if (S, K) is accepted, and None if not."""
    T = kept(S, drop)
    if not T:
        return {} if norm(K) == 0 else None
    return split(T, K)


def merge(*inputs, drop=True):
    union, atoms = {}, {}
    for S, K in inputs:
        atoms.update(opened(S, K, drop))
        union.update((name(c), c) for c in S)
    S = list(union.values())
    return S, sum((atoms[x] for x in {cls(c) for c in kept(S, drop)}), ZERO)


def true_sum(signers):
    """The sum over the kept classes, from the signers' own atoms."""
    atoms = {cls(c): k for c, k in signers}
    return sum((atoms[x] for x in {cls(c) for c in kept([c for c, k in signers])}), ZERO)


def with_tag(target):
    """A valid commitment with a given tag, found by trying errors e_0. This is a target collision for the toy hash."""
    k = small(r)
    base = times(B[0], k)
    while True:
        e0 = small(r0)
        if tag((base + e0) % q) == target:
            return commit(k, e0), k


def junk_pair():
    """Two commitments with no atoms, whose tags collide."""
    seen = {}
    while True:
        c = [uniform(r0, d)] + [uniform(r, d) for _ in range(L)]
        if tag(c[0]) in seen:
            return seen[tag(c[0])], c
        seen[tag(c[0])] = c


def random_merges(signers, rounds):
    """Merges overlapping sets to growing depth, and counts outputs that are accepted and equal the true sum."""
    atom = {name(c): k for c, k in signers}
    pool = [([c], k) for c, k in signers]
    good = dropped = 0
    for step in range(rounds):
        a, b = random.sample(pool[-25:] if step > 10 else pool, 2)
        if step % 3 == 0:
            b = random.choice(pool[: len(signers)])
        S, K = merge(a, b)
        good += opened(S, K) is not None and (K == true_sum([(c, atom[name(c)]) for c in S])).all()
        dropped += len(kept(S)) < len(S)
        pool.append((S, K))
    return good, dropped, max(len(S) for S, K in pool)


def signer(noise=small):
    k = noise(r)
    return commit(k, noise=noise), k


honest = [signer() for _ in range(20)] + [signer(extreme) for _ in range(18)]
c, k = honest[0]
# a second commitment in the class of the first
honest.append((commit(k, centre(c[0] - times(B[0], k))), k))
honest.append((commit(k), k))  # the same atom in a new class
S = [c for c, k in honest]
print(f'q {q}, g {g}, {len(S)} commitments, {len({cls(c) for c in S})} classes, {len({tag(c[0]) for c in S})} tags')

print('Distinct tags')
print(
    '  merges accepted and equal to the true sum: %d of 60 (%d with dropped classes), largest set %d'
    % random_merges(honest, 60)
)
K, products = true_sum(honest), 0
atoms = split(S, K)
T = len(atoms)
print(f'  the full sum splits in {products} products; |T| - 1 + (L + 1)|S| = {T - 1 + (L + 1) * len(S)}')
part = [S[i] for i in (3, 5, 38, 39)]
print('  restriction to a subset accepted:', opened(part, sum(atoms[x] for x in {cls(c) for c in part})) is not None)
wrong = K.copy()
wrong[0, 0] += 1
print('  wrong sum accepted:', opened(S, wrong) is not None)
x, kx = signer()
rogue = [(a - b) % q for a, b in zip(x, S[1])]
print('  rogue commitment accepted:', opened([S[1], rogue], kx) is not None)

print('Colliding tags')
pairs = []
for _ in range(4):
    first = signer()
    pairs += [first, with_tag(tag(first[0][0]))]
print(
    '  merges accepted and equal to the true sum: %d of 120 (%d with dropped classes), largest set %d'
    % random_merges(honest[:20] + pairs, 120)
)
(a, ka), (b, kb), (h, kh) = pairs[0], pairs[1], honest[1]
left, right = ([a, h], ka + kh), ([b, h], kb + kh)
print('  inputs accepted:', opened(*left) is not None and opened(*right) is not None)
U, KU = merge(left, right)
print('  their merge drops both classes and is accepted:', (KU == kh).all() and opened(U, KU) is not None)
print('  the sum with both atoms accepted:', opened(U, ka + kb + kh) is not None)
print(
    '  only colliding classes: zero accepted',
    opened([a, b], ZERO) is not None,
    'and the atoms accepted',
    opened([a, b], ka + kb) is not None,
)
j1, j2 = junk_pair()
print(
    '  two commitments without atoms pass together:',
    opened([h, j1, j2], kh) is not None,
    'and alone:',
    opened([h, j1], kh) is not None,
)
hit, _ = with_tag(tag(h[0]))
print("  hitting an honest signer's tag gives an accepted set without its atom:", opened([h, hit], ZERO) is not None)
print(
    '  control, no class dropped: the merge is accepted:',
    opened(*merge(left, right, drop=False), drop=False) is not None,
)
