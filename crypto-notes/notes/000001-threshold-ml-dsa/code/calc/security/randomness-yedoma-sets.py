"""Yedoma: which sets of cheaters and copies open lines, panels and packed lanes.

Run: python3 randomness-yedoma-sets.py   (about a minute)
1. A copied dealer shows its numbers. A circulant code then gives a relation among the lines of a group if the columns of the other
   dealers lose rank. We count the sets of f cheaters and one copy for which they do, over all sets or over 100,000 random ones.
   Where only the first word of the copy shows, each member of a set is the copy in turn, but a random set tries one random member.
   Lines lie as in section 5 of specs/yedoma.md. In a batch of one attempt a relation on the rounding reads a few fixed sums of rows of A, whatever the challenge. Lines of nonces are left out.
   In a batch of M attempts line i of each group belongs to attempt i. There we play the move on values, on nonces that are picked to sign.
2. Panels are f + 1 neighbours in the list of preparers. A panel opens one piece of t, cut as in section 8 of specs/yedoma.md, and each false rho gives one equation in s1
   for each place of the piece. Among 17 we test the rank of these equations, on uniform matrices.
3. A packed kept place under masks that do not read the view, sent on two views by two groups of good parties and e copies, among 3f + 1 on f + 1 slots unless a line says otherwise.
   Points and field are those of Fetch (holder j at j + 1 and slot s at -s, modulo p). A set counts if a split cancels for some choice of the filled slots.
"""
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import ceil, comb

import numpy as np
from numba import njit

import _mldsa65 as D

Q, P, rng, bad = 8380417, 1021, np.random.default_rng(2), []
CODES = {(9, 4): (8, [], [(6, 1), (2, 1)]), (17, 8): (15, [16], [(4, -1), (6, -1)]), (25, 8): (23, [], [(5, 1), (18, -1), (6, -1)]), (25, 12): (15, [10], [(23, 1), (16, 1), (22, 1)])}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


@njit
def rank(A, m):
    A, r = A.copy() % m, 0
    for c in range(A.shape[1]):
        p = r
        while p < A.shape[0] and A[p, c] == 0: p += 1
        if p == A.shape[0]: continue
        for k in range(A.shape[1]): A[r, k], A[p, k] = A[p, k], A[r, k]
        for i in range(r + 1, A.shape[0]):
            a, b = A[r, c], A[i, c]
            for k in range(c, A.shape[1]): A[i, k] = (A[i, k] * a - A[r, k] * b) % m
        r += 1
        if r == A.shape[0]: break
    return r


@njit
def bin_count(m):
    c = 0
    while m: m, c = m & (m - 1), c + 1
    return c


@njit
def lost(B, sets, first):
    """B[i, d, w]: the factor of word w of dealer d in line i. A relation lies on the lines of dealers whose first word is known."""
    out, M = 0, B.shape[0]
    for X in sets:
        known = np.zeros(M, np.bool_)
        known[X[1:] if first else X] = True
        cols = np.flatnonzero(~known)
        out += rank(B[X][:, cols].copy().reshape(len(X), -1), Q) < len(X)
    return out


@njit
def related(B, n):
    """All sets of n that hold preparer 0 and have a relation, as masks. The code is circulant, so the other sets are turns of these."""
    M, out, v = B.shape[0], [0], (1 << n - 1) - 1
    A = np.zeros((n, (M - n) * B.shape[2]), np.int64)
    while v < 1 << M - 1:
        m, i = v << 1 | 1, 0
        for x in range(M):
            if m >> x & 1:
                k = 0
                for d in range(M):
                    if not m >> d & 1:
                        for w in range(B.shape[2]): A[i, k] = B[x, d, w]; k += 1
                i += 1
        if rank(A, Q) < n: out.append(m)
        t = v | v - 1
        v = t + 1 | ((~t & -~t) - 1) // (2 * (v & -v))
    return out[1:]


def relation(B, X):
    """The lines and weights of the relation of this set."""
    A = B[list(X)][:, [d for d in range(len(B)) if d not in X]].reshape(len(X), -1).T
    for j in range(len(X)):
        r, holds = D.solve(np.delete(A, j, 1), -A[:, j])
        if holds: return [(i, int(k)) for i, k in zip(X, np.insert(r, j, 1)) if k]


def forms(M, lines, A=np.random.default_rng(4).integers(0, Q, (6, 5))):
    """Batches of one attempt: the rank of the sums of rows of A that the groups read, at one root of X^256 + 1. The key needs five."""
    g = ceil(1536 / M); sums = {tuple(((i * g + l) // 256, (i * g + l) % 256 - (lines[0][0] * g + l) % 256) for i, _ in lines) for l in range(g) if lines[-1][0] * g + l < 1536}
    return rank(np.array([sum(r * pow(1753, -k, Q) % Q * A[row] % Q for (row, k), (_, r) in zip(x, lines)) % Q for x in sums]), Q)


def releases(B, X, lines, copied, draw=np.random.default_rng(5)):
    """A batch of M attempts. The residues of the dealers in X show, but those of its first member only if it is copied. Each attempt in the relation is released."""
    key, M = D.Key(draw), len(B); mu = D.message_hash(key.pk, b"approved")
    first, rest = draw.integers(0, Q, (M, 1536)), draw.integers(0, Q, B.shape[1:] + (1536,))
    line = lambda a, b, i: (a[i] + (B[i][..., None] * b).sum((0, 1))) % Q
    seen = np.isin(np.arange(M), X if copied else X[1:]); a, b, w, z, c = first * seen[:, None], rest * seen[:, None, None], 0, 0, 0
    for i, r in lines:
        y, sig = next((y, x) for _ in range(999) for y in [draw.integers(-D.GAMMA1 + 1, D.GAMMA1 + 1, (5, 256))] for x in [D.stock_attempt(key, mu, y)] if x)
        opened = ((Q - 1) // 2 - 16 * D.apply(key.A, y).ravel() - line(first, rest, i)) % Q      # the difference D'
        w, z, c = (w + r * (((Q - 1) // 2 - opened - line(a, b, i)) % Q)) % Q, (z + r * D.sig_decode(sig)[1]) % Q, (c + r * D.sample_in_ball(sig[:48])) % Q
    w = D.ntt((w * pow(16, -1, Q) % Q).reshape(6, 256)); y = D.intt(np.array([D.solve(key.A[:, :, k], w[:, k])[0] for k in range(256)]).T)
    return D.forges(key.pk, D.divide(z - y, c), draw)


print("1. Preparers, f | share of sets with a relation: all numbers of the copy show; only its first word shows | f + 1 neighbours: all numbers")
codes = {}
for (M, f), (s, rs, bins) in CODES.items():
    p = [int(j == s) for j in range(M)]
    for e, a in bins: p = [p[j] + a * p[(j - e) % M] for j in range(M)]
    B = codes[M, f] = np.array([[[p[(i - d - r) % M] for r in [0] + rs] for d in range(M)] for i in range(M)])
    some = lambda n: np.array([x for x in combinations(range(M), n)]) if comb(M, n) < 30000 else np.array([rng.permutation(M)[:n] for _ in range(100000)])
    X = some(f + 1)
    turned = np.concatenate([np.roll(X, -i, 1) for i in range(f + 1 if len(X) == comb(M, f + 1) else 1)])  # each member as the copy; a random set has a random first member
    check(f"({M}, {f}): f cheaters alone get no relation", lost(B, some(f), False) == 0)
    print((M, f), "| %.3g%% of %d; %.3g%% of %d | %s" % (100 * lost(B, X, False) / len(X), len(X), 100 * lost(B, turned, True) / len(turned), len(turned), bool(lost(B, np.arange(f + 1)[None], False))))
print("Preparers, f | sets with a relation, of all | sets by the number of lines in their relation | batches of one attempt, lines of the rounding alone: sets by the number of sums, 1 to 5, that releases can ever fix")
for (M, f), B in codes.items():
    sets = sorted({tuple(sorted((j + t) % M for j in range(M) if m >> j & 1)) for m in related(B, f + 1) for t in range(M)}); lines = [relation(B, X) for X in sets]
    print((M, f), "|", len(sets), "of", comb(M, f + 1), "|", dict(sorted(Counter(map(len, lines)).items())), "|", np.bincount([forms(M, x) for x in lines], minlength=6)[1:].tolist())
    X, most = max(zip(sets, lines), key=lambda x: len(x[1]))
    check(f"({M}, {f}): in a batch of {M} attempts the releases of the {len(most)} attempts in a relation give the key; control, with no copy they do not", releases(B, X, most, True) and not releases(B, X, most, False))

def pieces(M): return [(1536 * k // M, 1536 * (k + 1) // M) for k in range(M)]
def equations(a, b, count, draw=np.random.default_rng(3)):
    """The rows of (A - A') s1 on the places from a to b, for this many false rho."""
    k, m = np.arange(a, b)[:, None], np.arange(256)[None]; rows = []
    for _ in range(count):
        D = draw.integers(0, Q, (6, 5, 256)); rows.append(np.concatenate([D[k // 256, l, (k - m) % 256] * np.where(k % 256 < m, -1, 1) for l in range(5)], 1))
    return np.concatenate(rows)


print("\n2. Holders, f | share of sets of f + 1 that are neighbours | honest parties beside f neighbouring cheaters that close a panel | places of a piece of t; resumptions for s1")
for M, f in ((3, 1), (5, 2), (9, 4), (13, 6), (17, 8), (25, 12)):
    sizes = sorted({b - a for a, b in pieces(M)})
    print((M, f), "| %.2g | 2 of %d | %s; %s" % (M / comb(M, f + 1), M - f, " or ".join(map(str, sizes)), " or ".join(map(str, dict.fromkeys(ceil(1280 / x) for x in sizes)))))
for size in (90, 91):
    a, b = next(x for x in pieces(17) if x[1] - x[0] == size); E = equations(a, b, 15); full, same = rank(E, Q), rank(np.tile(E[:size], (15, 1)), Q)
    check(f"among 17, on the places {a} to {b - 1}: 15 false rho have rank {full} of 1280, where 14 give {14 * size} equations; control, one false rho 15 times has rank {same}", full == 1280 and same == size)
print("holders up to 31 at which the short pieces take one resumption more than ceil(5N/6):", *[M for M in range(3, 32) if ceil(1280 / (1536 // M)) > ceil(5 * M / 6)])


def cancels(n, slots, filled, X, A):
    """Holders in X send on both views, those in A on one and the others on the second. Slot s is the point -s. True if both views fix
    one sum of the values at filled slots, for polynomials of degree under n with zeros at the other slots. By ranks alone."""
    at = lambda xs: np.array([[pow(x, i, P) for i in range(n)] for x in xs], dtype=np.int64)
    both = [j + 1 for j in X] + [-s for s in range(slots) if s not in filled]
    one, two, want = at(both + [j + 1 for j in A]), at(both + [j + 1 for j in range(n) if j not in X + A]), at([-s for s in filled])
    return rank(np.block([[want, want], [one, 0 * one], [0 * two, two]]), P) < len(filled) + rank(one, P) + rank(two, P)


@njit
def sweep(n, slots, filled, size):
    """All sets X of this size and all splits of the others, as masks, on which both views show something, each with the verdict. A view with
    m senders fixes the sums with weights g(x) / z(x), where g has degree under m + slots - n and z has its zeros at all other points in use."""
    ones = np.array([bin_count(m) for m in range(1 << n)])
    out, k = [(0, 0, 0)], len(filled)
    for X in np.flatnonzero(ones == size):
        rest = A = (1 << n) - 1 - X
        while A > rest - A:
            B = rest - A
            u, v = min(k, size + ones[A] + slots - n), min(k, size + ones[B] + slots - n)
            if u > 0 and v > 0:
                M = np.ones((u + v, k), np.int64)
                for c in range(k):
                    for j in range(n):
                        if B >> j & 1: M[0, c] = M[0, c] * (filled[c] + j + 1) % P
                        if A >> j & 1: M[u, c] = M[u, c] * (filled[c] + j + 1) % P
                    for i in range(1, u + v):
                        if i != u: M[i, c] = M[i - 1, c] * filled[c] % P
                out.append((X, A, int(rank(M, P) < u + v)))
            A = (A - 1) & rest
    return np.array(out)[1:]


members = lambda m: [j for j in range(13) if m >> j & 1]
pick = lambda xs, size: sorted(map(int, rng.permutation(xs)[:size]))
print("\n3. f | least number of copies at which two views cancel a mask modulo p, for lanes with 1, 2, ... filled slots, at the best place of")
print("   cheaters, copies, groups and filled slots | for each such lane, the sets of cheaters and copies that have a split at this number")
agree, beside = [0, 0, 0], set()
for f in (1, 2, 4):
    n, least, share = 3 * f + 1, [], []
    for k in range(1, f + 2):
        for e in range(k + 1):
            good = set()
            for filled in combinations(range(f + 1), k):
                found = sweep(n, f + 1, np.array(filled), f + e)
                hits = found[found[:, 2] == 1]
                good |= set(hits[:, 0])
                for X, A, verdict in list(hits[:5]) + list(found[rng.permutation(len(found))[:5]]):
                    agree[verdict] += 1
                    agree[2] += cancels(n, f + 1, filled, members(X), members(A)) != verdict
                if (f, filled, e) == (4, (0, 1), 1): first = len(hits), len(found)
                if (f, k, e) == (4, 2, 1) and filled[1] - filled[0] in (1, 4): beside |= set(hits[:, 0])
            if good: break
        least.append(e); share.append(f"{len(good)} of {comb(n, f + e)}")
    print(f, "|", least, "|", ", ".join(share))

    def some(slots, k, e, a):
        X = pick(n, f + e)
        return cancels(n, slots, pick(slots, k), X, pick([j for j in range(n) if j not in X], a))
    always = lambda less: [all(some(f + 1, k, k - less, f + 1 - k + less) for _ in range(20)) for k in range(1, f + 2)]
    never = lambda slots: not any(some(slots, k, 0, a) for k in range(1, f + 2) for a in range(2 * f + 2) for _ in range(10))
    check(f"f = {f}: as many copies as filled slots suffice at random places; control, one copy less does not", all(always(0)) and not any(always(1)))
    check(f"f = {f}: no copy gives nothing at random places; control, on f + 2 slots it does", never(f + 1) and not never(f + 2))
check(f"the sweep agrees with ranks on {agree[1]} splits that cancel and {agree[0]} that do not", agree[2] == 0)
print("among 13, one copy and the first two slots: %d of %d pairs of groups; two slots that are neighbours in a circle: %d of 1287 sets" % (*first, len(beside)))
fewest = lambda f, slots: next((e for e in range(f + 1) if (sweep(3 * f + 1, slots, np.array([0]), f + e)[:, 2] == 1).any()), "none up to f")
print("fewer slots, one filled: f, slots | fewest copies |", "; ".join(f"{f}, {k} | {fewest(f, k)}" for f, k in ((2, 2), (3, 3), (4, 4), (4, 3))))
print("lanes of Fetch on the low part of one attempt (26 slots of the test, 24 rows): slots of the engine | fewest filled slots, lanes | fewest attempts of a run with a lane of one filled slot")
def alone(k, a):
    """Whether a run on a attempts can have a lane with one filled slot. Slot j of the test of the attempt with index x lies in slot (x + j) mod k, as in section 1 of specs/yedoma.md."""
    loads = (sorted(sum((x + j) % k == s for x in xs for j in range(26)) for s in range(k)) for xs in combinations_with_replacement(range(k), a))
    return any(v[-1] > v[-2] for v in loads)
for k in (2, 3, 5, 9): print(k, "|", 26 % k or k, ",", 24 if 26 % k else 24 * 26 // k, "|", next((a for a in range(1, 17) if alone(k, a)), "none up to 16"))
sys.exit(1 if bad else 0)
