"""A search for sets of party indices with a given size and sum whose product is a given value modulo majority Moulin's prime P."""
from math import isqrt, log2, prod

import numpy as np

q = 8380417
P = 240 * q * 2**13 + 1
FACTORS = (2**17, 3, 5, q)      # of P - 1
g = next(x for x in range(2, 99) if all(pow(x, (P - 1) // r, P) != 1 for r in (2, 3, 5, q)))
BABY = {r: {pow(g, (P - 1) // r * k, P): k for k in range(isqrt(r) + 1)} for r in FACTORS}


def dlog(x):
    """The logarithm to base g, one factor of P - 1 at a time."""
    out = 0
    for r in FACTORS:
        step, y, rest = isqrt(r) + 1, pow(x, (P - 1) // r, P), (P - 1) // r
        giant = pow(g, -rest * step, P)
        for i in range(step + 1):
            if y in BABY[r]:
                break
            y = y * giant % P
        out += (i * step + BABY[r][y]) * rest * pow(rest, -1, r)
    assert pow(g, out, P) == x
    return out % (P - 1)


LOG = np.array([0] + [dlog(j) for j in range(1, 129)])


def shift(J, degree, top, lower):
    """The value at 0 if the errors x^top - sum c x^e on J lie on one polynomial of this degree modulo P, else None."""
    e, base = {j: (pow(j, top, P) - sum(c * pow(j, d, P) for d, c in lower)) % P for j in J}, J[:degree + 1]
    at = lambda x: sum(e[a] * prod(x - b for b in base if b != a) * pow(prod(a - b for b in base if b != a), -1, P) for a in base) % P
    return at(0) if all(at(j) == e[j] for j in J[degree + 1:]) else None


def quarter(members, k, samples, rng):
    """Random sets of k members: bit masks, sums and logarithms of products."""
    members, picks = np.array(members), np.argsort(rng.random((samples, len(members))), 1)[:, :k]
    mask, total, log = (1 << picks).sum(1).astype(np.uint64), members[picks].sum(1), LOG[members[picks]].sum(1) % (P - 1)
    keep = np.unique(np.stack([total, log]), axis=1, return_index=True)[1]
    return mask[keep], total[keep], log[keep]


def half(a, b, wanted):
    """Joins two quarters into sets with the wanted sum and distinct products, by rising logarithm."""
    masks, logs = [], []
    for s in np.unique(a[1]):
        x, y = a[1] == s, b[1] == wanted - s
        masks.append((a[0][x][:, None] | b[0][y] << np.uint64(32)).ravel())
        logs.append(((a[2][x][:, None] + b[2][y]) % (P - 1)).ravel())
    logs, keep = np.unique(np.concatenate(logs), return_index=True)
    return np.concatenate(masks)[keep], logs


def search(parts, sizes, sums, samples, targets, rng):
    """Two lists of half sets meet in the middle. Gives their lengths in bits, and for each random target a set or None."""
    quarters = [quarter(part, k, samples, rng) for part, k in zip(parts, sizes)]
    left, right = half(*quarters[:2], sums[0]), half(*quarters[2:], sums[1])
    read = lambda mask, a, b: [j for t, j in enumerate(a) if mask >> t & 1] + [j for t, j in enumerate(b) if mask >> 32 + t & 1]
    out = []
    for target in rng.integers(1, P, targets).tolist():
        t, J = dlog(target), None
        for a in range(0, len(right[1]), 1 << 19):
            need = (t - right[1][a:a + (1 << 19)]) % (P - 1)
            at = np.minimum(np.searchsorted(left[1], need), len(left[1]) - 1)
            hit = np.flatnonzero(left[1][at] == need)
            if len(hit):
                J = sorted(read(int(left[0][at[hit[0]]]), *parts[:2]) + read(int(right[0][a + hit[0]]), *parts[2:]))
                break
        out.append((target, J))
    return (log2(len(left[1])), log2(len(right[1]))), out
