"""Rules on shares for a key on small groups, at 17 of 25 (proofs/glaze-group-keys.md, section 7).

Run: python3 group_keys_rules.py   (about a minute)
1. A direction in the streams of points. 2. Covers on the points that are sent. 3. What responses show with no mask, under the weight of another set, in a
set that is one short, or beside a share of zero. 4. The roots that a lasting seed opens. 5. Replays of a run whose single copy reads shared seeds.
Part 3 forms no rest and runs no key check. short_set_rests.py shows that the check refuses the rest of a set that is one short.
"""
from _group_keys import *

Q, N, T, rng = 8380417, 25, 17, np.random.default_rng(1)
modq = lambda f: f.numerator * pow(f.denominator, -1, Q) % Q


def relations(t, n, honest, both, q=Q):
    """The number of independent linear forms in the honest parts alone that follow from the points which honest dealers send to the others. The unknowns
    are the parts and the derived values at honest places, one for each direction, or with both one for each pair."""
    honest, rows, name = list(honest), [], {}
    for i in honest:
        derived = [(i + a) % n for a in range(1, t)]
        points = [0] + [x + 1 for x in derived]
        for c in set(range(n)) - set(honest) - set(derived):
            row = {}
            for x, who in zip(points, [None] + derived):
                if who is None or who in honest:
                    w = 1
                    for y in points:
                        w = w * (c + 1 - y) * pow(x - y, -1, q) % q if y != x else w
                    row[name.setdefault(("part", i) if who is None else frozenset((i, who)) if both else (i, who), len(name))] = w
            rows.append(row)

    def rank(columns):
        m, r = [[row.get(c, 0) for c in columns] for row in rows], 0
        for c in range(len(columns)):
            pivot = next((a for a in range(r, len(m)) if m[a][c]), None)
            if pivot is not None:
                m[r], m[pivot] = m[pivot], m[r]
                inverse = pow(m[r][c], -1, q)
                for a in range(r + 1, len(m)):
                    f = m[a][c] * inverse % q
                    m[a] = [(x - f * y) % q for x, y in zip(m[a], m[r])] if f else m[a]
                r += 1
        return r

    return rank(list(name.values())) - rank([v for k, v in name.items() if "part" not in k])


def weight(s, i):
    out = Fr(1)
    for k in s:
        out *= Fr(k + 1, k - i) if k != i else 1
    return out


def circulant(c):
    return np.array([np.r_[-c[256 - k:], c[:256 - k]] for k in range(256)]).T


def solve(m, v, p):
    """The solution of m x = v modulo the prime p, or None."""
    m = np.c_[m % p, v % p]
    for k in range(256):
        pivot = np.flatnonzero(m[k:, k])
        if not len(pivot):
            return None
        m[[k, k + pivot[0]]] = m[[k + pivot[0], k]]
        m[k] = m[k] * pow(int(m[k, k]), -1, p) % p
        f = m[:, k].copy()
        f[k] = 0
        m = (m - np.outer(f, m[k])) % p
    return m[:, 256]


def read(factors, deviation, masked=False):
    """Coefficients of the honest part, of deviation 9, that two responses give, where each shows the nonce plus a fraction times c times this part."""
    right = 0
    for _ in range(7):
        s, found = np.rint(rng.standard_normal(256) * 9.05).astype(np.int64), {}
        for mu in factors:
            while mu.denominator not in found:
                c = np.zeros(256, np.int64)
                c[rng.choice(256, 60, replace=False)] = rng.choice([-1, 1], 60)
                seen = (circulant(c) @ s % Q * modq(mu) + np.rint(rng.standard_normal(256) * deviation).astype(np.int64) + masked * rng.integers(0, Q, 256)) % Q
                b = mu.denominator
                x = solve(circulant(c), -np.rint(seen * b / Q).astype(np.int64) * (Q % b) * pow(mu.numerator, -1, b), b)
                if x is not None:
                    found[b] = x
        (p, x), (r, y) = found.items()
        guess = (x * r * pow(r, -1, p) + y * p * pow(p, -1, r)) % (p * r)
        right += int((np.where(guess > p * r // 2, guess - p * r, guess) == s).sum())
    return right


found = [relations(T, N, honest, both) for both in (False, True) for honest in (range(9), range(0, 25, 3))]
ok = found[:2] == [0, 0] and max(found[2:]) > 0
print("1. Linear forms in the nine honest parts that the points shown to 16 parties fix, for two coalitions: %d, %d; with no direction in the stream: %d, %d" % tuple(found))

opened = np.bincount([sum(any((a - d) % N in x for d in range(1, N - T + 1)) for a in x) for x in map(set, combinations(range(N), 9))], minlength=10) / C(N, 9)
ok = ok and opened[9] > 0.8
print("2. With no covers, the share of coalitions that hold T points of all nine honest parts: %.2f; of eight: %.2f" % (opened[9], opened[8]))

corrupt = list(range(9, N))
zero = np.prod([Fr(c, c + 1) for c in corrupt])  # the value at party 0 of the polynomial that is 1 at 0 and vanishes on the coalition
two, short = ([weight(first + [c for c in corrupt if c != u], 0) * zero for u in (22, 18)] for first in ([0, 1], [0]))
seen = read(two, 27285), read(short, 27285 * sqrt(17 / 16)), read(two, 27285 * sqrt(2)), read(two, 27285, True)
ok = ok and weight([0] + corrupt, 0) * zero == 1 and min(seen[:3]) == 1792 and seen[3] < 30
print("3. Fractions %s and %s; in a set one short %s and %s; in the true set of one honest signer %s" % (*two, *short, weight([0] + corrupt, 0) * zero))
print("   coefficients of 1792 from two responses: no mask, or the weight of another set %d; a set one short %d; beside a share of zero %d; control, masked %d" % seen)

print("4. h | share of honest parties whose lasting seed opens a root with another honest party; all eight (over all sets of nine)")
members = np.fromiter((a for x in combinations(range(N), 9) for a in x), np.int8).reshape(-1, 9).T.copy()
bits = np.int32(1) << members.astype(np.int32)
for h in (2, 3, 4, 5):
    dealer, shut = np.zeros(1 << N, np.int8), bits.copy()  # shut: the party and those that lie with it in an honest group which it deals
    for x, g in enumerate(combinations(range(N), h)):
        dealer[sum(1 << a for a in g)] = g[x % h]
    for places in combinations(range(9), h):
        g = bits[list(places)].sum(0, dtype=np.int32)
        dealt = dealer[g]
        for p in places:
            shut[p] |= g * (dealt == members[p])
    print("   %d | %.1f%%; %.3f%%" % (h, 100 * np.mean(shut != bits.sum(0)), 100 * np.mean(shut == bits)))

print("5. Replays that halve the variance if each shows the single copy under a new copy and a new rounding: " + ", ".join(
    "%.0f at h = %d" % (KEYS[T, N, h].alpha[1] + Fr(81, 12), h) for h in (2, 3, 4, 5)))
print("all checks and controls hold" if ok else "FAILED")
