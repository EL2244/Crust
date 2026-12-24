"""Frazil for large groups: f + 1 points of the masks of the response give a dealt key (specs/frazil-large.md, section 8).

Run:  python3 attacks-frazil-large-mask-points.py   (a few seconds)

A bundle of mu has degree f' = f + kappa - 1 and is zero in kappa - kappa_z slots. A reader holds the points of mu at f + 1 holders, which pair keys
and the coordinator's record give, and the slots of mu + c s_1 from each release. Each bundle then gives one linear equation modulo q on c s_1.
The script deals true bundles on each row of the specification, at the slots and points of the engine, and solves for s_1.
Controls: one release less leaves the system short of rank 256, and f points give no equation.
"""
import random
import sys

import numpy as np

Q, rnd, bad = 8380417, random.Random(1), []


def weights(xs, at):
    """Lagrange weights of the nodes xs at the point at, modulo q."""
    out = []
    for a in xs:
        num = den = 1
        for b in xs:
            if b != a:
                num, den = num * (at - b) % Q, den * (a - b) % Q
        out.append(num * pow(den, -1, Q) % Q)
    return out


def times(c):
    """The matrix of the product by c modulo X^256 + 1."""
    return np.array([[c[i - j] if i >= j else -c[256 + i - j] for j in range(256)] for i in range(256)], dtype=np.int64)


def eliminate(m, n):
    """Row reduction modulo q on the first n columns. Gives the rank and the reduced matrix."""
    m, r = m % Q, 0
    for col in range(n):
        rows = np.nonzero(m[r:, col])[0]
        if len(rows) == 0:
            continue
        m[[r, r + rows[0]]] = m[[r + rows[0], r]]
        m[r] = m[r] * pow(int(m[r, col]), -1, Q) % Q
        factor = m[:, col].copy()
        factor[r] = 0
        m = (m - factor[:, None] * m[r][None, :]) % Q
        r += 1
        if r == len(m):
            break
    return r, m


def play(n, f, kappa, kz, releases):
    """The rank of the reader's system, and whether it gives s_1."""
    s1 = np.array([[rnd.randint(-4, 4) for _ in range(5)] for _ in range(256)], dtype=np.int64)
    slots, points = [-s for s in range(kappa)], [j + 1 for j in range(n)]
    readers, free = rnd.sample(points, f + 1), rnd.sample(points, f)
    deal = [weights(slots + free, x) for x in readers]
    # The last point of the reader follows from the slots and its other f points: that is the equation.
    w = weights(slots + readers[:f], readers[f])
    rows = []
    for _ in range(releases):
        c = [0] * 256
        for i in rnd.sample(range(256), 49):
            c[i] = rnd.choice((-1, 1))
        mat = times(c)
        cs = mat @ s1 % Q
        for a in range(256 // kz):
            left, right = sum(w[t] * mat[kz * a + t] for t in range(kz)) % Q, []
            for l in range(5):
                mu = [rnd.randrange(Q) for _ in range(kz)] + [0] * (kappa - kz) + [rnd.randrange(Q) for _ in range(f)]
                seen = [sum(x * y for x, y in zip(d, mu)) % Q for d in deal]
                z = [(mu[t] + int(cs[kz * a + t, l])) % Q for t in range(kz)]
                on_mu = seen[f] - sum(x * y for x, y in zip(w[kappa:], seen))
                right.append((sum(w[t] * z[t] for t in range(kz)) - on_mu) % Q)
            rows.append(list(left) + right)
    rank, m = eliminate(np.array(rows, dtype=np.int64), 256)
    return rank, rank == 256 and bool((m[:256, 256:] == s1 % Q).all())


def free_slots(n, f, kappa, kz):
    """The rank of the map from the live slots and the points of f readers to themselves, through a bundle dealt on other points."""
    slots, points = [-s for s in range(kappa)], [j + 1 for j in range(n)]
    readers, free = points[:f], points[-f:]
    rows = [[1 if t == u else 0 for u in range(kz + f)] for t in range(kz)]
    rows += [w[:kz] + w[kappa:] for w in (weights(slots + free, x) for x in readers)]
    return eliminate(np.array(rows, dtype=np.int64), kz + f)[0]


print("T of N, f; slots, live slots | f + 1 points, kappa_z releases: plays that give s_1 | one release less: rank | f points: equations for a bundle")
for t, n, f, kappa, kz in ((5, 7, 2, 2, 2), (9, 13, 4, 3, 2), (17, 25, 8, 5, 4), (34, 50, 16, 9, 8), (67, 100, 33, 17, 16)):
    won = sum(play(n, f, kappa, kz, kz)[1] for _ in range(3))
    short, none = play(n, f, kappa, kz, kz - 1)[0], kz + f - free_slots(n, f, kappa, kz)
    ok = won == 3 and short == 256 - 256 // kz and none == 0
    bad.extend([] if ok else [n])
    print("%s %d of %d, %d; %d, %d | %d of 3 | %d of 256 | %d" % ("ok  " if ok else "FAIL", t, n, f, kappa, kz, won, short, none))
sys.exit(1 if bad else 0)
