"""The map of steps 7 to 9 in the proof of Lemma 5 of one-call-device-signatures.

All challenges, the trace, the pads of steps 2 to 6 and the zone of row 11 are fixed. The masks left
are the zones of rows 12 to 15 (40 long words) and the data and zone of G (36 long words). They act
K-linearly on the eight messages of step 7, on epsilon_2 and on the data and zone of Y (54 long words).
We run the steps as Section B states them, and compute the rank of that map over K.
"""
import random

MASK = (1 << 64) - 1


def kmul(a, b):
    """K = F_2[x] / (x^64 + x^4 + x^3 + x + 1)."""
    r = 0
    while b:
        low = b & -b
        r ^= a * low
        b ^= low
    for _ in range(2):
        h = r >> 64
        r = (r & MASK) ^ h ^ (h << 1) ^ (h << 3) ^ (h << 4)
    return r


def kinv(a):
    r = 1
    for _ in range(63):
        a = kmul(a, a)
        r = kmul(r, a)
    return r


class E:
    """E = K[z] / (z^2 + z + x^61)."""

    def __init__(s, lo, hi=0):
        s.lo, s.hi = lo, hi

    def __add__(s, o):
        return E(s.lo ^ o.lo, s.hi ^ o.hi)

    def __mul__(s, o):
        x, y, m = kmul(s.lo, o.lo), kmul(s.hi, o.hi), kmul(s.lo ^ s.hi, o.lo ^ o.hi)
        return E(x ^ kmul(y, 1 << 61), m ^ x)

    def inv(s):
        conj = E(s.lo ^ s.hi, s.hi)
        n = kinv((s * conj).lo)
        return E(kmul(conj.lo, n), kmul(conj.hi, n))


ZERO, ONE, Z = E(0), E(1), E(0, 1)
R = random.Random(1)
rand = lambda: E(R.getrandbits(64), R.getrandbits(64))
total = lambda xs: sum(xs, ZERO)
fold = lambda rows, r: [[x + r * (x + y) for x, y in zip(rows[i], rows[i + 1])] for i in range(0, len(rows), 2)]
DATA = 8  # positions 0..7 are the data and 8..17 the zone


def weights():
    """Omega_l after step 6, for random earlier challenges."""
    e = [rand() for _ in range(55)] + [ZERO] * 25
    e[40:46] = [ONE] * 6
    return [[rand() for _ in range(DATA)] + [(Z if c % 2 else ONE) * e[5 * l + c // 2] for c in range(10)]
            for l in range(16)]


def view(omega, u, lam, W, G):
    """Messages of step 7, epsilon_2 and Y, as long words."""
    out = []
    for b in range(4):
        pairs = range(0, len(W), 2)
        h0 = total(x * y for i in pairs for x, y in zip(omega[i], W[i]))
        h2 = total((x + x1) * (y + y1) for i in pairs
                   for x, x1, y, y1 in zip(omega[i], omega[i + 1], W[i], W[i + 1]))
        out += [h0 + G[DATA + 2 * b], h2 + G[DATA + 2 * b + 1]]
        omega, W = fold(omega, u[b]), fold(W, u[b])
    out.append(total(x * g for x, g in zip(omega[0], G)))
    out += [w + lam * g for w, g in zip(W[0], G)]
    return [word for x in out for word in (x.lo, x.hi)]


def rank(m):
    k = 0
    for c in range(len(m[0])):
        p = next((i for i in range(k, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[k], m[p] = m[p], m[k]
        iv = kinv(m[k][c])
        for r in m[k + 1:]:
            if r[c]:
                g = kmul(r[c], iv)
                for j in range(c, len(r)):
                    if m[k][j]:
                        r[j] ^= kmul(g, m[k][j])
        k += 1
    return k


def map_rank(omega, u, lam):
    rows = []
    for l in range(12, 16):
        for c in range(DATA, 18):
            W = [[ZERO] * 18 for _ in range(16)]
            W[l][c] = ONE
            rows.append(view(omega, u, lam, W, [ZERO] * 18))
    for c in range(18):
        for unit in (ONE, Z):
            G = [ZERO] * 18
            G[c] = unit
            rows.append(view(omega, u, lam, [[ZERO] * 18] * 16, G))
    return rank(rows)


def root_of_test(omega, u):
    """The lambda at which upsilon Omega*<8> + lambda delta vanishes."""
    o2 = fold(fold(omega, u[0]), u[1])
    o3 = fold(o2, u[2])
    a = o2[2][DATA:]
    a1 = [x + y for x, y in zip(o3[0][DATA:], o3[1][DATA:])]
    delta = (u[2] * (ONE + u[2]) * (a[7] * a1[8] + a1[7] * a[8])
             + (ONE + u[3]) * (a[5] * a1[8] + a1[5] * a[8]))
    return u[2] * u[3] * fold(o3, u[3])[0][DATA + 8] * delta.inv()


print("rank, out of 54 long words, in three trials")
cases = {"good challenges": [], "lambda at the root of the test on delta": [], "u_0 and u_1 in K": [],
         "u_2 = 0": [], "u_3 = 0": [], "lambda = 0": []}
for trial in range(3):
    omega, u, lam = weights(), [rand() for _ in range(4)], rand()
    settings = [(u, lam), (u, root_of_test(omega, u)), ([E(u[0].lo), E(u[1].lo)] + u[2:], lam),
                (u[:2] + [ZERO, u[3]], lam), (u[:3] + [ZERO], lam), (u, ZERO)]
    for name, (uu, ll) in zip(cases, settings):
        cases[name].append(map_rank(omega, uu, ll))
for name, ranks in cases.items():
    print(f"  {name:42}", *ranks)
