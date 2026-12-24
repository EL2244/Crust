"""Evaluates the bounds of Sections 1 to 3. Needs numpy."""

from collections import Counter
from functools import lru_cache
from math import ceil, comb, e, exp, factorial, floor, log, log2, prod, sqrt

import numpy as np

R = np.arange(1.0, 201.0)  # signatures on one walk; 201 has probability < 2^-460


def down(x, digits=1):
    return floor(x * 10**digits + 1e-9) / 10**digits


def ladder(a, b, g):
    """Lemma (ladders)(i): rows, nodes, -log2 pi_h, -log2 acc, bits read."""
    W = [a * x for x in [1] + b[:-1]]
    nbytes = ceil(len(b) / 5) if a == 3 else 0
    mass = g - nbytes * log2(243 / 256)
    mass += sum(x * log2(w) - log2(factorial(x)) for x, w in zip(b, W))
    acc = mass - log2(prod(comb(w, x) for x, w in zip(b, W)))
    read = g + (8 * nbytes or sum(x * int(log2(w)) for x, w in zip(b, W)))
    return 1 + sum(b), 1 + sum(W), down(mass, 2), -down(-acc, 2), read


@lru_cache(None)
def automaton(a, w, targets):
    """The recursion in Lemma 3 of ladder-hypertree-signatures, for 1 or 2 targets.

    A state lists the strings in use, each with its role for the two targets:
    0 for none, -1 for current, c > 0 for taking over in c positions.
    """

    def enter(state, t):
        yield state, None
        for i, s in enumerate(state):
            if s[t] == 0:
                yield state[:i] + (s[:t] + (w,) + s[t + 1 :],) + state[i + 1 :], None
        yield state + (((w, 0), (0, w))[t],), len(state)  # one of r - len(state)

    def step(state):
        hop = [any(s[t] == 1 for s in state) for t in (0, 1)]
        same, differ = 1 / a, 1 - 1 / a  # the two targets' digits at this position
        for s in state:
            miss = sum(s[t] == -1 and hop[t] for t in (0, 1))
            agree = sum(x != 0 for x in s) - miss
            same *= (a - 1 if not agree else 0 if miss else 1) / a
            differ *= (a - miss if not agree else 2 - agree) / a
        new = [
            tuple((0 if hop[t] else -1) if x == -1 else -1 if x == 1 else max(x - 1, 0) for t, x in enumerate(s))
            for s in state
        ]
        return tuple(sorted(s for s in new if s != (0, 0))), same + differ

    states = [((-1, -1),), ((-1, 0), (0, -1))] if targets == 2 else [((-1, 0),)]
    first = [step(s)[1] for s in states]
    index, edges = {s: i for i, s in enumerate(states)}, Counter()
    for s in states:
        for s1, z1 in enter(s, 0):
            for s2, z2 in enter(s1, 1) if targets == 2 else [(s1, None)]:
                new, phi = step(s2)
                if phi:
                    if new not in index:
                        index[new] = len(states)
                        states.append(new)
                    fresh = tuple(z for z in (z1, z2) if z is not None)
                    edges[index[new], index[s], fresh] += phi
    return len(states), first, edges


@lru_cache(None)
def moment(targets, a, w, L, rmax):
    """m_1(r) or m_2(r) for r <= rmax, and infinity beyond."""
    n, first, edges = automaton(a, w, targets)
    dst, src = (np.array([k[i] for k in edges]) for i in (0, 1))
    kinds = sorted({k[2] for k in edges})
    kind = np.array([kinds.index(k[2]) for k in edges])
    phi, out = np.array(list(edges.values())), np.full(len(R), np.inf)
    for r in range(1, rmax + 1):
        weight = phi * np.array([prod(max(r - z, 0) for z in k) for k in kinds])[kind]
        v = np.zeros(n)
        v[:targets] = [x * ways for x, ways in zip(first, (r, r * (r - 1)))]
        for _ in range(L - 1):
            v = np.bincount(dst, weight * v[src], n)
        out[r - 1] = v[:targets].sum()
    return out


def cover(s, U, q=2.0**64):
    """Lemma 2: bounds on E max p_u and on E (max p_u - a_0)^+, best over a grid."""
    a, w, L, M = s["a"], s["w"], s["L"], float(s["M"])
    B = np.exp(np.cumsum(np.log((q - R + 1) / (M * R))) + (q - R) * np.log1p(-1 / M))
    m1 = np.minimum(1, moment(1, a, w, L, s["rmax"]))
    m2 = moment(2, a, w, L, s["rmax"])
    mu1, a1 = B @ m1, 2.0 ** s["g"] * s["a0"]
    best, excess = U * mu1, U * mu1
    y = 2.0 ** np.arange(-6, 6.01, 0.125)
    for t in 2.0 ** np.arange(log2(a1) - 20, log2(a1) + 70, 1 / 32):
        v = B @ np.minimum(m2, np.minimum(t * m1, t * t))
        ex = U * (B @ np.minimum(m1, m2 / (4 * t)))
        b = v * (np.expm1(y) - y) / (y * t)
        best = min(best, min(t, (mu1 + t * log(U) / (M * y) + b).min()) + ex)
        tail = (np.log(U * t / (e * y * M)) - (M * y / t) * (a1 - mu1 - b)).min()
        if t <= a1 or tail < 0:
            excess = min(excess, ex + (exp(tail) if t > a1 else 0))
    return best / 2.0 ** s["g"], excess / 2.0 ** s["g"]


def col(T, D, l, p):
    X = T + l
    if D == "classical":
        return X * X * p / 2
    eps = sqrt(l * X * p)
    rise = l**1.5 * np.expm1(1.5 * np.log1p(T / l))  # X^1.5 - l^1.5
    u = min(2 / 3 * sqrt(6 * p) * rise, sqrt(12 * min(D, T) * T * X * p))
    return (u + 2.06 * sqrt(eps * u) + 4.74 * eps) ** 2


def theorem1(s, covers, U, Us, Uw, l, lV, Vb):
    """Returns (e_1, e_2, e_3) and f. The term in exp(-2^16) underflows to 0."""
    mu = 1 + sum(min(1, comb(U, i) / 2 ** (s["pi"] * (i - 1))) for i in range(2, 12))
    kappa, named = 2.0 ** -s["kappa"], 2.0 ** -s["kappa"]  # k' = kappa
    e1 = Us * kappa
    e2 = max(Uw * kappa, named, 2.0 ** -s["rho"]) + (mu - 1) * named
    e3 = s["a0"] * mu + min(covers)
    pairs = U * U * s["N"] / 2.0 ** s["pi"]
    f = l * (e1 + e2) + lV * (e2 + e3) + Vb / 2.0 ** s["tau"] + pairs * (2 * s["en"] + named) + 4 * Uw * Uw * kappa
    return (e1, e2, e3), f


def adv(T, D, es, f):
    if D == "classical":
        return T * sum(es) + f
    return (2 * sqrt(min(D, T) * T) * sum(map(sqrt, es)) + sqrt(f)) ** 2


def bits(bound):
    """log2 of the T at which the bound reaches 1, rounded down."""
    lo, hi = 0.0, 300.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < 1 else (lo, mid)
    return down(lo - 1e-7)


# Each set has pi_h <= 2^-n. For the two wide sets, N is a generous upper bound on N*.
SETS = {
    "C640": dict(
        n=128,
        k=136,
        pi=88,
        rho=224,
        kappa=256,
        tau=128,
        nd=256,
        N=2**74.25,
        a=4,
        w=4,
        L=75,
        g=8,
        M=2**60,
        rmax=200,
        depths=["classical", np.inf, 2.0**40],
    ),
    "D4u": dict(
        n=194,
        k=197,
        pi=55,
        rho=224,
        kappa=256,
        tau=256,
        nd=352,
        N=2.0**80,
        a=4,
        w=4,
        L=95,
        g=8,
        M=2**64,
        rmax=90,
        depths=[2.0**62],
    ),
    "Q3u": dict(
        n=260,
        k=268,
        pi=72,
        rho=288,
        kappa=384,
        tau=256,
        nd=384,
        N=2.0**80,
        a=3,
        w=5,
        L=161,
        M=3**40,
        rmax=90,
        depths=[np.inf],
        g=8 - 41 * log2(243 / 256),
    ),  # 8 zero bits, and 41 bytes below 243
}
for s in SETS.values():
    s["en"] = 2.0 ** -s["n"]
    s["a0"] = s["en"] + 2.0 ** -s["k"]
SETS["Q3u, 32-byte keys"] = dict(SETS["Q3u"], kappa=256)

if __name__ == "__main__":
    print("Ladders: rows, nodes, -log2 pi_h, -log2 acc, bits read")
    for name, a, b, g in [
        ("CL(1,2,4^11;2)", 4, [1, 2] + [4] * 11, 2),
        ("CL(1,2,4^16,3;0)", 4, [1, 2] + [4] * 16 + [3], 0),
        ("CL(1,2,4^17;1)", 4, [1, 2] + [4] * 17, 1),
        ("CL(1,2,4^22,2;0)", 4, [1, 2] + [4] * 22 + [2], 0),
        ("CL(1,2,4^22,1;0)", 4, [1, 2] + [4] * 22 + [1], 0),
        *[(f"CL1, a = {a}, ({r},{g})", a, [1] * (r - 1), g) for a, r, g in [(4, 93, 10), (3, 161, 4)]],
    ]:
        print(f"  {name:22}", *ladder(a, b, g))

    # N* for C640: walks, ladders, selector nodes, and the mean tries at each head.
    nodes, acc = ladder(4, [1, 2] + [4] * 11, 2)[1::2]
    ladders = sum(2 ** (10 + 5 * i) for i in range(11))
    selectors = (4**5 - 1) // 3 + 11 * (ladders - 2**60)
    walk = sum(4 ** min(i, 4) for i in range(76))
    print("log2 N* for C640, rounded up:", -down(-log2(2**60 * walk + ladders * (nodes + 2**acc) + selectors), 2))

    U, l = 2**30, 2.0**103
    print("\nU = U_s = 2^30, U' = 2^40, q = 2^64, l = l_V = 2^103, V_b = 2^94")
    for name, s in SETS.items():
        covers = cover(s, U)
        es, f = theorem1(s, covers, U, U, 2**40, l, l, 2.0**94)
        logs = [down(-log2(x), 2) for x in (*covers, *es, f)]
        print(f"{name}\n  -log2 of: cover {{}}, excess {{}}, e1 {{}}, e2 {{}}, e3 {{}}, f {{}}".format(*logs))
        for D in s["depths"]:
            forge = lambda T: adv(T, D, es, f)
            collide = lambda T: col(T, D, l, 2.0 ** -s["nd"])
            who = D if D == "classical" else "D = T" if D == np.inf else f"D = 2^{log2(D):.0f}"
            print(
                f"  {who:9}  Theorem 1 {bits(forge)}, col {bits(collide)},"
                f" sum {bits(lambda T: forge(T) + collide(T))}"
            )
    print("\nLong calls, col at p = 2^-512 and D = T:", bits(lambda T: col(T, T, l, 2.0**-512)))
