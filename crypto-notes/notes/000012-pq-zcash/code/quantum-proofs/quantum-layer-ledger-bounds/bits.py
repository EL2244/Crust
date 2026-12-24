#!/usr/bin/env python3
"""The bounds of the page as functions, and the figures that Sections F and G quote outside the two tables.

A budget is (T, D, C): quantum queries, batches and recorded queries.
D = None means that the depth is not limited.
"""

from math import expm1, floor, log1p, log2, sqrt


def rise(a, b):
    """(a + b)^1.5 - b^1.5, without cancellation."""
    if b == 0 or a >= b * 2.0**40:
        return (a + b) ** 1.5
    return b**1.5 * expm1(1.5 * log1p(a / b))


def col(T, D, C, p, e0):
    """Lemma 4."""
    if T == 0:
        return C * e0 + C * C * p / 2
    q = e0 + (T + C) * p
    u = (1 + q) * (T * sqrt(2 * e0) + 2 / 3 * sqrt(2 * p) * rise(T, C))
    if D:
        u = min(u, sqrt(min(D, T) * T * (3 * e0 + 6 * (T + C) * p)))
    e = sqrt(C * q)
    return (u + 2.06 * sqrt(e * u) + 4.74 * e) ** 2


def forms(T, D, C, eps, p, names=1, m=None, slack=None, walk=None):
    """The bounds on Pr[Bad], by part of Theorem 1.

    Part (e) is completed by Theorem 2, with m strong positions and slack = (eps0, N, tree classes),
    or by Theorem 3, with walks of at most `walk` names. `names` is m_*.
    """
    if T == 0:
        return {"a": C * eps + C * C * p / 2}
    Q = T + C
    d = eps + Q * p
    out = {}
    if d < 0.5:
        out["b"] = ((1 + d) * 2 / 3 * sqrt(2 * p) * rise(Q, eps / p) + sqrt(Q * d / (1 - d))) ** 2
    u, e, omega = T * sqrt(3 * d), sqrt(C * eps), C * Q * p + 2 * sqrt(Q * p * C * T)
    out["c"] = (u + 2 * sqrt(e * u) + 4.24 * e + sqrt(omega)) ** 2
    rho = 2 / 3 * sqrt(2 * names * p) * rise(C, T)
    own = lambda x, depth: sqrt((2 * x + 4 * x * x) * depth * T) + sqrt(x * C) + rho
    collisions = col(T, D, C, p, 0)
    out["d"] = collisions + (own(eps, T) + 2 / 3 * sqrt(3 * names * p) * rise(T, C)) ** 2
    if D and D < T:
        kappa = 3 * p * (1 + sqrt(6 * Q * p)) ** 2
        lk = lambda c: sqrt(kappa * c * D * T * (C + T / 2))
        if walk:
            root = own(eps, D) + (1 + sqrt(walk * names * T * p)) * lk(3 * names)
        else:
            root = own(eps, D) + lk(m)
            if slack:
                eps0, N, tree = slack
                root += D * sqrt(kappa * tree * N * T) * (own(eps0, D) + lk(3 * N))
                root += kappa * N / 2 * T * sqrt(D * Q)
        out["e"] = collisions + root**2
    return out


def least(*args, **kwargs):
    return min(forms(*args, **kwargs).values())


def device(T, D, C):
    """Theorem 1 of the device bound for the 640-call signature, at the parameters of Proposition (theft).

    C counts the recorded queries outside the core, C0 is the game's cap, and 2^77 calls verify
    signatures. The term 2^-80 covers accidents, such as two equal keys.
    """
    e1, e2, e3 = 2.0**-226, 2.0**-216, 2**-127.99
    l, l_v = C + CAP + 2.0**77, C + 2.0**77
    f = l * (e1 + e2) + l_v * (e2 + e3) + 2.0**64 * 2.0**-128 + 2.0**-80
    return (2 * sqrt(min(D or T, T) * T) * (sqrt(e1) + sqrt(e2) + sqrt(e3)) + sqrt(f)) ** 2


# The inputs of Section F, as base-2 logarithms where they are sizes.
CLASSES = 2.0**10
WALLET_POSITIONS = 24
CAP = 2.0**77 + 2.0**71  # C_0
MINING = 2.0**83  # added to C_0 at wider digests
ONE_LAYER_LOAD = 2.0**63


def parameters(eps, n, n_a, field):
    wide = n > 256
    return dict(
        eps=2.0**-eps,
        p=2.0**-n,
        p_a=2.0**-n_a,
        fold=63 * 2.0**-field,
        positions=29 if wide else 25.2,
        honest=35 if wide else 31,  # honest work per part
        extract=35 if wide else 31,  # t_X
        cap=CAP + (MINING if wide else 0),
    )


SETS = {
    "P1": parameters(128, 256, 256, 192),
    "P1 as specified": parameters(132, 256, 256, 192),
    "P2": parameters(256, 384, 384, 320),
    "P2 as specified": parameters(264, 392, 384, 320),
    "wide PD": parameters(197, 360, 360, 256),
}


def load(P, L=14, parts=40):
    """C_* with C' = 0."""
    return 2.0 ** (parts + P["honest"]) + (L + 1) * 2.0 ** (parts + P["extract"])


def bound(T, D, P, terms, L=14, parts=40, classical=0.0, growth=1.0, cap=None):
    """A sum of terms: layer (one layer alone), tower (all L + 1 levels), fold, c1, c2, theft.

    `classical` is C', and each counterpart may multiply T by `growth`.
    """
    C = load(P, L, parts) + classical
    cap = P["cap"] if cap is None else cap
    depth = D + L + 1 if D else None
    strong = lambda positions: 2.0**positions + 2 * CLASSES
    s = 0.0
    if "layer" in terms:
        s += least(T, D, ONE_LAYER_LOAD + classical, P["eps"], P["p"], m=strong(P["positions"]))
    if "tower" in terms:
        for level in range(L, -1, -1):
            T *= growth
            s += least(T, depth, C, P["eps"], P["p"], m=strong(P["positions"] if level else WALLET_POSITIONS))
    if "fold" in terms and L > 0:
        s += least(T, depth, C + 2.0**14, P["fold"], max(P["p"], P["p_a"]), names=16, walk=2.0**14)
    if "c1" in terms:
        s += col(T, depth, C + cap, P["p_a"], 2 * P["p_a"])
    if "c2" in terms:
        s += col(T, depth, C + cap, 182 * P["p_a"], 364 * P["p_a"])
    if "theft" in terms:
        s += device(T, depth, C)
    return s


def crossing(f, level=1.0):
    """log2 of the T at which f(T) reaches `level`."""

    def value(x):
        try:
            return f(2.0**x)
        except OverflowError:
            return float("inf")

    lo, hi = 0.0, 330.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if value(mid) < level else (lo, mid)
    return lo


def tenth(x):
    """Rounds down to a tenth, except that a value within 0.005 below a tenth gives that tenth."""
    return f"{floor((x + 0.005) * 10) / 10:.1f}"


def bits(P, terms, depths=(None,), level=1.0, **kw):
    """Bits at each depth. A keyword whose value is a function is evaluated at T."""

    def at(T, D):
        return bound(T, D, P, terms, **{k: v(T) if callable(v) else v for k, v in kw.items()})

    return " / ".join(tenth(crossing(lambda T: at(T, D), level)) for D in depths)


D62, D40 = 2.0**62, 2.0**40
TRIPLE = (None, D62, D40)
SUPPLY, BLOCK = ("tower", "fold", "c1"), ("tower", "fold", "c1", "c2")

if __name__ == "__main__":
    P1, P2, PD = SETS["P1 as specified"], SETS["P2 as specified"], SETS["wide PD"]
    print("Inputs")
    print(f"  log2 C_* at L = 14: {log2(load(P1)):.1f}, and {log2(load(P2)):.1f} at wider digests")

    print("Bits")
    print("  fold + c1, any depth, P1 and P2:", bits(P1, ("fold", "c1")), bits(P2, ("fold", "c1")))
    print(
        "  classical attacker, P1, c1 and c1 + c2:",
        *(tenth(crossing(lambda C: bound(0, None, P1, w, classical=C))) for w in (("c1",), ("c1", "c2"))),
    )
    print("  wide PD at any depth, one layer and L = 14:", bits(PD, ("layer",)), bits(PD, SUPPLY))
    print("  log2 of the bound, supply integrity, P1 as specified, L = 14, any depth:")
    for t in (None, 20, 40, 56):
        T = 2.0**t if t else 0
        f = forms(T, None, load(P1), P1["eps"], P1["p"])
        print(
            f"    T = {'2^%d' % t if t else 0}: {log2(bound(T, None, P1, SUPPLY)):.1f},"
            f" each level by Theorem 1({min(f, key=f.get)})"
        )

    print("Meeting the targets (supply at 1, at 1/2; blocking at 1, at 1/2), L = 14, any depth")
    for s in (
        (133, 256, 256, 192),
        (134, 256, 256, 192),
        (264, 392, 386, 320),
        (262, 392, 392, 320),
        (263, 392, 392, 320),
        (261, 400, 400, 320),
        (262, 400, 400, 320),
    ):
        P = parameters(*s)
        print(
            f"  eps 2^-{s[0]}, n {s[1]}, n_a {s[2]}:",
            *(bits(P, w, level=x) for w in (SUPPLY, BLOCK) for x in (1.0, 0.5)),
        )
    print("  one layer at depth 2^62, eps 2^-192.3, N 2^29 (with slack, without):")
    for n in (328, 336, 344, 352):
        run = lambda **kw: tenth(crossing(lambda T: least(T, D62, ONE_LAYER_LOAD, 2**-192.3, 2.0**-n, **kw)))
        print(f"    n {n}:", run(m=2**14.4, slack=(2.0**-160, 2.0**29, 128)), run(m=2.0**29 + 2 * CLASSES))

    print("What the figures depend on (supply integrity, L = 14)")
    print("  P1 as specified:", bits(P1, SUPPLY, TRIPLE))
    print("  2^48 parts:", bits(P1, SUPPLY, TRIPLE, parts=48))
    print(
        "  C' = T:",
        bits(P1, SUPPLY, TRIPLE, classical=lambda T: T),
        "; wide PD:",
        bits(PD, SUPPLY, (D62,), classical=lambda T: T),
    )
    for c in (80, 83):
        print(
            f"  c1 with C_0 = 2^{c}:",
            bits(P1, ("c1",), TRIPLE, cap=2.0**c),
            "; supply:",
            bits(P1, SUPPLY, TRIPLE, cap=2.0**c),
        )
    for g in (1.1, 2.0):
        print(f"  each counterpart multiplies T by {g}:", bits(P1, SUPPLY, growth=g))
    print("  collision terms with the constant 6 (8/3 T^3 p, 12 D T^2 p):")
    for n in (256, 384):
        for name, k in (("c1", 1), ("c1 + c2", 183)):
            six = [tenth(crossing(lambda T: k * (12 * D * T**2 if D else 8 / 3 * T**3) * 2.0**-n)) for D in TRIPLE]
            print(f"    n_a {n}, {name}:", " / ".join(six))

    print("Theft, P1 as specified")
    print("  the device's term alone:", bits(P1, ("theft",), TRIPLE))
    for name, w in (("burning", SUPPLY), ("blocking", BLOCK)):
        print(f"  {name}, L = 14:", bits(P1, w + ("theft",), TRIPLE), "; L = 0:", bits(P1, w + ("theft",), TRIPLE, L=0))

    print(
        "Section G: one layer at depth 2^62, eps 2^-193, n 352, N 2^25.5:",
        tenth(crossing(lambda T: least(T, D62, ONE_LAYER_LOAD, 2.0**-193, 2.0**-352, m=2**25.5 + 2 * CLASSES))),
    )
