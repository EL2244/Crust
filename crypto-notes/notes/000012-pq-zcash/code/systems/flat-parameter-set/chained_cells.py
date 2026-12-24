#!/usr/bin/env python3
"""The classical bounds of Section 4, with ideal oracles and on the chained BLAKE2b oracles of F9.

Each pair is log2 of the work T at which a bound reaches 1/2 and 2^-20, rounded down.
Finders run in time s*T, the finder for names in time u*T, and query counts stay at T.
The gap of the transfer theorem is below 2^-69 here, and is left out.
"""

from functools import lru_cache
from math import factorial, floor, log2

GROUND = [18] * 6 + [20]
TYPES = 2**10
SHAPES = [(9493, 6496), (17685, 12960)]  # agreement A and dimension k of the two proofs of F4

# eps: round errors in bits; block: round error of the block proof in bits; d, omega, node: bytes of
# the digests, a commitment and a proof node; K: list sizes; late: the extractor of Theorem 5;
# budget: Lemma (budget).
W = dict(
    eps=[119.46, 125, 119.7, 120.7, 115.6, 113.2, 110.95],
    block=134,
    columns=63488,
    d=[59] * 7,
    K=[1] * 7,
    omega=60,
    node=64,
    names=254,
    keyed=False,
    late=False,
    budget=False,
)
A = dict(
    W, eps=[119.5, 125, 119.7, 120.7, 115.6, 116, 111.5], block=133, columns=65536, omega=61, names=255, budget=True
)
U = dict(A, d=[40] * 7, K=[3] * 7)
C = dict(A, d=[30] + [29] * 5 + [31], K=[20] + [40] * 5 + [10], node=62, block=128, keyed=True, late=True)


def crossing(f, target, hi):
    """log2 of the work at which the increasing function f of log2(work) reaches the target."""
    lo = 10
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(mid) > target else (mid, hi)
    return lo


@lru_cache(None)
def work_factor(bits, K=1):
    """For K + 1 inputs with one digest, on a sponge of capacity 512."""
    if K == 1:
        return 2 ** (min(bits / 2, 255.5) - 0.5)  # the birthday bound, limited by the sponge's capacity
    chance = lambda x: 2 ** min((K + 1) * x - K * bits - log2(factorial(K + 1)), 0) + 2 ** (2 * x - 512)
    return 2 ** (crossing(chance, 0.5, 256) - 0.5)


def supply(T, p, s, u):
    keyed = p["keyed"] * 2**-245.5  # 1 / W_F, by Assumption KT
    wide, node = 1 / work_factor(8 * p["omega"]) + keyed, 1 / work_factor(8 * p["node"])
    digests = [1 / work_factor(8 * d, K) for d, K in zip(p["d"], p["K"])]
    rounds = nodes = 0
    for agree, k in SHAPES:
        chi = [(p["columns"] + 1) * wide] + [0] * 6
        if p["late"]:
            varpi = 1 + agree / ((agree - k - 97) // 2 + 1)
            chi[0], chi[6] = varpi * p["columns"] * node, varpi * agree * node + (agree + 1) * wide
            nodes = max(nodes, varpi * node)
        rounds = max(
            rounds,
            *(K * 2.0**-b * (2**-e + s * T * (w + c)) for K, b, e, w, c in zip(p["K"], GROUND, p["eps"], digests, chi)),
        )
    combine = max if p["budget"] else sum
    return (
        T * combine((2.0 ** -p["block"], rounds))
        + T * T * (4.25 * 2.0**-256 + 2.0**-512)
        + s * T * (TYPES * (sum(digests) + nodes) + 2 * wide + 2**31 * keyed)
        + u * T / work_factor(p["names"])
    )


def six_events(T, p, s, u):
    """Adds the signer S0 at its ideal value of 126.9 bits, and Stop. Leaves out del."""
    stop = sum(s * T / work_factor(8 * d, min(K, 2)) for d, K in zip(p["d"], p["K"]))
    return supply(T, p, s, u) + s * T * 2**-126.9 + TYPES * stop + 2 * T * T * 2.0**-256


def privacy(T, p, s, u):
    """Theorem B in the form of Theorem B3. Leaves out prf, spr, del, euf and pm."""
    d1 = 8 * p["d"][0]
    stale = 2.0 ** (3 - d1 - GROUND[0] if d1 <= 256 else 2 - d1)
    return (
        supply(T, p, s, u)
        + s * T * (2 / work_factor(p["names"]) + 8 / work_factor(8 * p["omega"]))
        + T * 2.0**-128
        + T * T * (2.0**-252 + 2.0**-255 + stale)
    )


def table(title, bound, sets, charges):
    print("%-28s" % title + "".join("%18s" % label for label, _, _ in charges))
    for name, p in sets:
        cells = [
            tuple(
                floor(100 * crossing(lambda x: bound(2.0**x, p, s, u), target, 135)) / 100 for target in (0.5, 2.0**-20)
            )
            for _, s, u in charges
        ]
        print("  %-26s" % name + "".join("   %6.2f / %6.2f" % c for c in cells))


if __name__ == "__main__":
    charges = [
        ("ideal oracles", 1, 1),
        ("chained, 4T", 4, 4),
        ("4T, Lemma 5", 4, 3),
        ("chained, 3T", 3, 3),
        ("3T, Lemma 5", 3, 2),
    ]
    table(
        "supply integrity",
        supply,
        [
            ("W", W),
            ("W, F1, budget, omega = 61", dict(W, omega=61, names=255, budget=True)),
            ("A, omega = 60", dict(A, omega=60)),
            ("A", A),
            ("A, Theorem 5", dict(A, late=True)),
            ("U", U),
            ("U, keyed trees", dict(U, keyed=True)),
            ("U, 36 bytes", dict(A, d=[36] * 7, K=[4] * 7)),
            ("U, Theorem 5", dict(U, late=True)),
            ("C, Theorem 5", C),
        ],
        charges,
    )
    table("six events, signer S0", six_events, [("A", A), ("U", U), ("C", C)], charges[:2])
    table("privacy", privacy, [("W", W), ("A", A), ("U", U), ("C", C)], charges[:2] + charges[3:4])
