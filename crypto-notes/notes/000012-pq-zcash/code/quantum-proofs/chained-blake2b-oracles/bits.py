#!/usr/bin/env python3
"""The flat ledger's bound on supply integrity, with ideal oracles and on the BLAKE2b chain.

Each figure is log2 of the total work T at which the bound reaches 1/2 or 2^-20, rounded down.
Finders run in time s*T, the finder for names in time u*T, and query counts stay at T.
"""

from math import floor, log2

# eps: round errors in bits; b: grinding bits; d: digest bytes; omega: commitment bytes;
# columns: length of the code; kappa: round error of the block proof in bits; names: bits of a name.
BASE = dict(
    eps=[
        -log2(2**16 / (2**112 - 1) + 8 / 2**128),
        128 - log2(315),
        128 - log2(155),
        128 - log2(635),
        128 - log2(1664),
        128 * log2(65536 / 39423),
    ],
    b=[19, 18, 18, 18, 18, 20],
    d=52,
    omega=57,
    columns=65536,
    kappa=116,
    names=254,
)
SET_W = dict(
    eps=[119.46, 125, 119.7, 120.7, 115.6, 113.2, 110.95],
    b=[18] * 6 + [20],
    d=59,
    omega=60,
    columns=63488,
    kappa=134,
    names=254,
)
SET_A = dict(
    eps=[119.5, 125, 119.7, 120.7, 115.6, 116, 111.5],
    b=[18] * 6 + [20],
    d=59,
    omega=60,
    columns=65536,
    kappa=133,
    names=255,
)
TYPES = 2**10


def work_factor(bits):
    return 2 ** ((bits - 1) / 2)


def delta(T):
    """The gap of the transfer theorem."""
    cipher = T * T / 2 * (2.0**-1024 + 2.0**-512) + T * 2.0**-256
    chain = 3 * (T + 1) ** 2 * 2.0**-320
    stops = 2 * T * T * 2.0**-320 + T * 2.0**-1022 + T**4 * 2.0**-768
    return cipher + chain + stops


def bound(T, p, s, u):
    wide, digest = work_factor(8 * p["omega"]), work_factor(8 * p["d"])
    chi = [(p["columns"] + 1) / wide] + [0] * (len(p["b"]) - 1)
    rounds = T * max(2.0**-b * (2**-e + s * T / digest + c * s * T) for e, b, c in zip(p["eps"], p["b"], chi))
    total = (
        T * 2.0 ** -p["kappa"]
        + 4.25 * T * T * 2.0**-256
        + rounds
        + TYPES * len(p["b"]) * s * T / digest
        + 2 * s * T / wide
        + u * T / work_factor(p["names"])
    )
    if s > 1:
        total += delta(T)
    if u < s:  # Lemma N
        total += T * T * 2.0**-320
    return total


def bits(p, s, u=None):
    out = []
    for target in (0.5, 2.0**-20):
        lo, hi = 40, 130
        for _ in range(50):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if bound(2.0**mid, p, s, u or s) > target else (mid, hi)
        out.append(floor(100 * lo) / 100)
    return out


def row(label, sets, s, u=None):
    cells = ["%6.2f / %6.2f" % tuple(bits(p, s, u)) for p in sets]
    print("%-34s %s" % (label, "   ".join(cells)))


if __name__ == "__main__":
    sets = [BASE, SET_W, SET_A]
    wider = [dict(BASE, d=53), dict(SET_W, omega=61), dict(SET_A, omega=61)]
    ground = dict(BASE, b=[20] * 5 + [21])
    print("%-34s %15s   %15s   %15s" % ("", "base set", "set W", "set A"))
    row("ideal oracles", sets, 1)
    for s in (4, 3):
        row("chain, s = %d" % s, sets, s)
        row("  with Lemma N, u = %d" % (s - 1), sets, s, s - 1)
        row("  one byte wider", wider, s)
        row("  more grinding", [ground], s)
    row("chain, s = 5.3", sets, 5.3)
    print("log2 delta at T = 2^124: %.2f" % log2(delta(2.0**124)))
    print(
        "expected grinding tries, base set: %d; with more grinding: %d"
        % tuple(sum(2**b for b in p["b"]) for p in (BASE, ground))
    )
