#!/usr/bin/env python3
"""Compare our search with Faycal's (Appendix J), and count what pruning saves (Chapter 13).

Faycal (https://delvingbitcoin.org/t/3454, posts 1 and 4) holds each design to SHRINCS's security
margin, key generation, average verification and 99th-percentile signing. search.py limits only
mean signing and worst-case verification, at 128 bits.

Costs are SHA-256 compressions, and sizes include SHRINCS's mode byte. Nothing here is timed.
"""

from functools import cache
from math import ceil, log, log2

from search import SHRINCS, Params, blocks, checksum_steps, few_time, heights, one_time, security, wots_trials

KEYGEN, SIGN, AVERAGE, WORST = 292_351, 1_707_229, 1577.6, 2792  # SHRINCS's costs
MARGIN = security(-5, SHRINCS.k, SHRINCS.t, False)
TAIL = log(100)  # a search's 99th percentile, as a multiple of its mean


def tree(height, w, l):
    """Work to build one tree of one-time keys."""
    return 2**height * (l * w + blocks(l) + 1) - 1


@cache
def checksummed(w):
    """Chains, and the mean and most verifier steps, of a Winternitz signature with a checksum."""
    n, steps = ceil(128 / log2(w)), checksum_steps(w)
    return n + int(log2(n * (w - 1)) / log2(w)) + 1, steps @ range(len(steps)), len(steps) - 1


def fips_205(layers, w, k, a):
    """(bytes, key generation, mean signing, mean verification, worst verification) with FIPS 205's algorithms.

    Signing builds every tree in full, except that it does not recompute the top root from the top
    signature. It hashes the message in 7 compressions, as the HMAC key's two blocks are precomputed.
    """
    l, mean, most = checksummed(w)
    size, _, verify = few_time(k, k << a, 0, 1)
    sign = 7 + 3 * (k << a) - k + blocks(k) + sum(tree(x, w, l) for x in layers) - (mean + blocks(l) + layers[-1])
    verify += sum(layers) + len(layers) * blocks(l)
    return (
        1 + size + 16 * (sum(layers) + len(layers) * l),
        tree(layers[-1], w, l),
        sign,
        verify + len(layers) * mean,
        verify + len(layers) * most,
    )


def with_fors(q, widths, uneven):
    """The smallest set for 2^q signatures that keeps SLH-DSA's checksum and few-time keys (FORS)."""
    found = []
    for h in range(q - 6, q + 13):
        for k in range(5, 25):
            a = next((a for a in range(4, 22) if security(q - h, k, k << a, False) >= MARGIN), None)
            for w, d in ((w, d) for w in widths for d in range(1, 9) if a and (uneven or h % d == 0)):
                size, *costs = fips_205(heights(h, d), w, k, a)
                if all(round(x, 1) <= limit for x, limit in zip(costs, (KEYGEN, SIGN, AVERAGE, WORST))):
                    found.append((size, f"w={w} layers={heights(h, d)} k={k} a={a}"))
    return min(found)


def custom(q):
    """The smallest custom set for 2^q signatures, under Faycal's limits."""
    ots = [
        (2**b, l, s)
        for b in range(3, 8)
        for l in range(ceil(108 / b), 128 // b + 1)
        for s in {l * (2**b - 1) * pct // 100 for pct in range(50, 82, 2)}
        if wots_trials(2**b, l, s) < 2**19
    ]
    found = []
    for h in range(q - 4, q + 9):
        few = []
        for k in range(8, 17):
            t = next(
                (
                    c << a
                    for a in range(6, 16)
                    for c in range(8, 16)
                    if security(q - h, k, c << a, True) >= MARGIN
                ),
                0,
            )
            for m in range(60, 200 if t else 0):
                size, sign, verify = few_time(k, t, m, 1)
                few.append((size, 3 * t + TAIL * (sign - 3 * t), verify, k, t, m))
        few = sorted(f for f in few if f[1] < SIGN)
        for d, (w, l, s) in ((d, o) for d in range(2, 8) for o in ots):
            size, grind, verify = one_time(w, l, s, 1)
            sign = sum(tree(x, w, l) for x in heights(h, d)) + d * (TAIL * grind + l + s)
            f = next((f for f in few if sign + f[1] <= SIGN and h + d * verify + f[2] <= AVERAGE), None)
            if f and tree(h // d, w, l) <= KEYGEN:
                found.append((1 + f[0] + 16 * h + d * size, Params(h, d, w, l, s, *f[3:])))
    return min(found)


def pruned(p, bits, cached):
    """Signing work and log2 of the signatures left at 128 bits, with 1 in 2^bits few-time keys kept."""
    layers = p.d - cached
    work = sum(tree(p.h // p.d - x, p.w, p.l) for x in heights(bits, layers)) + 3 * p.t + 5 * 2**bits
    # A forger's digest must also select one of the keys that were kept.
    load = max(x / 10 for x in range(-80, 60) if security(x / 10, p.k, p.t, False) + bits >= 128)
    return work, p.h - bits + load


print("1. SHRINCS in our model (Faycal's figures in brackets)")
_, keygen, sign, average, worst = fips_205([9] * 5, 16, 10, 13)
assert (keygen, round(sign), round(average, 1), worst, round(MARGIN, 2)) == (KEYGEN, SIGN, AVERAGE, WORST, 130.24)
print(
    f"   key generation {keygen} [{KEYGEN}], signing {sign:.0f} [{SIGN}], average verification {average:.1f} "
    f"[{AVERAGE}], worst verification {worst} [{WORST}], margin {MARGIN:.2f} [130.24]"
)

print("\n2. SLH-DSA's algorithms; then with any w and unequal layers (Faycal's retuned sets in brackets)")
for q, posted in (20, 4001), (25, 4401), (30, 5057), (35, 5345), (40, 5777):
    size, parameters = with_fors(q, [2**b for b in range(2, 9)], True)
    assert size == posted
    print(f"   2^{q}: {with_fors(q, [4, 16, 256], False)[0]}; {size} [{posted}]  {parameters}")

print("\n3. Our custom sets under Faycal's limits (their mixed layers, which keep FORS, in brackets)")
for q, posted in (20, 3607), (40, 5131):
    size, p = custom(q)
    print(f"   2^{q}: {size} [{posted}] ", *p)

print("\n4. Pruning, by the share of few-time keys kept. The verifier is unchanged.")
for bits in 0, 8, 12, 13, 14, 16:
    (work, left), (less, _) = pruned(SHRINCS, bits, False), pruned(SHRINCS, bits, True)
    print(
        f"   SHRINCS, 1 in 2^{bits}: 2^{left:.1f} signatures, signing {work / 1e6:.2f}M, "
        f"or {less / 1e6:.2f}M with the top tree cached"
    )
