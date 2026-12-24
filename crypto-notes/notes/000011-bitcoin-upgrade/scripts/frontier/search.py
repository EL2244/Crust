#!/usr/bin/env python3
"""Search for the smallest stateless hash-based signature under limits on signing and verification.

Two families are searched (Appendix J): SLH-DSA's algorithms with other constants, and the custom
sets, which have WOTS+C, PORS+FP and layers of unequal height. Formats and the 128-bit security
criterion follow Kudinov and Nick (ePrint 2025/2203, section 13).

Signing cost is in SHA-256 compressions. Verification cost is the worst case, in calls to a
compression function with one or eight lanes. Run directly, this checks the model against
published tables and against hashsig.cpp, and prints the search results. Needs numpy and g++.
"""

import platform
import subprocess
import tempfile
from collections import namedtuple
from functools import cache
from math import ceil, comb, exp, expm1, lgamma, log, log1p, log2

import numpy as np

Params = namedtuple("Params", "h d w l sum k t m")  # as in hashsig.cpp
SLH_DSA_128S = Params(63, 7, 16, 35, 0, 14, 14 << 12, 0)
SHRINCS = Params(45, 5, 16, 35, 0, 10, 10 << 13, 0)
MAX_K, MAX_M = 30, 330


def blocks(nodes):
    """SHA-256 compressions to hash this many 16-byte nodes under a tweak."""
    return ceil((31 + 16 * nodes) / 64)


def heights(h, d):
    """A total height h, split as evenly as possible among d layers."""
    return [(h + d - 1 - i) // d for i in range(d)]


@cache
def security(load, k, t, pors):
    """-log2 Pr[a digest's secrets are all revealed], at 2^load signatures per few-time key."""
    mean, total = 2.0**load, 0
    for r in range(1, int(2 * mean) + 100):
        hit = log(comb(min(t, k * r), k) / comb(t, k)) if pors else k * log(-expm1(r * log1p(-k / t)))
        total += exp(hit - mean + r * log(mean) - lgamma(r + 1))
    return -log2(total)


@cache
def wots_trials(w, l, total):
    """Expected counters until a 128-bit hash encodes l base-w digits with the given sum."""
    return 2**128 / sum(
        (-1) ** j * comb(l, j) * comb(total - j * w + l - 1, l - 1) for j in range(total // w + 1)
    )


@cache
def subsets(t):
    """Entry [k, m] counts the k-subsets of a t-leaf heap that need m authentication nodes."""
    out = np.zeros((MAX_K + 1, MAX_M))
    if t == 1:
        out[1, 0] = 1
    else:
        half = 1 << (t.bit_length() - 2)
        left = min(2 * half, t - half)
        a, b = subsets(left), subsets(t - left)
        for k in range(1, MAX_K + 1):
            out[k] = sum(np.convolve(a[i], b[k - i])[:MAX_M] for i in range(k + 1))
    out[0, 1] = 1
    return out


def pors_trials(k, t, m):
    """Expected digests until one names k distinct leaves that need at most m authentication nodes."""
    distinct = np.prod(1 - np.arange(k) / t) * (1 - 2**32 % t / 2**32) ** k
    return comb(t, k) / max(subsets(t)[k, : m + 1].sum(), 1e-100) / distinct


def few_time(k, t, m, lanes=8):
    """(bytes, signing, verification) for the randomizer and few-time signature."""
    if not m:
        a = int(log2(t // k))
        return 16 * (1 + k * (a + 1)), 3 * t, 4 + (a + 1) * ceil(k / lanes) + blocks(k)
    digest = 2 + ceil((k + 3) / 8)
    tree = 2 * k + m - 1 if lanes == 1 else sum(ceil(min(k, 2**z) / lanes) for z in range(t.bit_length() + 1))
    return (
        16 * (2 + k + m),
        3 * t + (digest + 1 + k / 2) * pors_trials(k, t, m),
        digest + tree,
    )  # k/2: sorting


@cache
def one_time(w, l, total, lanes):
    """(bytes, counter search, verification) for a one-time signature. A total of 0 means a checksum."""
    if total:  # the second factor allows for adding up the digits
        steps, grind = l * (w - 1) - total, wots_trials(w, l, total) * (1.2 + w**l / 2**128)
    else:
        n = int(128 / log2(w))
        steps, grind = (
            max(c + sum(w - 1 - c // w**i % w for i in range(l - n)) for c in range(n * (w - 1) + 1)),
            0,
        )
    return 16 * l + 4 * bool(total), grind, max(w - 1, ceil(steps / lanes)) + blocks(l) + bool(total)


def hypertree(h, d, w, l, total, lanes=8):
    """(bytes, signing, verification) for all the layers."""
    size, grind, verify = one_time(w, l, total, lanes)
    leaves = sum(max(8, 2**x) for x in heights(h, d))
    return 16 * h + d * size, leaves * (l * w + blocks(l) + 1) + d * (grind + l * w * 0.6), h + d * verify


def cost(p, lanes=8):
    """(bytes, signing, verification) for a whole signature, without SHRINCS's mode byte."""
    return tuple(a + b for a, b in zip(hypertree(*p[:5], lanes), few_time(*p[5:], lanes)))


def keygen(p):
    """Work to build the top tree, which is the lowest in height."""
    return 2 ** heights(p.h, p.d)[-1] * (p.l * p.w + blocks(p.l) + 1) - 1


@cache
def checksum_steps(w):
    """Entry x is the probability that checking a Winternitz signature with a checksum takes x chain steps.
    If log2(w) does not divide 128, the last digit is padded with zero bits on the right."""
    b = int(log2(w))
    n = ceil(128 / b)
    extra = int(log2(n * (w - 1)) / b) + 1
    last = np.arange(w) % 2 ** (n * b - 128) == 0
    total = last / last.sum()
    for _ in range(n - 1):
        total = np.convolve(total, np.ones(w) / w)
    out = np.zeros((n + extra) * w)
    for c, chance in enumerate(total[::-1]):  # the checksum c is also the steps left in the first n chains
        out[c + sum(w - 1 - c // w**i % w for i in range(extra))] += chance
    return np.trim_zeros(out, "b")


@cache
def few_time_options(load, slh_dsa):
    """Secure few-time signatures, in order of rising signing cost and falling size."""
    found = []
    for k in range(5, MAX_K + 1):
        sizes = (
            [k << a for a in range(4, 22)]
            if slh_dsa
            else [c << a for a in range(6, 21) for c in range(8, 16)]
        )
        t = next((t for t in sizes if security(load, k, t, not slh_dsa) >= 128), None)
        for m in [] if not t else [0] if slh_dsa else range(1, MAX_M):
            found.append((*few_time(k, t, m), k, t, m))
    best = []
    for row in sorted(found, key=lambda r: r[1]):
        if row[1] < 1e9 and (not best or row[0] < best[-1][0]):
            best.append(row)
    return np.array(best)


@cache
def hypertree_options(h, slh_dsa):
    if slh_dsa:
        ots = [(4, 68, 0), (16, 35, 0), (256, 18, 0)]
    else:
        ots = [
            (2**b, l, s)
            for b in range(2, 10)
            for l in range(ceil(108 / b), 128 // b + 1)
            for s in {l * (2**b - 1) * pct // 100 for pct in range(50, 82, 2)}
            if wots_trials(2**b, l, s) < 2**25
        ]
    return np.array(
        [
            (*hypertree(h, d, *o), h, d, *o)
            for d in range(1, 17)
            for o in ots
            if 3 <= h / d <= 20 and h - ceil(h / d) <= 64 and not (slh_dsa and h % d)
        ]
    ).reshape(-1, 8)


def smallest(log_signatures, sign, verify=1e9, slh_dsa=False):
    """The smallest set within both limits, ties going to the faster verifier, or None."""
    found = []
    for h in range(log_signatures - 7, log_signatures + 13):
        a, b = hypertree_options(h, slh_dsa), few_time_options(log_signatures - h, slh_dsa)
        a = a[(a[:, 1] < sign) & (a[:, 2] < verify)]
        size, s, v = (a[:, None, i] + b[None, :, i] for i in range(3))
        score = np.where((s <= sign) & (v <= verify), size + v / 1e6, np.inf)
        if np.isfinite(score).any():
            i, j = np.unravel_index(score.argmin(), score.shape)
            found.append((score[i, j], Params(*map(int, [*a[i, 3:], *b[j, 3:]]))))
    return min(found)[1] if found else None


def describe(p, log_signatures):
    size, sign, verify = cost(p)
    return (
        f"{size} B, sign {sign / 1e6:.2f}M, verify {cost(p, 1)[2]} ({verify} with 8 lanes), "
        f"{security(log_signatures - p.h, p.k, p.t, p.m > 0):.1f} bits: {' '.join(map(str, p))}"
    )


if __name__ == "__main__":
    assert cost(SLH_DSA_128S)[0] == 7856 and cost(SHRINCS)[0] == 5776
    print("1. The seven WOTS+C / PORS+FP rows of Kudinov and Nick's Tables 1 and 2.")
    print("   m is solved from the published size; hash calls are then predicted (published in brackets).")
    for q, h, d, a, k, w, size, sign, search, verify in [
        (40, 44, 4, 16, 8, 16, 4480, 603, 24, 1118),
        (40, 40, 5, 14, 11, 256, 4036, 601, 23, 10380),
        (30, 36, 3, 14, 9, 16, 3788, 707, 31, 865),
        (30, 33, 3, 15, 9, 16, 3900, 421, 16, 872),
        (30, 32, 4, 14, 10, 256, 3440, 489, 20, 8317),
        (20, 24, 2, 16, 8, 16, 3128, 603, 24, 614),
        (20, 20, 2, 15, 10, 256, 2856, 991, 53, 4229),
    ]:
        l, t = int(128 / log2(w)), k << a
        s = l * (w - 1) // 2
        m, rest = divmod(size - hypertree(h, d, w, l, s)[0] - 16 * (2 + k), 16)
        assert rest == 0
        grind = 2 * pors_trials(k, t, m) + d * wots_trials(w, l, s)
        ours = (d * 2 ** (h // d) * (l * w + 2) + 3 * t + grind) / 1e4, grind / 1e4, d * (s + 2) + h + 2 * k + m
        print(
            f"   {size} B: sign {ours[0]:.0f}e4 [{sign}e4], search {ours[1]:.0f}e4 [{search}e4], "
            f"verify {ours[2]} [{verify}], {security(q - h, k, t, True):.1f} bits"
        )
        assert (round(ours[0]), round(ours[1]), ours[2] - (k - 1)) == (sign, search, verify)
    print("   Our verification count is higher by k - 1 in each row, the number of nodes where k Merkle paths join.")

    _, S, V = cost(SHRINCS)
    print("\n2. Smallest sets. Limits are multiples of SHRINCS's costs:\n  ", describe(SHRINCS, 40))
    for slh_dsa in (True, False):
        for q in (20, 30, 40, 64):
            for s, v in ((1, 1), (1, 100), (2, 1), (10, 1), (10, 100)):
                p = smallest(q, s * S, v * V, slh_dsa)
                print(
                    f"   {'SLH-DSA' if slh_dsa else 'custom'}, 2^{q}, sign x{s}, verify x{v}:",
                    p and describe(p, q),
                )

    print("\n3. The model against the calls that hashsig.cpp makes (in brackets), and key generation")
    with tempfile.TemporaryDirectory() as tmp:
        eight = "-mavx2" if platform.machine() == "x86_64" else "-D__AVX2__"
        for lanes, flags in (1, ""), (8, eight):
            subprocess.check_call(f"g++ -O2 {flags} hashsig.cpp -o {tmp}/{lanes}", shell=True)
        found = smallest(20, S, V, True), smallest(20, S, V), smallest(40, S, V), smallest(40, 10 * S, 100 * V)
        for p in SHRINCS, SLH_DSA_128S, Params(44, 4, 16, 32, 240, 8, 8 << 16, 97), *found:
            one, wide = (
                [float(x) for x in subprocess.check_output([f"{tmp}/{n}", "count", *map(str, p)]).split()]
                for n in (1, 8)
            )
            searches = p.m and p.d * one_time(*p[2:5], 1)[1] + few_time(*p[5:])[1] - 3 * p.t
            model = cost(p)[1] - searches, cost(p, 1)[2], cost(p)[2]
            print(
                f"   {cost(p)[0]} B: sign without searches {model[0]:.0f} [{one[0]:.0f}], "
                f"verify {model[1]} [{one[3]:.0f}], with 8 lanes {model[2]} [{wide[3]:.0f}], "
                f"key generation {keygen(p)}"
            )
            assert abs(model[0] / one[0] - 1) < 1e-3 and 0 <= model[1] - one[3] <= 1 and 0 <= model[2] - wide[3] <= 10
            digest = few_time(*p[5:], 1)[2] - (2 * p.k + p.m - 1)
            assert not p.m or one[1:3] == [1, 1 + digest]  # hashes for each try of the two searches

    print("\n4. Verifying SHRINCS, in compressions, when each layer's digits are uniform or the worst of 2^x tries")
    steps = checksum_steps(16)
    rest = cost(SHRINCS, 1)[2] - 5 * (len(steps) - 1)
    print(f"   average {rest + 5 * steps @ np.arange(len(steps)):.1f}, worst case {cost(SHRINCS, 1)[2]}")
    tail = np.cumsum(steps[::-1])[::-1]
    for x in 20, 40, 60:
        print(f"   2^{x} tries for each layer: {rest + 5 * np.flatnonzero(tail >= 2.0**-x).max()}")
