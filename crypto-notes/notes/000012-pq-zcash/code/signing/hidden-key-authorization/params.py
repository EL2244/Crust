# Byte counts and bound arithmetic of the four parameter sets.
from math import log2, log
from random import Random


def size(nw, e, tau, k, lam, nu, cb, T=None):
    return nu + nw + (tau - 1) * (nw + 2 * e) + 3 * e + tau * k // 8 + 2 * cb + (T or tau * k) * lam + tau * nu


def lvl(a, nu, t):
    lo, hi = 0, 300
    for _ in range(60):
        m = (lo + hi) / 2
        if 2 ** (m - a) + 2 ** (2 * m - nu - 1) < t:
            lo = m
        else:
            hi = m
    return round(lo, 2)


# Pool bytes per transaction at 2^32 and 2^26 rows: clear (c), and compressed in the two decoding regimes (j, u).
# They are the columns clear, Johnson and unique at batch 1024, domain 2^15, in
# code/systems/gray-box-pool-supply/parameters.out.
P1 = dict(c32=49837, j32=2641, u32=2993, c26=43997, j26=2518, u26=2863)
P2 = dict(c32=101328, j32=7516, u32=8621, c26=87396, j26=7017, u26=8112)
for n, nw, e, tau, lam, nu, cb, z1, z2, P in [
    ("short", 200, 16, 15, 16, 32, 2, 7, 9, P1),
    ("aes128", 200, 16, 15, 32, 32, 2, 7, 9, P1),
    ("aes256", 473, 16, 15, 32, 32, 2, 7, 9, P1),
    ("p2", 473, 32, 31, 32, 48, 3, 9, 9, P2),
]:
    s = size(nw, e, tau, 8, lam, nu, cb)
    d1 = log2(tau * (tau + 1) / 2) - z1 - 8 * e
    d2 = 1 - z2 - 8 * tau
    c = [2 ** (8 * cb) * log2(1 - 2.0**-z) for z in (z1, z2)]
    cap = max(c) + log2(1 + 2.0 ** max(min(c) - max(c), -900))
    qt = log2(2.0 ** (-8 * e) + 2 * 2.0 ** (-8 * tau) + 2.0 ** max(cap, -900))
    a = -max(d1, d2, -8 * lam)
    mac = tau * (32 + e)
    print(
        n,
        "bytes",
        s,
        "d1",
        round(d1, 2),
        "d2",
        d2,
        "cap",
        round(cap, 1),
        "per call",
        round(qt, 3),
        "q=2^64",
        round(qt + 64, 1),
        "q=2^94",
        round(qt + 94, 1),
        "reach 1/2,1",
        lvl(a, 8 * nu, 0.5),
        lvl(a, 8 * nu, 1),
    )
    print(
        "  totals",
        {k: v + s for k, v in P.items()},
        "GB/day 100/s",
        round(s * 8.64e6 / 1e9, 1),
        "TB/day 50k/s",
        round(s * 4.32e9 / 1e12, 1),
    )
    print(
        "  mac link +",
        mac,
        "=",
        s + mac,
        round(100 * mac / s, 1),
        "% calls per leaf",
        -(-(nw + 2 * e + nu) // 64),
        "->",
        -(-(nw + 3 * e + 32 + nu) // 64),
        "corrections",
        nw + (tau - 1) * (nw + 2 * e),
        "free bytes",
        nu + tau * lam,
        "64B calls",
        tau * 256 * (-(-(nw + 2 * e + nu) // 64) + 1) + tau * 256 * nu // 64 + tau * (nw + 2 * e) // 64,
        "RAM rows",
        (2 * nw + 2 * e + (16 if nw > 200 else 0)) * e + 9 * (nw + 2 * e),
    )


# One interleaved tree (Baum et al., ePrint 2024/490) with a 3-byte second counter. T = 102 is our choice of cap on the
# co-path.
def copath(delta, tau=15, N=256):
    hidden = set()
    for j, a in enumerate(delta):
        x = tau * N + a * tau + j
        while x:
            hidden.add(x)
            x //= 2
    return len(hidden) - 2 * tau + 1


rng = Random(1)
share = sum(copath([rng.randrange(256) for _ in range(15)]) <= 102 for _ in range(20000)) / 20000
print(
    "one tree T=102: share of 20000 sampled challenges within the cap",
    share,
    "per call",
    round(log2(2.0**-128 + 2 / (share * 2.0**120)), 1),
)
print("one tree T=102", size(200, 16, 15, 8, 32, 32, 2, 102) + 1, size(473, 16, 15, 8, 32, 32, 2, 102) + 1)
print(
    "constraints",
    52 + 13 * 16 + 1 + 4 + 11 * 16 + 32,
    "p0",
    (255 / 256) ** 200,
    (255 / 256) ** 473,
    "loss",
    log2(2.01 / 0.156),
    2.01 / 0.156,
)
# The pool's counting terms with 8 more bits for the class byte. 767.1 is from its Lemma 3, with a 1024-bit address, and
# 778 is the 770 of its row term plus 8.
# 896 and 1024 are log2 |E| at P1 and P2, and 16 is the number of grinding bits of chi beyond log2 n. "nb" is where the
# ledger's oracle terms reach 1.
print(
    "class byte: address",
    767.1 + 8 - 1024,
    "row P1",
    log2(2.0 ** (778 - 16 - 896) + 2.0**-144),
    "row P2",
    778 - 16 - 1024,
    "nb",
    lvl(127.9, 245.9, 1),
)
print("ledger: oracle terms reach 1/2 at", lvl(127.9, 245.9, 0.5))
# Proposition 5: the bytes t_i of the odd rounds are 80 for AES-128 and 17 + 6 * 32 for AES-256.
print("linear digest bound", *[(t + 16) * 15 - 48 for t in (80, 17 + 6 * 32)])
# The share of one-wayness in each call to Sign, if a trial key takes the time of one hash call and the reduction spends
# the calls of Check (sets.out). AES-256 is by Lemma 1(c) at U = 2^30; an AES-128 target has about two preimages.
print(
    "one-wayness per call: AES-256",
    round(log2(2.01 / 0.156 * 2**30 * 40197) - 256, 1),
    "AES-128",
    round(log2(2 * 24829) - 128, 1),
)
# Proposition 7(b) at Q = 2^64, where the terms Q delta_2 and Q eps' of Theorem 3 give 2^-63.
print("faulted unlocks that void the bound, for c = 7 and 1:", [round(63 / log2(c + 1)) for c in (7, 1)])
print("calls per leaf with 32-byte reads", [-(-(nw + 32 + 32) // 32) for nw in (473, 200)])
# The pool's part on the device at P1: G_1 once and G_2 for two outputs in two runs (10 and 8 blocks in the pool's
# parameters.out), and the matrix R with the class column. The cycles are those of device.out.
print("pool's part: AES blocks", 10 + 2 * 2 * 8, "bytes of R", 128 * 65)
print("seconds for two runs at 64 MHz + 12%", [round(c * 1.12 / 64e6, 2) for c in (139099292, 77964659)])
# Both runs try the same counters. The number of tries for z bits is geometric. The totals are the means of sets.out.
sd = 2 * sum((1 - 2.0**-z) * 4.0**z for z in (7, 9)) ** 0.5
print(
    "grinding, two runs: mean calls",
    2 * (2**7 + 2**9),
    "standard deviation",
    round(sd),
    "or",
    [round(100 * sd / c, 1) for c in (83111, 51854)],
    "% of the calls",
)
