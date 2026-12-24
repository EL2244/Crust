"""Figures of the lower bounds on the size of an aggregate, on signer sets and on salted merges.

Run: python3 aggregate.py            prints each figure and asserts it
     python3 aggregate.py --controls also changes one constant at a time and shows that an assertion then fails
"""
import math
import sys
from fractions import Fraction as F

import numpy as np

BASE = dict(
    q=8380417, gamma1=2 ** 19, beta=196, tau=49, omega=55,
    signature=3309,        # bytes of an ML-DSA-65 signature
    mean_square=F(407, 1000),  # limit on the mean of (t0 / 4096)^2 over the 1,536 coefficients
    tilt=F(7, 10),         # the exponent in the tail bound for that mean
    load=F(1879, 1000),    # limit on the mean of |c t0|^2 / W^2 over all values of w1
    slope=0.341,           # the line that lies above the Poisson tail
    places=4,              # coefficients that fix the value of a key polynomial at a root
    salt=256, log_calls=30, log_missed=-7,
    log_share=-128,        # a hashed salt may fail for this share of oracles, at up to 2^30 nodes
    level=181,             # work W forges with chance W / 2^181
    weight=16,             # a point that matters has weight 1 / (16 Q_V)
    log_quantum_calls=80,
    quorum=17,
    sample_level=128,      # framing a set fails but for 2^-128, in the theorem on sampled certificates
)
LOG2 = math.log(2)


def floor_to(x, digits):
    return f"{math.floor(x * 10 ** digits) / 10 ** digits:.{digits}f}"


def ceil_to(x, digits):
    return f"{math.ceil(x * 10 ** digits) / 10 ** digits:.{digits}f}"


def hashed_salt(c, digest, other):
    """The largest lambda at which no digest of up to 2^30 nodes has over 2^(salt - lambda) salts above it, but for the allowed
    share of oracles, by a union over nodes, the 2^other values of the further input, digests and sets of salts."""
    for lam in range(c["salt"], 0, -1):
        k = 2 ** (c["salt"] - lam) + 1
        if 30 + other + digest + (c["salt"] - digest) * k - math.lgamma(k + 1) / LOG2 <= c["log_share"]:
            return lam


def poisson_tail(mean, k):
    """The chance that a Poisson variable is at least k."""
    term, below = math.exp(-mean), 0.0
    for i in range(k):
        below += term
        term *= mean / (i + 1)
    return max(0.0, 1 - below)


def line_holds(slope, k):
    """g(V) = Pr[Poisson(sqrt(1536 V) + 0.7 V) >= k] lies under slope * V for all V > 0."""
    g = lambda v: poisson_tail(math.sqrt(1536 * v) + 0.7 * v, k)
    small = (math.sqrt(1536) + 0.7) ** 4 / (k * (k - 1) * (k - 2) * (k - 3)) <= slope  # V <= 1: fourth factorial moment
    grid = all(g(1 + 0.005 * (i + 1)) <= slope * (1 + 0.005 * i) for i in range(math.ceil((1 / slope - 1) / 0.005)))
    return small and grid  # g rises, and slope * V >= 1 beyond the grid


def sampled_hint_rate(c, width, samples=4000):
    """The chance of at most omega hints for a uniform w, averaged over sampled keys and challenges."""
    rng = np.random.default_rng(1)
    t = rng.integers(0, c["q"], size=(samples, 6, 256)) % 8192
    t0 = np.where(t > 4096, t - 8192, t)
    e = np.zeros_like(t0)
    places = np.argsort(rng.random((samples, 256)), axis=1)[:, :c["tau"]]
    signs = rng.integers(0, 2, size=(samples, c["tau"])) * 2 - 1
    twice = np.concatenate([-t0, t0], axis=2)
    index = np.arange(256)
    for a in range(c["tau"]):
        at = (256 - places[:, a])[:, None, None] + index[None, None, :]
        e += signs[:, a, None, None] * np.take_along_axis(twice, np.broadcast_to(at, e.shape), axis=2)
    p = np.maximum(np.abs(e) - c["beta"], 0).reshape(samples, -1) / width
    count = np.zeros((samples, c["omega"] + 1))
    count[:, 0] = 1
    for i in range(p.shape[1]):
        moved = count[:, :-1] * p[:, i, None]
        count *= 1 - p[:, i, None]
        count[:, 1:] += moved
    return count.sum(axis=1).mean()


def quantum_error(c):
    """log2 of the sum of all error terms of the bound for calls in superposition, with hedged signers."""
    n, calls, cap = 2.0 ** 20, 2.0 ** c["log_quantum_calls"], 13107
    guess = 2.0 ** -256 + 2.0 ** -512
    kappa, nu = n * n * 2.0 ** -255, 2.0 ** -255
    eta = kappa + n * nu + cap * 2.0 ** -295 + 2 * calls * math.sqrt(nu * (1 + 2.0 ** -50))
    zeta = n * n * guess + 2 * calls * math.sqrt(n * guess)
    return math.log2(kappa + n * (2.0 ** -54 + 4 * eta) + 4 * (n + 1) * zeta)


def log2_comb(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / LOG2


def sampled(c, held, bad, bits, ground=0, more=0, a=0.5):
    """Theorem 13: the largest k with rho(k - 1) >= 2 eps / a at eps = 2^(ground - level), and kB at Q_V = 2^more k."""
    k = 0
    while k <= bad and log2_comb(bad, k) - log2_comb(held, k) >= math.log2(2 / a) + ground - c["sample_level"]:
        k += 1
    calls = math.log2(math.comb(2 ** more * k, k))
    return k, math.floor((k * bits - calls - math.log2(2 / a) - 1) / 8000)


def figures(c, sample=True):
    q, k = c["q"], c["omega"] + 1
    gamma2 = (q - 1) // 32
    cell, width = 2 * gamma2 + 1, 2 * (gamma2 - c["beta"]) - 1
    w1_bits = 1536 * math.log2((q - 1) // (2 * gamma2))
    attempt = 1536 * math.log2(q / cell)
    z_test = ((2 * (c["gamma1"] - c["beta"]) - 1) / (2 * c["gamma1"])) ** 1280
    low_test = (16 * width / q) ** 1536
    box = z_test * low_test
    ratio = (cell / width) ** 1536 / z_test
    # the key
    sizes = [min(j, 8192 - j) for j in range(8192)]
    m2, m4, m6 = (sum(d ** e for d in sizes) for e in (2, 4, 6))
    x = c["tilt"]
    period = 8192 + x * m2 / 4096 ** 2 + x ** 2 / 2 * m4 / 4096 ** 4 + 2 * x ** 3 / 9 * m6 / 4096 ** 6
    moment = ((q - 1) // 8192 * period + 1) / q
    log_long = 1536 * (math.log(moment) - x * c["mean_square"]) / LOG2
    log_zero = 8 - 5 * c["places"] * math.log2(9)
    rare = 2.0 ** log_zero + 2.0 ** -56 + 13108 * 2.0 ** -295 + 2.0 ** (36 - 384)
    mean_load = float(c["tau"] * F(4096, width) ** 2 * 1536 * c["mean_square"])
    # the hints
    pairs = 1 - 1536 / (k * (k - 1)) * float(c["load"])
    poisson = 1 - c["slope"] * float(c["load"])
    bits, sharp = w1_bits + math.log2(pairs), w1_bits + math.log2(poisson)
    largest = 49 * 4096 / width
    xi = 2.0 ** c["log_missed"]
    node = (1 - xi) * (c["salt"] - c["log_calls"]) + xi * math.log2(xi) + (1 - xi) * math.log2(1 - xi)
    lam = hashed_salt(c, 256, 0)
    rows = [
        ("bits of w1", f"{w1_bits:.0f}", "6144"),
        ("min-entropy of w1 in one attempt, bits", floor_to(attempt, 3), "6143.996"),
        ("bits a signer from a cap of 814 attempts alone", floor_to(attempt - math.log2(814), 1), "6134.3"),
        ("bits a signer from a cap of 13,107 attempts alone", floor_to(attempt - math.log2(13107), 1), "6130.3"),
        ("the same in whole bytes", str(math.floor((attempt - math.log2(13107)) / 8)), "766"),
        ("share that the test on z leaves", f"{z_test:.4f}", "0.6189"),
        ("share that the test on low bits leaves", f"{low_test:.4f}", "0.3157"),
        ("both shares together", floor_to(box, 4), "0.1953"),
        ("a whole cell against the box, at most", ceil_to(ratio, 1), "5.2"),
        ("log2 of the chance that s1 vanishes at a root", ceil_to(log_zero, 1), "-55.3"),
        ("exponential moment of one coefficient of t0", ceil_to(float(moment), 4), "1.2933"),
        ("log2 of the chance that t0 is long, at most -56", str(log_long <= -56), "True"),
        ("all rare events of a key, at most 2^-54", str(rare <= 2.0 ** -54), "True"),
        ("mean load of a key within the limit", ceil_to(mean_load, 4), "1.8762"),
        ("it leaves two gaps of 0.001 below the limit on the load", str(mean_load + 0.002 < c["load"]), "True"),
        ("largest load", ceil_to(1536 * largest ** 2, 0), "226"),
        ("chance of at most 55 hints, by pairs, at least", floor_to(pairs, 4), "0.0629"),
        ("bits a signer, by pairs", floor_to(bits, 1), "6140.0"),
        ("pass rate by pairs, at least 1/82", str(box * pairs >= 1 / 82), "True"),
        ("-ln(1 - p) <= p + 0.7 p^2 at the largest p", str(-math.log(1 - largest) <= largest + 0.7 * largest ** 2), "True"),
        ("the Poisson tail lies under the line", str(line_holds(c["slope"], k)), "True"),
        ("chance of at most 55 hints, by the line, at least", floor_to(poisson, 3), "0.359"),
        ("bits a signer, by the line", floor_to(sharp, 1), "6142.5"),
        ("pass rate by the line, at least 1/15", str(box * poisson >= 1 / 15), "True"),
        ("bits a signer from one attempt's entropy and a rate of 1/15", floor_to(attempt - math.log2(15), 1), "6140.0"),
        ("bytes a signer, N calls, p >= 1/8", str(math.floor((math.floor(bits) - 4) / 8)), "767"),
        ("bytes a signer, 2^64 N calls, p >= 1/8", str(math.floor((math.floor(bits) - 64 - 4) / 8)), "759"),
        ("a signature against the bound", f"{c['signature'] / 767:.1f}", "4.3"),
        ("superposition: log2 of all error terms at N = 2^20, Q = R = 2^80, at most -14", str(quantum_error(c) <= -14), "True"),
        ("superposition: bytes a signer at 1,024 calls for 1,024 signers",
         str(math.floor((math.floor(bits) - math.log2(c["weight"] * 1024) - 4 / 1024) / 8)), "765"),
        ("superposition: bytes a signer at 2^64 calls", str(math.floor((math.floor(bits) - math.log2(c["weight"]) - 128 - 4) / 8)), "750"),
        ("quorums that hold one party, 17 of 25", f"{math.comb(24, c['quorum'] - 1):,}", "735,471"),
        ("log2 of the same, 34 of 50", floor_to(math.log2(math.comb(49, 33)), 1), "41.6"),
        ("log2 of the same, 67 of 100", floor_to(math.log2(math.comb(99, 66)), 1), "87.3"),
        ("bits a salted node", floor_to(node, 1), "224.1"),
        ("bytes a salted node", str(math.floor(node / 8)), "28"),
        ("hashed salt: share of oracles with no collision at one node, 64-byte digest",
         f"{math.exp(-2.0 ** (2 * c['salt'] - 513)):.2f}", "0.61"),
        ("hashed salt: lambda for a digest of 32 and of 64 bytes", f"{lam}, {hashed_salt(c, 512, 0)}", "249, 255"),
        ("hashed salt: the same with two digests of children", f"{hashed_salt(c, 256, 512)}, {hashed_salt(c, 512, 1024)}", "248, 253"),
        ("hashed salt: bits a node at 32 bytes, none and a share of nodes missed",
         f"{lam - c['log_calls']}, {floor_to(node - (1 - xi) * (c['salt'] - lam), 1)}", "219, 217.2"),
        ("sets: log2 of the first term at 2^64 corrupt calls and work 3 * 2^88 + 1", ceil_to(64 + math.log2(3 * 2 ** 88 + 1) - c["level"], 1), "-27.4"),
        ("sets: log2 of the corrupt calls at which it reaches 1, at work 2^100 and with no other work",
         f"{c['level'] - 100}, {c['level'] / 2:.1f}", "81, 90.5"),
    ]
    whole = math.floor(bits)
    small, large = (1024, 512, whole), (10 ** 6, 5 * 10 ** 5, whole)
    fixed = next(k for k in range(513) if log2_comb(512, k) - log2_comb(1024, k) < -c["sample_level"] - 1)
    rows += [
        ("sampled: signers to call, 512 bad of 1,024", str(sampled(c, *small)[0]), "116"),
        ("sampled: kB at least at Q_V = k, 512 bad of 1,024", str(sampled(c, *small)[1]), "89"),
        ("sampled: the same at Q_V = 2^64 k", str(sampled(c, *small, more=64)[1]), "88"),
        ("sampled: signers to call, half of a million bad", str(sampled(c, *large)[0]), "126"),
        ("sampled: kB at least at Q_V = k, half of a million bad", str(sampled(c, *large)[1]), "96"),
        ("sampled: the same at Q_V = 2^64 k", str(sampled(c, *large, more=64)[1]), "95"),
        ("sampled: signers to call with 20 ground bits", str(sampled(c, *small, ground=20)[0]), "99"),
        ("sampled: kB at least with 20 ground bits", str(sampled(c, *small, ground=20)[1]), "75"),
        ("sampled: least even N at which half bad asks over 100", str(next(
            n for n in range(2, 2000, 2) if sampled(c, n, n // 2, whole)[0] > 100)), "382"),
        ("sampled: signers to call, 8 bad of 17", str(sampled(c, 17, 8, whole)[0]), "9"),
        ("sampled: fixed signers that resist the party at half the chance", str(fixed), "118"),
        ("sampled: kB for them", str(math.ceil((w1_bits * fixed + 384) / 8000)), "91"),
    ]
    if sample:
        rate = sampled_hint_rate(c, width)
        rows += [("sampled chance of at most 55 hints", f"{rate:.3f}", "0.996"),
                 ("attempts for a signature at that chance", f"{1 / (box * rate):.1f}", "5.1"),
                 ("bits a signer at that chance", f"{w1_bits + math.log2(rate):.2f}", "6143.99")]
    return rows


CONTROLS = [
    ("54 hints", dict(omega=54)),
    ("weight 50", dict(tau=50)),
    ("mean square 0.40", dict(mean_square=F(400, 1000))),
    ("load 1.89", dict(load=F(189, 100))),
    ("slope 0.335", dict(slope=0.335)),
    ("two places", dict(places=2)),
    ("salt of 128 bits", dict(salt=128)),
    ("a hashed salt that fails for 2^-10 of oracles", dict(log_share=-10)),
    ("level 128", dict(level=128)),
    ("a quorum of 18", dict(quorum=18)),
    ("weight 1 / (4096 Q_V)", dict(weight=4096)),
    ("2^82 calls in superposition", dict(log_quantum_calls=82)),
    ("sampled at 2^-120", dict(sample_level=120)),
]


def main():
    rows = figures(BASE)
    for name, value, _ in rows:
        print(f"{name}: {value}")
    wrong = [name for name, value, want in rows if value != want]
    assert not wrong, wrong
    if "--controls" in sys.argv:
        for name, change in CONTROLS:
            wrong = [n for n, value, want in figures(dict(BASE, **change), False) if value != want]
            print(f"control, {name}: {len(wrong)} figures fail")
            assert wrong, name


if __name__ == "__main__":
    main()
