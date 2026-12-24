"""Figures of proofs/lower-bounds/votes.md, votes-stock.md and whole-root.md and of proofs/yedoma.md that no other script prints.

Run: python3 votes.py
Each line gives the value and the figure of the page, and the script fails if one is not met. Inputs come from the outputs in
calc/variants that are named below, or from the page.
"""
import re
import sys
from math import ceil, comb, cos, e, erfc, exp, floor, lgamma, log, log2, pi, sqrt
from pathlib import Path

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
failed = []


def check(name, holds, shown):
    print(("ok   " if holds else "FAIL ") + f"{name}: {shown}")
    if not holds:
        failed.append(name)


def read(name, pattern):
    return float(re.search(pattern, (EXPLORE / name).read_text(), re.M).group(1))


print("votes.md, Theorem 4 for a list of m = T labels, g = f, lambda = 192, 25,000 calls")
cert = lambda g, m, loss: ceil(((g + 1) * (192 - log2(8 * m) - log2(e * 25000 / (g + 1)) - .02 - loss) - 3) / 8)
for f, k, static, adaptive in ((8, 14.6, 177, 194), (33, 63.6, 461, 731)):
    kappa = log2(comb(2 * f + 1, f))
    got = cert(f, 2 * f + 1, kappa), cert(f, 2 * f + 1, 0)
    check(f"N = {3 * f + 1}: kappa 2^{k}, {static} bytes static, {adaptive} adaptive", round(kappa, 1) == k and got == (static, adaptive), f"2^{kappa:.1f}, {got[0]}, {got[1]}")
    check("m Q_V kappa is under 2^182", log2((2 * f + 1) * 25000) + kappa <= 182, f"2^{log2((2 * f + 1) * 25000) + kappa:.1f}")
check("control, the list of f + 1 labels gives 191 and 713 as in bounds/votes.out", [cert(f, f + 1, log2(f + 1)) for f in (8, 33)] == [191, 713], "191, 713")

print("votes-stock.md, Lemma 1 under calls in superposition, 2^10 keys and 2^26 fresh calls (the first also in votes.md)")
n, S = 2 ** 10, 2 ** 26
for q, d, D, R in ((64, None, 113, 97), (90, None, 61, 45), (128, None, 0, 0), (128, 64, 49, 33)):
    Q = 2 ** q
    lead = 24 * Q * Q if d is None else 6 * (4 * 2 ** d + 1) * Q
    zD = log2(lead * (n * 2 ** 256 + S) + n * n * 2 ** 256 + 6 * S * S + 16 * Q ** 3) - 512
    zR = log2(lead * S * (2 ** 256 + 1) + S * S * (2 ** 256 + 6)) - 512
    name = f"Q = 2^{q}" + (f" in 2^{d} layers" if d else "") + (f": under 2^-{D} and 2^-{R}" if D else ": both void")
    check(name, -D - 1 < zD < -D and -R - 1 < zR < -R if D else min(zD, zR) > 0, f"2^{zD:.1f}, 2^{zR:.1f}")

print("whole-root.md, section 4: Theorem 1 on latents at 17 of 25, the pair (1.41, 6.3), as rests in variants/call_price_rests.py")
T = 17
a = [256 * 49 * (6.3 / 124000) ** 2] * 5 + [256 * 49 * (1.41 / 24500) ** 2] * 6
b0, w = sqrt(sum(a)), max(a) / sum(a)
tail = lambda x: erfc(x / sqrt(2)) / 2


def legendre(m):
    """Nodes and weights of Gauss on [0, 6]."""
    out = []
    for i in range(m):
        x = cos(pi * (i + .75) / (m + .5))
        for _ in range(8):
            p, r = 1., 0.
            for j in range(1, m + 1):
                p, r = ((2 * j - 1) * x * p - (j - 1) * r) / j, p
            dp = m * (x * p - r) / (x * x - 1)
            x -= p / dp
        out.append((3 * (x + 1), 6 / ((1 - x * x) * dp * dp)))
    return out


NODES = legendre(100)


def both(K, t):
    if t >= 1 - 1e-12:
        return 1 / tail(K)
    return sum(v * exp(-(K + x) ** 2 / 2) * tail((K - t * (K + x)) / sqrt(1 - t * t)) for x, v in NODES) / (sqrt(2 * pi) * tail(K) ** 2)


def kept(K, b, s):
    k, top = 1 / (2 * s), 1 + 16 * sqrt(2 * s)
    g = [1e-9 + (top - 1e-9) * i / 3000 for i in range(3001)]
    y = [exp((k - 1) * log(x) - x * k + k * log(k) - lgamma(k) - b * b * x / 4) * (tail(K + b * sqrt(x) / 2) / tail(K)) ** 2 for x in g]
    return (sum(y) - (y[0] + y[-1]) / 2) * (g[1] - g[0]) * (1 + 1e-4)


def rests(F, equal, errors):
    """The best count over cuts K from 2 to 8.8 and over theta, for each error."""
    least, best = 1 / T if equal else 1 / (T * F), [0] * len(errors)
    for i in range(137):
        K = 2 + i / 20
        B = sqrt(sum((k / T * (both(K, 1 - (T - k) * least) - 1) + (1 - k / T) * (both(K, k * least) - 1)) / k for k in range(1, T + 1)))
        U = kept(K, T * b0 * sqrt(F), 49 * w / 256)
        for th in (1.5 + j / 4 for j in range(50)):
            G, bad = T * (1 + th * (F - 1)) / (1 - w) ** 2, T * 128 * exp(-(th - 1 - log(th)) / w) if F > 1 else 0
            for j, bits in enumerate(errors):
                x = sqrt(G * 2.0 ** -bits) * (1 + B)
                if x < .9:
                    best[j] = max(best[j], (1 - x) / (U / (1 - x) + bad))
    return best


counts = {}
for name, F, equal, line, places, printed in (("the best sharing", 2.209, True, r"F = 2.209: (\S+)", 0, [30, 20, 12]), ("two blocks", 4.395, False, r"F = 4.395: (\S+)", 0, [114, 62, 30]),
                                              ("independent parts", 1, False, r"Theorem 1: 16.8: (\S+)", 1, [10.4, 7.8, 5.6])):
    got = counts[F] = rests(F, equal, (64, 48, 40, 32))
    old = read("call_price_rests.out", line)
    check(f"control, {name} at 2^-64 as in call_price_rests.out, {old:g}", abs(got[0] / old - 1) < .003, f"{got[0]:.3g}")
    check(f"{name} at 2^-48, 2^-40, 2^-32: {printed}, rounded down", [floor(x * 10 ** places) / 10 ** places for x in got[1:]] == printed, ", ".join(f"{x:.1f}" if x > 11 else f"{x:.2f}" for x in got[1:]))
root = sqrt(counts[1][2] * 2.0 ** -40)  # no more passes than for independent parts; V and G are least at F = 1, for each theta
loss = sqrt(b0 ** -2 + 2 * (1 + T * T)) * 2 * root * (1 + sqrt(T) / (1 - w)) / 2 * sqrt(comb(24, 16))
check("Lemma 2 at 2^-40: the bound on the loss in the root is 0.7 or more, above 0.49", loss >= .7 and round(sqrt(2.21) - 1, 2) == .49, f"{loss:.2f}, {sqrt(2.21) - 1:.2f}")

print("yedoma.md, section 6")
tries, a0 = 5.14, .195356  # attempts a signature (exact_seeds_rates.out), and the bound on a_0 of section 5
delta = read("exact_seeds_rates.out", r"^\[26, 17, 15\] 77 ; (\S+);")
for size, printed in (("3, 1", 64.4), ("17, 8", 70.4), ("25, 12", 78.5)):
    N, work = int(size.split(",")[0]), read("exact_seeds_costs.out", rf"^\({size}\) (?:[^|]*\|){{4}} (\S+) \|")
    got = 64 + log2(3 * N * work)
    check(f"the reduction among {N}, three times {work:g} core-seconds for each party and signature: about 2^{printed}", abs(got - printed) < .06, f"2^{got:.2f}")
cap, mean = (64 + log2(tries * read("exact_seeds_specified.out", p)) for p in (r"^L = 814: .* at most (\S+)", r"^L = 814: .* mean about (\S+),"))
check("simulated draws at L = 814: 2^84.3, and 2^70 in the mean", round(cap, 1) == 84.3 and round(mean) == 70, f"2^{cap:.1f}, 2^{mean:.1f}")
check("2^64 batches of 32: 2.6 bits more", round(log2(32 / tries), 1) == 2.6, f"{log2(32 / tries):.1f}")
full, table = (log2(128 * log(2) / c) - delta for c in (1.25, .25))
check(f"delta = 2^{delta}: the factor passes 2^128 by 2^77 attempts, near 2^79 for Table 2", full <= 77 and round(table) == 79, f"2^{full:.1f}, 2^{table:.1f}")
ask = lambda L: a0 / (1 - (1 - a0) ** L)
check("requests: 1 at L = 1, under 0.196 from L = 27 and not at 26, under 0.19536 from 814", abs(ask(1) - 1) < 1e-12 and ask(27) < .196 < ask(26) and ask(814) < .19536, f"{ask(26):.5f}, {ask(27):.5f}, {ask(814):.6f}")
scale = 1 / (2 * (.196 - .19536) ** 2)
check("Hoeffding's bound: exp(-Q/1,221,000)", scale <= 1221000 < 1.001 * scale, f"{scale:,.0f}")
room = log2(2.0 ** -259 - 1021.0 ** -26 - 2.0 ** -299)
stop = -2 ** 28 / 1221000 / log(2)
check("at Q = 2^28 the stop fits the room that the last term of Theorem 10 leaves", stop < room + 28, f"2^{stop:.0f}, room 2^{room:.1f} an attempt")
check("calls of the stock signer: 1.01 times 2^64, and 2^66.7 for batches of 32", .196 * tries <= 1.01 < .196 * tries + .01 and 0 <= 66.7 - log2(.196 * 2 ** 69) < .1, f"{.196 * tries:.3f}, 2^{log2(.196 * 2 ** 69):.2f}")
check("below Lemma 11, at 0.12 times 2^-70 an attempt: under 1% over 2^64 signatures, void from about 2^73", tries * .12 / 64 < .01 and round(70 - log2(.12)) == 73, f"{tries * .12 / 64:.4f}, 2^{70 - log2(.12):.1f}")

print(f"{len(failed)} checks not met")
sys.exit(1 if failed else 0)
