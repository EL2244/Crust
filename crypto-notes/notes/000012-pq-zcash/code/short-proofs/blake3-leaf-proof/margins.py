#!/usr/bin/env python3
# Figures derived from saved outputs: the extractor's time (Section E), the quantum form of
# the heuristic sums (Section F), the size of Adv (Section G) and the count of cores (Section H).
import pathlib
import re
from math import log2, sqrt

here = pathlib.Path(__file__).resolve().parent
timed = here / "../../zero-knowledge/hiding-binary-iop"


def root(f, lo=0.0, hi=200.0):
    "log2 of the Q at which the increasing function f crosses zero"
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < 0 else (lo, mid)
    return lo


def quantum(total, n=1):
    return root(lambda Q: 10 * Q * Q * (total + n * Q / 2.0**256) - 1)


one = round(quantum(2.0**-128), 1)
print("Section E: the quantum bound for one proof reaches 1 at Q = 2^%.1f, where Q^2 = 2^%.1f" % (one, 2 * one))
print(
    "  generic quantum collision search on 256 bits: 2^%.1f queries, passed by Q^2 at Q = 2^%.1f" % (256 / 3, 128 / 3)
)

print("Section F: log2 Q at which the quantum form reaches 1, readings (i) and (ii)")
rows = re.findall(
    r"(\d+) wide levels (\d+) leaves (\d+) proofs (\d+) sum eps \S+ = ([\d.]+)\*", (here / "shapes.out").read_text()
)
for bits, wide, leaves, n, total in sorted(rows, key=lambda r: (r[0], int(r[1]))):
    if wide in ("3", "6"):
        total = float(total) / 2.0**128
        print(
            "  %s-bit, height %d, %s wallet proofs: %.1f, %.1f"
            % (bits, int(wide) + 2, leaves, quantum(total), quantum(total, int(n)))
        )

N, q = 2.0**40, 2.0**64
equal = N * N / 2.0**257
print("Section G: 2 Adv at N = 2^40, q_C = 2^64, with Coins a random oracle")
print("  classical 2^%.1f" % log2(2 * (q * N / 2.0**256 + equal)))
print("  quantum 2^%.1f" % log2(2 * (2 * q * sqrt(N / 2.0**256) + equal)))
calls = float(re.search(r"([\d.]+) with a seed", (here / "bounds.out").read_text()).group(1)) * 1e6
print("  calls of N provers of the main shape: 2^%.1f" % log2(N * calls))


def times(name, heading):
    "mean proving times of the five merges under a heading"
    part = (timed / name).read_text().split(heading)[1]
    return [float(x) for x in re.findall(r"prove mean (\d+) ms", part)[:5]]


block, rate = 910, 50000
m16 = m = -(-block // 16)
m8 = 0
while m > 1:
    m = -(-m // 8)
    m8 += m
wallet = (timed / "wallet.out").read_text().split("11,49,1,1,8,0,512,6,12,55,18,4,12,33,16\n")[1]
verify = float(re.search(r"verify ([\d.]+) ms", wallet).group(1))
print("Section H: a block of %d payments has %d merges of 16 and %d of 8; 148 bits" % (block, m16, m8))
for label, name, heading in (
    ("alone", "merge.out", "148-bit tree:"),
    ("eight jobs at once", "parallel.out", "148-bit tree, 8 jobs at once"),
):
    t16, a, b, w1, w2 = times(name, heading)
    tree, wraps = (m16 * t16 + m8 * (a + b) / 2) / block, (w1 + w2) / block
    total = tree + wraps + verify
    print(
        "  %s: tree %.1f ms, wraps %.1f, verifying %.1f, total %.1f; %.0f cores at %d payments per second"
        % (label, tree, wraps, verify, total, total * rate / 1000, rate)
    )
