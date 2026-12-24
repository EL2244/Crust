"""The tables of F.4, from bench.out: medians over the seals of each run.

For the runs at unique decoding it also checks the folds by way (ii) of
notes/short-proofs/folded-tower-openings.md, and the queries, in exact arithmetic.
"""
import re
from fractions import Fraction as Fr
from statistics import median

q = 2**128


def unique(R, k, n, t, gq, gf, X):
    """Whether some slack j lets folds and queries both meet 2^-(128 + X). gf includes X."""
    room = 2 ** (gf - X) - 2  # bad challenges allowed, beside the 2 of the sumcheck round
    a = -(-(n + k - 1 + 3 * n // (room + 1) + 1) // 2)  # the least a with G <= room
    j = (n - a) // room  # the least j with c <= room
    G, c, A = 3 * n // (2 * a - n - k + 1), 1 + (n - a) // (j + 1), a + (R - 1) * j
    query = (((A - 1) * (Fr(1, n) + Fr(1, 2**64))) ** t + Fr(1, q)) / 2**gq
    return max(G, c) <= room and 2 * a >= n + k and k + (R + 1) * j <= a <= n and query <= Fr(1, 2 ** (128 + X))


print("run, format: kB; ms per payment on arrival + after the list closes; seconds to seal; ms to check; GB")
for run in re.split(r"\n(?=r\d )", open("bench.out").read()):
    head = re.match(r"(r\d) (\d+) \+ (\d+) proofs, format (u?)([\d,]+):", run)
    seals = re.findall(r"time seal (\d+) bytes, (\d+) ms, ([\d.]+) ms per payment; stages \(ms, bytes\) (.*)", run)
    if not head or not seals:
        continue
    r, n0, n1, u, name = head.groups()
    col = lambda i: median(float(s[i]) for s in seals)
    one = lambda p: median(map(float, re.findall(p, run)))
    print(f"{r} {n0} + {n1}, {u}{name}: {col(0) / 1e3:.0f}; {one(r'on arrival ([\d.]+)'):.1f} + {col(2):.1f};",
          f"{col(1) / 1e3:.2f}; {one(r'time check ([\d.]+)'):.1f}; {one(r'time peak memory ([\d.]+)'):.1f}")
    stages = {}
    for s in seals:
        row = {}
        for stage, ms in re.findall(r"(\w+) (\d+) \d+", s[3]):
            row[stage] = row.get(stage, 0) + int(ms)
        for stage, ms in row.items():
            stages.setdefault(stage, []).append(ms / max(int(n0), int(n1)))
    print("    ms per payment, with grinding as it fell:", ", ".join(f"{s} {median(v):.1f}" for s, v in stages.items()))
    if u:
        X = int(name.split(",")[3])
        levels = re.findall(r"rows 2\^(\d+) dimension (\d+) length (\d+) queries (\d+) pins 0 grinding (\d+) and (\d+)", run)
        assert levels and all(unique(*map(int, l), X) for l in levels)
        print(f"    all {len(levels)} levels have error at most 2^-{128 + X}")
