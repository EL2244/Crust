"""The two tails of the rule on long values in section 12 of specs/ogive.md: 160 or more values of a sum over p'/4 in size show a false key.

Run: python3 ogive_long_values.py
Rows and p' come from the crate. An honest sum has 1,280 centred normal values at the variance 32 V for each group, moved by at most 5
by the shift and the offset. The simulator of the proofs draws such a sum first and keeps it if its challenge is the pick among eight,
so eight times the tail bounds the chance, where nearly all attempts have a pick. Rows on a grid are read
as rows on cells, since the summed response is smooth across the grid. A false key leaves 640 values or more uniform modulo p'.
"""
import re
import sys
from pathlib import Path

import numpy as np
from mpmath import binomial, erfc, log, mp, mpf, sqrt

mp.prec = 300
text = (Path(__file__).resolve().parents[2] / "ogive" / "src" / "params.rs").read_text()
table = lambda name: [[int(x.replace("_", "")) for x in row.split(",")] for row in re.findall(r"\n    \[([\d_, ]+)\]", text[text.index(name):].split("=", 1)[1].split("];")[0])]
P = int(re.search(r"const P: u32 = ([\d_]+)", text).group(1).replace("_", ""))
ROWS = [(r[0], 96 * r[4]) for r in table("const THREE")] + [(r[0], 64 * r[3]) for r in table("const PAIRS")]
mass = lambda n, p, ks: sum(binomial(n, k) * p**k * (1 - p)**(n - k) for k in ks)
lg = lambda x: float(log(x, 2))
long_ = lambda variance: erfc((P // 4 - 5) / sqrt(mpf(2 * variance)))
honest = lambda variance, rule: mass(1280, long_(variance), range(rule, 1281))
false = lambda rule: mass(640, mpf(P - 2 * (P // 4) - 1) / P, range(rule))

print("an honest sum: row | chance that a value is long | log2 of the chance of 160 or more | times eight")
for row, variance in ROWS:
    print(f"{row} | {float(long_(variance)):.4f} | {lg(honest(variance, 160)):.1f} | {lg(8 * honest(variance, 160)):.1f}")
print(f"a false key leaves fewer than 160 long values among 640 with chance 2^{lg(false(160)):.1f}")
widest, rng, runs = max(v for _, v in ROWS), np.random.default_rng(1), 20000
seen = [np.mean([(abs(rng.normal(5, widest**0.5, 1280)) > P // 4).sum() >= 50 for _ in range(runs)]),
        np.mean([(abs(rng.integers(0, P, 640) - P / 2) < P / 2 - P // 4).sum() < 295 for _ in range(runs)])]
want = [float(honest(widest, 50)), float(false(295))]
print(f"{runs} sums of each kind: 50 or more long values on the widest row {seen[0]:.4f} for {want[0]:.4f}, fewer than 295 under a false key {seen[1]:.4f} for {want[1]:.4f}")
print(f"control: a rule at 100 would give 2^{lg(honest(widest, 100)):.1f} for an honest sum, and a rule at 220 would give 2^{lg(false(220)):.1f} for a false key")
ok = all(abs(a - b) < 4 * (b / runs)**0.5 for a, b in zip(seen, want)) and 8 * honest(widest, 160) < 2**-176 < honest(widest, 100) and false(160) < 2**-126 < false(220)
print("pass" if ok else "FAIL")
sys.exit(not ok)
