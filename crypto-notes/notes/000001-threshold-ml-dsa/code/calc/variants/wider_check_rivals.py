"""Rivals and key checks beside proofs/pingo-wider-check.md, in the session model of _few.py.

Run: python3 wider_check_rivals.py   (about three minutes)
Rounds count from the message on. As in that model, spare commitments wait for the repeats of failed sessions.
"""
import re
from math import exp, log, sqrt
from pathlib import Path

import numpy as np

import _rime_turns as rt
from _few import ROUNDING, at_rounds, long_points, rime, widths

row, STOCK = rime("_table").row, 49 * (1280 * 20 / 3 / 32 + 1536 * 20 / 3)


def model(tests, m, cell=ROUNDING, size=1.92):
    """Rates of 'tests' local tests on shares of m stock variances, to first order."""
    found = [(exp(-tests * nu * (8.9 + 17 * nu)), c) for _, v, c in widths(tests, tests, cell, hi=28001) for nu in [sqrt(m * STOCK / v)]]
    return min(found, key=lambda x: (size * 1.25 / x[0] + 4) / x[1])


def show(p, c, load, t, size=1.92, fixed=0.178):
    pts, hull = long_points(p, c, size, 3.68, fixed), []
    for x in sorted(pts):
        if not hull or x[1] < hull[-1][1]:
            hull.append(x)
    return "; ".join(f"{load * at_rounds(hull, r) + (1 - load) * 0.032 * t:.0f}" for r in (5, 6, 8))


print("1. The first-order model beside Rime's printed stock rows: attempts; with the variance of shares a fifth larger, as a control")
for t, n, m in ((3, 3, 1), (4, 4, 1), (5, 5, 1), (4, 5, 7 / 4), (3, 5, 19 / 9)):
    r, (p, c), (p2, c2) = row("STOCK_65", t, n), model(t, m), model(t, 1.2 * m)
    printed = r.M**t / r.c
    print(f"   {t} of {n}: {1 / (p * c):.1f}, printed {printed:.1f}; {1 / (p2 * c2):.1f}")
    assert abs(1 / (p * c) / printed - 1) < 0.05 < abs(1 / (p2 * c2) / printed - 1)

print("2. Rime in turns on stock pieces: attempts | kB at 5; 6; 8 rounds")
for f, variances in ((3, (1206, 1237, 1280, 1339, 1399)), (4, (1000, 1040, 1080, 1120, 1160, 1200))):
    n = 2 * f + 1
    holders = [{2 * i, 2 * i + 1} for i in range(f - 1)] + [{n - 3, n - 2}, {n - 2, n - 1}, {n - 3, n - 1}]
    family = rt.FAMILIES["triangle"] = (n, f, [frozenset(range(n)) - h for h in holders], 1.25)
    assert rt.covers(family)
    d = rt.shares(family)[1]
    _, v, ell = map(int, rt.fit("triangle", None, [x * 10**5 for x in variances], 200).split()[:3])
    p, c = exp(-(f + 1) * ell / (64 * d * d * v)), rt.combining(f + 1, v)[1]
    print(f"   pairs and a triangle, {n} parties, fitted on 200 keys: {1 / (p * c):.1f} | {show(p, c, 2 / 3, f + 1)}", flush=True)
for f in (3, 4, 6, 8):
    for name, m, load in (("pairs and a triangle", 1.25, 2 / 3), ("pairs", 1, 1 / 2)):
        _, p, c, size = min((size / (p * c), p, c, size) for cell, size in ((ROUNDING, 1.92), (ROUNDING / 4, 2.112)) for p, c in [model(f + 1, m, cell, size)])
        print(f"   {name}, f = {f}, first order: {1 / (p * c):.0f} | " + show(p, c, load, f + 1, size), flush=True)

print("3. Local tests on solved tables, but at 33 signers on a fitted slope and at 25 pairs on a table's slope (attempts and rates as masked_images.out prints them): kB at 5; 6; 8 rounds")
masked = (Path(__file__).resolve().parent / "masked_images.out").read_text()
for name, after, line, load in (("25 sign, 12 corrupt", "2. All", "all-live", 1), ("   masked", "2. All", "all-live, masked", 1), ("   centred", "2. All", "all-live, centred", 1), ("   both", "2. All", "all-live, both", 1),
                                ("33 sign, 16 corrupt, masked", "4. All", "33 parties, masked", 1), ("   both", "33 parties", "and centred", 1), ("25 pairs, 16 corrupt", "   16 corrupt", "slope 4.8125", 0.5),
                                ("   masked", "   16 corrupt", "masked, slope 4.9375", 0.5), ("a ramp, 17 of 25", "3. A ramp", "ramp", 1), ("   masked", "3. A ramp", "ramp, masked", 1), ("   both", "3. A ramp", "ramp, both", 1)):
    number, bits, c = map(float, re.search(line + r": ([\d.]+) attempts, .*?, (\d+) bits, fit ([\d.]+)", masked.split(after, 1)[1]).groups())
    print(f"   {name}: {show(1 / (number * c), c, load, 0, 0.192 * bits, 0.12)}", flush=True)

print("4. Glaze on one piece a party, 25 sign, 12 verifiers, with proofs by vector OLE at the prices of vole_stores.py, within 5 rounds, as glaze_one_piece.out prices it: a call fetches one sum of cells, or each prepared attempt brings its sum")
for name, sent, each, once in re.findall(r"within 5 rounds, (pairwise|shared): (\d+); (\d+); (\d+)", (Path(__file__).resolve().parent / "glaze_one_piece.out").read_text()):
    print(f"   {name}: sent {sent}, received {once} kB, or {each}")

print("5. The key check on teams, with kappa rounded at the scale of the form: share of keys that pass")
rng, step, twist = np.random.default_rng(5), log(2) / 256, np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * twist.conj(), axis=-1)), (lambda x: (np.fft.ifft(x, axis=-1) * twist).real)


def drawn(n, variance, first, second, bits, b, scale, keys, stock=False):
    v1, v2 = first**2 / n, second**2 / n - 4.0**(23 - bits) / 12
    unit, reserve, passed = scale / step, max(1200**2 / v2, 32 * 1183**2 / v1), 0
    full = lambda k: fft(np.concatenate([k, np.zeros((n, 1)), -k[:, :0:-1]], axis=1)).real
    for _ in range(keys):
        s = rng.integers(-4, 5, (n, 11, 256)) if stock else rng.standard_normal((n, 11, 256)) * np.repeat([7.2 * 1.0033, 1.475 * 1.0033], [5, 6])[:, None] * sqrt(variance)
        need = unit * np.sqrt((abs(fft(s))**2 / np.repeat([v1, v2], [5, 6])[:, None]).sum(axis=1) / (1 - reserve))
        k = np.rint(ifft(need)[:, :128])
        k[:, 0] += np.ceil((need - full(k)).max(axis=1)) + 1
        h = (full(k) / unit)**2
        passed += (49 * h.mean(axis=1) + 44.76 * h.std(axis=1) <= (int(b * unit) / unit)**2).all()
    return passed / keys


for name, *x in (("13 of 25, dealt", 25, 1.01 / 13, 120000, 21750, 11, 0.0425, 2**12, 1000), ("17 of 33, dealt", 33, 1.01 / 17, 120000, 21750, 11, 0.0438, 2**12, 1000),
                 ("9 of 17", 17, 1.01 / 9, 117500, 20750, 11, 0.0428, 2**14, 1000), ("12 teams", 12, 1.01 / 4, 117500, 21000, 10, 0.0550, 2**14, 1000),
                 ("25 pairs, dealt", 25, 1.01 / 9, 122500, 21500, 11, 0.0512, 2**12, 1000), ("7 stock pairs", 7, 1, 110000, 22750, 10, 0.1086, 2**14, 1000, True),
                 ("9 stock pairs", 9, 1, 112500, 23250, 11, 0.1179, 2**14, 1000, True)):
    share = drawn(*x)
    print(f"   {name}: {share:.3f}", flush=True)
    assert share > 0.96
share = drawn(25, 1.01 / 13, 120000, 21750, 11, 0.0425 * 0.98, 2**12, 400)
print(f"   control, 13 of 25 with B lower by 2%: {share:.3f}")
assert share < 0.7

print("6. Rows for shortness: values of a weight | rows | bits of the prime | kB for one listed value of all entries and row masks")
for k, common in ((2, 1), (3, 2), (5, 12), (8, 420)):
    rows = int(np.ceil(222.9 / np.log2(k)))
    bits = 2 * (np.log2(2 * common * rows / 4 * 22.6 * sqrt((k * k - 1) / 24)) + 19.5) + 12.8
    print(f"   {k} | {rows} | {bits:.0f} | {(310 + rows) * bits / 8000:.1f}")
print(f"   65,536 | 20 | 128 | {330 * 128 / 8000:.1f}")
