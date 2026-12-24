"""What a key at the widths of the lift, (13, 6), would cost Rime on a ramp: section 6 of proofs/rime-wider.md.

Run: python3 rime_wider_rung_two.py   (about a minute on four cores)

The rows keep the widths of section 1 of that file. A key of widths (a, b) has the weighed energy 1,280 a^2 / V1 + 1,536 b^2 / V under a nonce
of variances V1 and V. Attempts follow price() of _ramp.py, with the rates of hints of ramp_hints.py and with the variance of a rest and the
slope of each table from rime_wider_costs.py. The cap of the key check, at which one key generation in a hundred fails, depends on the share
of the first part in the energy, so it comes from Check of rime_wider_checks.py at nine shares. Nonces are chosen anew for each key, at
V1 = 32V as specified or at any ratio, with one share kept for the pad. The figures are rough: no table is made at the larger B, so the slope
stays that of a table at hand, and the share that fits leaves out the width of the key, under 1% of the nonce's variance.
"""
import re
import sys
from math import comb, log, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm

import rime_wider_checks as CK
from _ramp import BOUND, Q, RESERVE

HERE, bad, LIFT, RAMP, GROUPS = Path(__file__).resolve().parent, [], (13, 6), (7.04, 1.403), (7.2, 1.475)
SHARES = (0.05, 0.08, 0.11, 0.14, 0.18, 0.25, 0.33, 0.4, 0.48)
costs = (HERE / "rime_wider_costs.out").read_text()
width, rate = np.array(re.findall(r"^(\d+) \| [\d.]+ \| [\d., ]+ \| ([\d.]+),", (HERE / "ramp_hints.out").read_text(), re.M), float).T
FIT = np.polyfit(width / 1e4, np.log(rate / (1 - rate)), 3)
rest = {(int(t), int(n)): float(e) for t, n, e in re.findall(r"(\d+) of (\d+) ([\d.]+) \(", costs.splitlines()[0])}
rows = [(int(t), int(n), float(s), float(a)) for t, n, s, a in re.findall(r"^   (\d+) of (\d+) \| [\d.]+; ([\d.]+) \| ([\d.]+); .*\|.*\|.*$", costs, re.M)]
nine = sorted((float(b), float(s)) for b, s in re.findall(r"\b9, ([\d.]+): ([\d.]+)", costs) + re.findall(r"^   17 of 25, the family \| ([\d.]+); ([\d.]+) \|", costs, re.M))
energy = lambda a, b: 1280 * a * a / 32 + 1536 * b * b


def model(share):
    b = 5 * (1 - share) / (6 * share)
    return CK.Check(b, step=0.005 * sqrt(5 + 6 * b * b) / 4.2, top=5 + 6 * b + 32 * sqrt(5 + 6 * b * b)), b


def caps(share):
    """For each row, the bound of the check over the mean energy of c times a rest."""
    c = model(share)[0]
    return [brentq(lambda x: log(c.within(x * 49 * c.mean, 30000) * N * comb(N - 1, T - 1) / 0.01), 1.4, 2.1, xtol=5e-4) for T, N, *_ in rows]


def price(i, key, tied, slope=None):
    """Attempts, B, the share that fits, the summed second deviation and the cap, at the widths that send least."""
    T, N, own, _ = rows[i]
    h, s = np.meshgrid(np.arange(2.0, 3.3, 0.0125) * 1e4, np.arange(11.5, 14.5, 0.05) * 1e4, indexing="ij")
    found = []
    for bits in (10, 11, 12):
        V = h * h / T - (Q / 2**bits)**2 / 12
        V1 = 32 * V if tied else s * s / T
        ok = (V > 1.4 * RESERVE) & (V1 > 34 * RESERVE)
        V, V1 = np.where(ok, V, 1e9), np.where(ok, V1, 1e11)
        gamma = 1 - RESERVE * np.maximum(1 / V, 32 / V1)
        one, two = 1280 * key[0]**2 / V1, 1536 * key[1]**2 / V
        cap = np.interp(one / (one + two), SHARES, [c[i] for c in CAPS])
        B = np.sqrt(49 * cap * rest[T, N] * (one + two) / gamma)
        fit = (1 - 2 * norm.sf(BOUND / np.sqrt(T * V1)))**1280 / (1 + np.exp(-np.polyval(FIT, h / 1e4)))
        a = np.where(ok, np.exp(T * ((slope or own) * B + B * B / 2)) / np.maximum(fit, 1e-300), np.inf)
        at = np.unravel_index(np.argmin(a), a.shape)
        found.append((a[at] * bits, a[at], B[at], fit[at], h[at], cap[at]))
    return min(found)[1:]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


if __name__ == "__main__":
    with Pool() as pool:
        CAPS = pool.map(caps, SHARES, 1)
    print("1. The energy at (13, 6) over that of the widths that the rows keep, at V1 = 32V; its root | the share of the first part")
    for name, key in (("ramp", RAMP), ("group estimates", GROUPS), ("the lift", LIFT)):
        print(f"   {name}, {key} | {energy(*LIFT) / energy(*key):.1f}; {sqrt(energy(*LIFT) / energy(*key)):.2f} | {energy(key[0], 0) / energy(*key):.2f}")
    print("2. T of N, slope | attempts, B, share that fits and cap at (7.04, 1.403) | the same at (13, 6), and the summed second deviation | ratio of the logarithms")
    for tied in (True, False):
        print("   nonces at 32V and V" if tied else "   nonces at any ratio")
        for i, (T, N, slope, _) in enumerate(rows):
            x, y = price(i, RAMP, tied), price(i, LIFT, tied)
            print(f"   {T} of {N}, {slope} | {x[0]:.1f}, {x[1]:.4f}, {x[2]:.2f}, {x[4]:.2f} | {y[0]:.2g}, {y[1]:.3f}, {y[2]:.2f}, {y[4]:.2f}, {y[3]:,.0f} | {log(y[0]) / log(x[0]):.2f}")
    print(f"   the rates of hints are measured up to {max(width):,.0f}")
    print("3. 17 of 25 at (13, 6), at the slopes of the tables for nine honest signers: B of the table, slope | attempts at 32V and V; at any ratio")
    for B, slope in nine:
        print(f"   {B}, {slope} | {price(3, LIFT, True, slope)[0]:.2g}; {price(3, LIFT, False, slope)[0]:.2g}")
    gap = lambda k: max(abs(price(i, (RAMP[0] * k, RAMP[1] * k), False)[0] / r[3] - 1) for i, r in enumerate(rows))
    check(f"at the rows' own widths the attempts are those of rime_wider_costs.out within {100 * gap(1):.1f}%; control: a key wider by 2% misses them by up to {100 * gap(1.02):.0f}%",
          len(rows) == 4 and gap(1) < 0.03 < 0.06 < gap(1.02))
    (c, b), (other, _), n = model(0.11), model(0.4), 20000
    seen, due, wrong = CK.ring_sample(1.0, b / 32, 1.42 * 49 * c.mean * 256, n), c.within(1.42 * 49 * c.mean), other.within(1.42 * 49 * other.mean)
    near = lambda p: abs(seen - p) < 4 * sqrt(seen / n)
    check(f"at the share 0.11 and 1.42 times the mean, {seen:.3f} of {n:,} rests in the ring fail, and the model gives {due:.3f}; control: the model at the share 0.4 gives {wrong:.3f}",
          near(due) and not near(wrong))
    sys.exit(bool(bad))
