"""The widths at which the tables of _dealt_noise_tables.txt serve a key, what a signature then takes, and Rime's test on the same key.

Run: python3 dealt_noise_costs.py   (about a minute)

It serves proofs/atlas-estimates.md (a joint term beside tested pieces, through atlas/joint-term.py), on the tables of
proofs/dealt-noise.md.

The key is that of Rime with group estimates, on all groups of all sizes (atlas/_rests.py), at the hidden widths (7.2, 1.475) of
rime_wider_rime_rows.py. The models of the key check, of the fit of hints under the filter at 1,250 and of a session are those of
_capped_noise.py. A session has four terms and as many attempts as a signature takes in the mean, and rounds hold with spare sessions
ready. A dealer sends an identifier of 64 bytes, 14 bits of each coefficient of an image and a correction modulo q.
Part 1 takes each table's B as given, and finds the widths that send least among those at which the key check needs no more.
Part 2 tests the model of the check on sampled Gaussian rests, down to a share of 2.5e-5. The rows read it at 1.6e-5, 3.6e-6 and
8e-7, so all three rows extend it, the first only slightly, and the largest also lies just past the widths of committees_filter.py.
Part 3 fits Rime's test as rime/_fit.py does, on the key check of the crate's row with estimates at 5 of 9 scaled to the shorter
rest, and prices it as helpers_ahead_costs.py does. No crate holds that row. The two tests are not read at one loss: the tables
meet the bound of dealt_noise.py at order 128, and Rime's rows the budget of rime/_fit.py.
"""
import re
import sys
from importlib import import_module
from math import comb, exp, sqrt

import numpy as np
from _capped_noise import Q, V0, Table, fits, here, session, slack
from _committees import statistic
from _few import CELLS, PS, RESPONSE, _fit, _renyi, at_rounds, points, rime

sys.path.insert(0, str(here.parent / "atlas"))
rest = import_module("_rests").rest
KEY, TERMS, PIECE, failed = (7.2, 1.475), 4, (64 + 1536 * 14 // 8 + 1280 * 23 // 8) / 1e3, []


def check(name, holds):
    print("ok  " if holds else "FAIL", name, flush=True)
    if not holds:
        failed.append(name)


def mean_square(t, rho, m, second, first, bits):
    """The mean of the squared shift under the weights of the check, and the two variances of a signer's piece."""
    v1, v2 = first**2 / (t + rho), (second**2 - (t + 1) * (Q / 2**bits) ** 2 / 12 - (t - 1) * (Q / 2**14) ** 2 / 12) / (t + rho)
    return 49 * m * (1280 * KEY[0] ** 2 / (v1 - 32 * V0) + 1536 * KEY[1] ** 2 / (v2 - V0)), v1, v2


def price(t, n, rho, m, table):
    """The row that sends least."""
    best = None
    for bits in (10, 11):
        for second in range(21000, 26001, 50):
            for first in range(115000, 145001, 250):
                square, v1, v2 = mean_square(t, rho, m, second, first, bits)
                if square * slack(t * comb(n, t)) <= table.B**2:
                    every, fit = table.p**t, fits(second, first)
                    k = TERMS * round(1 / (TERMS * fit * every))
                    row = dict(zip(("sessions", "releases", "rounds", "kB"), session(every, fit, bits, k, TERMS)), fit=fit, k=k, tries=1 / (every * fit),
                               second=second, first=first, bits=bits, square=square, v1=v1, v2=v2)
                    if best is None or row["kB"] < best["kB"]:
                        best = row
    return best


print("1. T of N | rest m | rho, B | widths of the sum, bits of a cell | fit | attempts, K | sessions, releases, rounds | kB of a signer | kB of a dealer: four pieces a session, one a release")
found = {}
for row in re.split(r"\n(?=\d+ of )", (here / "_dealt_noise_tables.txt").read_text())[1:]:
    head, words = row.split("\n", 1)
    name, B, t, _, rho = head.split("; ")
    if "centred" not in name:
        t, n, rho, table = int(t), int(name.split()[-1]), float(rho), Table(np.array([int(x, 16) / 2.0**64 for x in words.split()]), float(B))
        m = rest(t, t, n, t - 1, range(1, n - t + 1))
        r = price(t, n, rho, m, table)
        found[name] = (t, n, rho, m, table, r)
        print(f"{name} | {m:.3f} | {rho}, {table.B} | {r['first']:,}, {r['second']:,}, {r['bits']} | {r['fit']:.3f} | {r['tries']:.1f}, {r['k']} | "
              f"{r['sessions']:.2f}, {r['releases']:.2f}, {r['rounds']:.1f} | {r['kB']:.0f} | {TERMS * r['sessions'] * PIECE:.0f}, {r['releases'] * PIECE:.1f}", flush=True)
print(f"a piece takes {PIECE:.2f} kB; the second variance of a signer's piece over 1,183^2: " + ", ".join(f"{x[5]['v2'] / 1183**2:.0f}" for x in found.values()))
check("each row lies inside the widths searched, and a dealer's piece has at least twice the smoothing variance",
      all(21000 < r["second"] < 26000 and 115000 < r["first"] < 145000 and rho / (t - 1) * min(r["v2"] / V0, r["v1"] / 32 / V0) >= 1 for t, n, rho, m, table, r in found.values()))

print("\n2. The check's statistic over the mean squared shift, on 400,000 Gaussian rests at the widths of 5 of 9: share above | sampled, error | model")
t, n, rho, m, table, r = found["5 of 9"]
rng = np.random.default_rng(1)
scale = np.repeat([KEY[0] * sqrt(m / (r["v1"] - 32 * V0)), KEY[1] * sqrt(m / 32 / (r["v2"] - V0))], (5, 6))[:, None]
sample = np.sort(np.concatenate([statistic(rng.standard_normal((2000, 11, 256)) * scale)[0] for _ in range(200)]))
sample /= r["square"]
above = lambda count: sample[-round(count)]
tail = {x: (above(x * len(sample)), slack(0.01 / x)) for x in (1e-3, 1e-4, 2.5e-5)}
for x, (seen, model) in tail.items():
    k = x * len(sample)
    print(f"{x:g} | {seen:.3f}, {(above(k - sqrt(k)) - above(k + sqrt(k))) / 2:.3f} | {model:.3f}")
print(f"over B^2 at 5 of 9: {(sample > table.B**2 / r['square']).sum()} of {len(sample):,} rests, where a key has {t * comb(n, t)}")
check("the model gives these points within 1.5%", all(abs(model / seen - 1) < 0.015 for seen, model in tail.values()))
check("control: it misses them for rests that are 2% longer", all(abs(model / (1.02**2 * seen) - 1) > 0.015 for seen, model in tail.values()))

print("\n3. Rime's test at 5 of 9 | rest m | M, fit, attempts | Lambda, of a budget of 1,640 | kB at the rounds of part 1, and at 6, 8 and 10 rounds")
crate, sharing = rime("_table").row("ESTIMATES_65", 5, 9), rime("_sharing")
line = next(x for x in rime("_table").lines("ESTIMATES_65") if x[:2] == [5, 9])
kept = [sharing.Pieces(5, 9).kept(crate.var[b], crate.more[b] / s, None) for b, s in ((0, 1), (1, 16))]
energy = lambda m, a, b: m * (1280 * a + 32 * 1536 * b)
pairs = sharing.with_estimates(crate)
kB = lambda M, c: [at_rounds([x for x in points(M**-5, c, CELLS, RESPONSE, 0.178) if x[2] > 5], y) for y in (r["rounds"], 6, 8, 10)]
show = lambda name, m, row, c: print(f"{name} | {m:.3f} | {exp(row.ln_m):.3f}, {c:.3f}, {exp(5 * row.ln_m) / c:.1f} | {_renyi.cost(row)['lam']:,.0f} | "
                                     + ", ".join(f"{x:.0f}" for x in kB(exp(row.ln_m), c)), flush=True)
show("the crate's row, estimates of pairs", pairs, _renyi.Row(PS, 5, 9, crate.var, *line[4:12]), crate.c)
fitted = {}
for name, m, ratio in (("the same, fitted again", pairs, 1.0), ("all groups", m, energy(m, KEY[0] ** 2, KEY[1] ** 2) / energy(pairs, *kept))):
    row, c = _fit.best_row(PS, crate.var, 5, 9, 32, [(_fit.up4(crate.nom * ratio), line[9], -line[10] / 2**30)], "flags", 64)
    fitted[name] = exp(row.ln_m), float(c)
    show(name, m, row, c)
check("the fit returns the crate's attempts and its kB at eight rounds within 3%",
      abs(fitted["the same, fitted again"][0] ** 5 / fitted["the same, fitted again"][1] / (crate.M**5 / crate.c) - 1) < 0.03 and abs(kB(*fitted["the same, fitted again"])[2] / kB(crate.M, crate.c)[2] - 1) < 0.03)
check("control: the row on all groups lies further off", abs(kB(*fitted["all groups"])[2] / kB(crate.M, crate.c)[2] - 1) > 0.03)
print(f"all five signers send {5 * kB(*fitted['all groups'])[2]:.0f} kB in eight rounds")
print("failed:", ", ".join(failed) or "none")
sys.exit(bool(failed))
