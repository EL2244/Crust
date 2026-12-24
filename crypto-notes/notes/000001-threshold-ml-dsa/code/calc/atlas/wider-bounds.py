"""Numbers for proofs/atlas-estimates.md: attempts of local tests under a verifier with more hints or wider bounds.

Run:  python3 wider-bounds.py              prints the table and checks each printed figure
      python3 wider-bounds.py --controls   widens the bounds twice in place of four times and allows 100 hints in place of
                                           220; each check must then fail

A local test passes with chance exp(-(slope B + B^2 / 2)), where B is the shift in deviations of the nonce. All signers must
pass, and the sum must fit the verifier's format. Inputs: Rime on a ramp at 17 of 25 with 8 corrupt has B = 0.0427, slope
4.9375 and key parts in the ratio 7.04 to 1.403 (proofs/rime-wider.md, Table 2 and section 4), and its attempts are read from
variants/rime_wider_costs.out. The all-live
signer at 25 parties with 16 corrupt has B = 0.0447, slope 4.8125, pieces of variance 5.5 and 30/128, nonces of variance 32 V
and V with V = 23,337,092, and its vectors count the sums that fit (specs/all-live.md, code/all-live/vectors/fit.txt). The ramp's nonces have
variances 32 V and V, with V = 32.4 million in its cost model and 33.2 million in its specification (proofs/rime-wider.md,
Table 4). Its share of sums that fit is inferred from its attempts.

B follows the two widths as in the key check of specs/all-live.md, section 4, with the key and the slope fixed. Modulus,
bounds and widths grow k times, so B falls k times. Lengths are counted in units of k. Each coefficient of z is normal. The
gap that hints cross is normal too: the second nonces, the cells of the commitments (11 bits) and c t0, which grows with the
modulus or keeps 13 bits. With 55 hints all nonces narrow by one factor, and the count of hints is binomial with a mean that
follows the gap, fitted to current share (steering included). With 220 hints the two widths are free and nothing steers: a
coefficient needs a hint with chance E|gap| / (2 gamma2), and fails if the gap passes the near half of a neighbouring cell.
"""
import re
import sys
from functools import cache
from math import exp, pi, sqrt
from pathlib import Path

from scipy.optimize import brentq
from scipy.stats import binom, norm

CONTROLS = "--controls" in sys.argv
WIDER, MORE = (2, 100) if CONTROLS else (4, 220)
BOUND, GAMMA2, LOW_KEY = 2**19 - 196, 261888, 49 * 2**26 / 12  # the last is the variance of a coefficient of c t0
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print("ok  " if holds else "FAIL", name)
    if not holds:
        failed.append(name)


def tests(signers, slope, shift):
    return exp(signers * (slope * shift + shift * shift / 2))


@cache
def short(deviation):
    """The chance that all coefficients of z fit."""
    return (1 - 2 * norm.sf(BOUND / deviation)) ** 1280


@cache
def reached(gap):
    """The chance that at most MORE hints carry the verifier across a gap of this deviation."""
    beyond = lambda x: norm.pdf(x) - x * norm.sf(x)
    lost = gap / GAMMA2 * (beyond(GAMMA2 / gap) - beyond(3 * GAMMA2 / gap))
    return (1 - lost) ** 1536 * binom.cdf(MORE, 1536, sqrt(2 / pi) * gap / (2 * GAMMA2))


def row(signers, slope, shift, fit, first, second, deviation):
    """Attempts with more hints at k = 1 and k = WIDER, and with 55 hints at k = WIDER for both sizes of t0."""
    def squared(a, b):
        u, v = first / (32 * a * a), second / (b * b)
        return 49 * 256 * (5 * u + 6 * v) + 2 * sqrt(1250 * 127 * 256 * (5 * u * u + 6 * v * v))

    length = lambda a, b: shift * sqrt(squared(a, b) / squared(1, 1))
    gap = lambda b, low=LOW_KEY: sqrt((deviation * b) ** 2 / 32 + signers * 4 ** (23 - 11) / 12 + low)
    more = lambda k: min((tests(signers, slope, length(a / 50, b / 10) / k) / (short(deviation * a / 50) * reached(round(gap(b / 10), -2))), gap(b / 10))
                         for a in range(38, 58) for b in range(10, 42))
    chance = brentq(lambda p: short(deviation) * binom.cdf(55, 1536, p) - fit, 1e-4, 0.1)
    kept = lambda k, low: min(tests(signers, slope, shift / (k * s / 100))
                              / (short(deviation * s / 100) * binom.cdf(55, 1536, chance * gap(s / 100, low) / gap(1))) for s in range(60, 121))
    return more(1), more(WIDER), kept(WIDER, LOW_KEY / WIDER**2), kept(WIDER, LOW_KEY), kept(1, LOW_KEY)


today = re.search(r"17 of 25 \| 0.0427; 4.9375 \| ([\d.]+);", (Path(__file__).resolve().parents[1] / "variants" / "rime_wider_costs.out").read_text())[1]
ramp = (17, 4.9375, 0.0427, tests(17, 4.9375, 0.0427) / float(today), 7.04**2, 1.403**2)
counts = (Path(__file__).resolve().parents[2] / "all-live" / "vectors" / "fit.txt").read_text()
live = (25, 4.8125, 0.0447, int(counts.split("narrow 17 of 25 = ")[1].split()[0]) / 4000, 5.5, 30 / 128)
widths = {"ramp": [sqrt(32 * v * 17) for v in (32.4e6, 33.2e6)], "all-live": [sqrt(32 * 23337092 * 25)]}
found = {}
for name, design in (("ramp", ramp), ("all-live", live)):
    signers, slope, shift, fit = design[:4]
    rows = [row(*design, d) for d in widths[name]]
    span = lambda values: (min(values), max(values))
    now, wide, gaps = span([r[0][0] for r in rows]), span([r[1][0] for r in rows]), span([r[0][1] for r in rows])
    kept = span([r[k] for r in rows for k in (2, 3)])
    found[name] = (*now, tests(signers, slope, shift / WIDER), *kept, *wide)
    print(f"{name}: tests {tests(signers, slope, shift):.1f}, share that fits {fit:.3f}, attempts {tests(signers, slope, shift) / fit:.1f},"
          f" best narrowing at current format {min(r[4] for r in rows):.1f}")
    print(f"   {MORE} hints: {now[0]:.1f} to {now[1]:.1f} attempts, at a gap of {gaps[0]:,.0f} to {gaps[1]:,.0f}")
    print(f"   bounds {WIDER} times wider: tests {found[name][2]:.2f}, 55 hints {kept[0]:.2f} to {kept[1]:.2f}, {MORE} hints {wide[0]:.2f} to {wide[1]:.2f}")
epochs = [signatures * WIDER**2 for signatures in (2400, 3600)]  # ideas/test-split/warded-signer.md
print("warded signer, signatures of an epoch by one set of 17, at least:", epochs)

near = lambda got, want: all(abs(a - b) <= 0.04 * b for a, b in zip(got, want))
check("ramp: 14 with more hints", near(found["ramp"][:2], (14, 14)))
check("ramp at k = 4: 2.5 for the tests, 2.7 to 3.1 with 55 hints, 2.0 to 2.1 with more", near(found["ramp"][2:], (2.5, 2.7, 3.1, 2.0, 2.1)))
check("all-live: 49 with more hints", near(found["all-live"][:2], (49, 49)))
check("all-live at k = 4: 3.8, 4.5 to 5.5, and 2.9", near(found["all-live"][2:], (3.8, 4.5, 5.5, 2.9, 2.9)))
check("epochs of 38,400 to 57,600 signatures", epochs == [38400, 57600])
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
