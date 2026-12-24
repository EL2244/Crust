"""The nonce tests of specs/pingo-robust.md in integers: thresholds, the errors of the program, and the computed steps of Lemma N in proofs/pingo-robust.md.

Run: python3 blame_levels.py              (about ten seconds)
Section 1 reads the integers of Table 5 from the specification. Its control moves each of them by one, and the check must then fail.
"""
import re
from pathlib import Path

import _audit
from _audit import *

ROWS[5, 7] = _audit._rows["ramp 5 7 5"]
ORDER, CELL, failed = ((5, 7), (7, 10), (13, 19), (17, 25)), 5592406, []
ERROR = 2.0**-20  # bounds the error of x, of each mean of (N1) and (N2) and of each term of (N3), which the program rounds down
SPECTRUM = 0.1  # bounds the error of the sum in (N5), either way


def check(name, ok, *found):
    print("ok  " if ok else "FAIL", name, *found, flush=True)
    failed.extend([] if ok else [name])


def variances(t, n):
    """Of y, of the second part of a nonce, and the unit W of the tests on e, for the draws of the specification."""
    first, second = ROWS[t, n][3:]
    noise = second**2 // t - CELL + 256
    return first**2 // t + 256, noise, noise + CELL


def exact(t, n, bits):
    """The thresholds before rounding, in units of these deviations."""
    each, (_, noise, unit) = bits + log(TESTS, 2), variances(t, n)
    return dict(part(each), norm=norm_point(each + 1), spectrum=spectrum_point(each) * ((noise + WIDER * HALF**2) / unit)**2 + 1,
                most=(HALF + 1 - sqrt(noise) * ndtri(2.0**-each / 3072)) / sqrt(unit))


def whole(h, unit):
    return dict(one=[ceil(x * 2**16) for x in h["one"]], all=[ceil(x * 2**16) for x in h["all"]], loss=[ceil(x * 2**16) for x in h["loss"]],
                count=h["count"], excess=[round(64 * x) for x in h["excess"]], norm=ceil(h["norm"]), spectrum=ceil(h["spectrum"] + SPECTRUM),
                most=ceil(h["most"] * sqrt(unit)))


def printed(i, bits):
    """The integers of Table 5 at this level for the row in column i: those on y, the norm, the spectrum and the largest size."""
    text = (Path(__file__).resolve().parents[3] / "specs/pingo-robust.md").read_text().split("**Table 5.**")[1]
    on_y, on_e = [[int(x.replace(",", "")) for x in re.findall(r"\d{1,3}(?:,\d{3})*", line)[1:]] for line in text.splitlines() if line.startswith(f"| {bits} |")][:2]
    return on_y + on_e[2 * i:2 * i + 2]


def rounds_up(table, h, unit):
    """Each integer is its exact threshold, in the units of the table, rounded up."""
    real = [x * 2**16 for k in ("one", "all", "loss") for x in h[k]] + [h["count"]] + [64 * x for x in h["excess"]] + [h["norm"], h["spectrum"] + SPECTRUM, h["most"] * sqrt(unit)]
    return len(table) == len(real) and all(y - 1 < x <= y for x, y in zip(real, table))


print("1. Thresholds. On y: level | cosh in a polynomial, in all, and clipped excess, in units of 2^-16 | count | excess above the clip, in units of 1/64")
E, W = {}, {}
for bits in (6, 12, 40):
    for t, n in ORDER:
        E[t, bits] = exact(t, n, bits)
        W[t, bits] = whole(E[t, bits], variances(t, n)[2])
    w = W[17, bits]
    print(bits, "|", w["one"], w["all"], w["loss"], "|", w["count"], "|", w["excess"])
print("On e: row | variance of y, unit W | level: norm over W, spectrum over W^2, largest size")
for i, (t, n) in enumerate(ORDER):
    print(f"{t} of {n} | {variances(t, n)[0]}, {variances(t, n)[2]} | " + " | ".join(f"{b}: {W[t, b]['norm']}, {W[t, b]['spectrum']}, {W[t, b]['most']}" for b in (6, 12, 40)))
    unit, table = variances(t, n)[2], {b: printed(i, b) for b in (12, 40)}
    above = lambda w: w["one"] + w["all"] + w["loss"] + [w["count"]] + w["excess"] + [w["norm"], w["spectrum"], w["most"]]
    check(f"{t} of {n}: each integer of Table 5 is its exact threshold rounded up, as printed above", all(rounds_up(v, E[t, b], unit) and v == above(W[t, b]) for b, v in table.items()))
    moved = [rounds_up(v[:j] + [v[j] + d] + v[j + 1:], E[t, b], unit) for b, v in table.items() for j in range(len(v)) for d in (-1, 1)]
    check(f"{t} of {n}: control, one integer moved by one", moved and not any(moved), f"fails in {moved.count(False)} of {len(moved)} cases")

print("\n2. The errors of the program")
x = 2.0**-24 + 2.0**(19 - 48) + 2.0**-40  # the shift, the root and the quotient
series = sum(4.2**(2 * k) / np.prod(np.arange(1, 2 * k + 1, dtype=float)) for k in range(13, 40))  # the terms that are left out
lost = 2 * 2.0**-40 * 34 + 4 * 2.0**-32  # two units at each step, times a term of the series, and the rounding of the square
check("x, and a mean of cosh, lie within 2^-20 of the true values", x < ERROR and 1.2 * 3.7 * (1.2 * x + 2.0**-24) + series + lost < ERROR,
      f"2^{log(x, 2):.1f}, 2^{log(1.2 * 3.7 * (1.2 * x + 2.0**-24) + series + lost, 2):.1f}")
root = sqrt(2) * 2.0**-24 * 16 * sqrt(2028) / 16  # the error of the root of G, for a norm that passes level 40
most = max(W[t, 40]["spectrum"] for t, _ in ORDER) + 1
shift = 4 * root * 128**0.25 * most**0.75 * 1.01 + 2 * sqrt(128 * most) / min(variances(t, n)[2] for t, n in ORDER)
check("the sum of (N5) lies within 0.1 of the true one", shift < SPECTRUM, round(shift, 3))
for t, n in ORDER:  # a coefficient of e given y: a normal value plus 1/2 at the centre of its cell, one unit further out beyond the step at q
    _, noise, unit = variances(t, n)
    wide, ends = sqrt(noise + WIDER * HALF**2), np.arange(-40, 41) * 2 * HALF
    ts = np.linspace(-1, 1, 641) * 4098 * wide / (wide - sqrt(noise))  # further out the order follows from the size of a cell
    loss = wide * (np.exp(-(ts / wide)**2 / 2) / sqrt(2 * pi) - ts / wide * ndtr(-ts / wide))
    tilt = [(1 - 1536 / norm_point(bits + log(TESTS, 2) + 1)) / 2 for bits in (12, 40)]
    worst, mean, moment = -np.inf, 0, 0
    for r in range(0, int(2 * HALF), 31):
        k = (ends - r - 0.5) / sqrt(noise)
        m = np.where(k[1:] > 0, ndtr(-k[:-1]) - ndtr(-k[1:]), ndtr(k[1:]) - ndtr(k[:-1]))
        for step in [None, *range(-12, 13)]:
            e = ends[:-1] - r + HALF
            if step is not None:
                at = step * 2 * HALF
                e = e + ((ends[:-1] >= at) if at >= r else -1.0 * (ends[1:] <= at))
            mean, moment = max(mean, abs(m @ e)), max(moment, *(m @ np.exp(x * e * e / unit) * sqrt(1 - 2 * x) for x in tilt))
            worst = max(worst, (np.maximum(e[None] - m @ e - ts[:, None], 0) @ m - loss).max())
    check(f"{t} of {n}: with the step at q, the mean is under 4.5, the moment of (N4) under a normal one, and convex order holds",
          mean < 4.5 and moment < 1 and worst < 0, round(mean, 2), round(moment, 5))
sys.exit(bool(failed))
