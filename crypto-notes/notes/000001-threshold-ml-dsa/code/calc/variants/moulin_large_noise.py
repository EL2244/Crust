"""The noise of Serac for large groups (proofs/serac-large.md, Theorem 4 and its proof): the chains of a signer for each number h0 = T - f of honest signers.

Run:  python3 moulin_large_noise.py              (under a minute)
      python3 moulin_large_noise.py --controls   takes chains that are one step shorter; the three marked checks must then fail

The table and the chains are those of specs/moulin-signing.md, section 2.1, the widths those of proofs/serac.md, section 1, and the rule for m and the
last weight that of proofs/serac-keys.md, section 2, all in exact integers. The factor of a chain follows Lemma 1 of proofs/moulin-signing.md.
The profile admits h0 up to 99. At points of eight bits at most, the engine's terms (M + slots <= 256, two slots, one cheater) admit 253.
"""
import re
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

from mpmath import exp, log, log1p, mp, mpf, pi, sqrt

mp.prec = 400
SHORT, bad = "--controls" in sys.argv, []
q, VAR, SCALES = 8380417, Fraction(132, 10) ** 2, (320, 384, 480)
real = lambda x: mpf(x.numerator) / x.denominator
bits = lambda x: float(log(x, 2))
WEIGHTS = [1, 6]
while len(WEIGHTS) < 14:
    WEIGHTS.append(7 * WEIGHTS[-1] - WEIGHTS[-2])


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


rho = [exp(-mpf(k * k) / (2 * real(VAR))) for k in range(500)]
masses = [int(2 ** 128 * r / (1 + 2 * sum(rho[1:156]))) for r in rho[:156]]
masses[0] = 2 ** 128 - 2 * sum(masses[1:])                      # of 0, 1, ..., 155 and their negatives, in units of 2^-128
DRAW = max(log(m * (1 + 2 * sum(rho[1:])) / (2 ** 128 * r)) for m, r in zip(masses, rho))      # nats over the discrete Gaussian, which lies under the density
ripple = lambda v: log1p(2 * sum(exp(-2 * pi ** 2 * v * n * n) for n in range(1, 9)))      # a normal density of variance v sums to at most this on a shifted Z


def chain(asked):
    """The weights for the variance asked, the nominal variance, the least inner deviation and the factor in nats."""
    m = max(i for i in range(1, 14) if VAR * sum(a * a for a in WEIGHTS[:i]) < asked)
    m -= SHORT and m > 1
    rest = asked / VAR - sum(a * a for a in WEIGHTS[:m])
    last = isqrt(-(-rest.numerator // rest.denominator) - 1) + 1      # the least integer whose square reaches rest
    total, inner = 1, []
    for a in WEIGHTS[1:m] + [last]:
        inner.append(real(VAR * total / (total + a * a)))
        total += a * a
    return dict(m=m, last=last, var=VAR * total, inner=sqrt(min(inner)), nats=(m + 1) * DRAW + sum(map(ripple, inner)))


def signer(k, h):
    """Both chains of one signer, and the factor of its 1,280 and 1,536 coefficients, with the step from densities to discrete Gaussians."""
    one, two = chain((Fraction(17, 10) * (k * q) ** 2 + 2 ** 34 * 32 * 1183 ** 2) / h), chain(Fraction(1200 ** 2, h))
    smooth = 2 * 1280 * ripple(real(one["var"] / 2 ** 34)) + 2 * 1536 * ripple(real(two["var"]))
    return one, two, 1280 * one["nats"] + 1536 * two["nats"] + smooth


def excess(c):
    """The largest ratio of the exact masses of a chain to the normal density of its nominal width, in nats."""
    law = {0: 1}
    for a in WEIGHTS[:c["m"]] + [c["last"]]:
        new = {}
        for x, p in law.items():
            for g in range(-155, 156):
                new[x + a * g] = new.get(x + a * g, 0) + p * masses[abs(g)]
        law = new
    v = real(c["var"])
    return max(log(mpf(p) / 2 ** (128 * c["m"] + 128) * sqrt(2 * pi * v)) + x * x / (2 * v) for x, p in law.items() if x >= 0)


print(f"1. A draw of the table has at most 1 + 2^{bits(DRAW):.3f} times the mass of the discrete Gaussian")
rows = {(k, h): signer(k, h) for k in SCALES for h in range(1, 254)}
stored = re.findall(r"(\d+), (\d+) \| \((\d+); ([\d,]+)\).* \| \((\d+); (\d+)\)", (Path(__file__).resolve().parent / "moulin_cores_keys.out").read_text())
same = [(a["m"], a["last"], b["m"], b["last"]) == tuple(int(x.replace(",", "")) for x in s[2:]) for s in stored for a, b, _ in [rows[int(s[0]), int(s[1])]]]
check(f"marked: the chains are those of moulin_cores_keys.out on {sum(same)} of its {len(same)} rows", len(same) == 7 and all(same))

print("2. Rows k, h0 | first chain (m; a), deviation | second chain | log2 of the factor of one signer, in nats")
for k, h in ((320, 1), (480, 1), (480, 9), (480, 12), (480, 18), (480, 22), (480, 34), (480, 67), (320, 99), (480, 99), (320, 253)):
    a, b, nats = rows[k, h]
    print(f"   {k}, {h} | ({a['m']}; {a['last']:,}), {float(sqrt(real(a['var'])) / 2 ** 17):.1f} | ({b['m']}; {b['last']}), {float(sqrt(real(b['var']))):.1f} | {bits(nats):.2f}")
for most, least in ((99, 120), (253, 75))[:2 - SHORT]:
    part = [x for (k, h), x in rows.items() if h <= most]
    shape = all(a["m"] <= 11 and b["m"] <= 3 and all(c["last"] <= WEIGHTS[c["m"]] for c in (a, b)) for a, b, _ in part)
    inner, worst = min(c["inner"] for x in part for c in x[:2]), max(x[2] for x in part)
    low = [float(sqrt(real(min(x[i]["var"] for x in part)))) / 2 ** (17 - 17 * i) for i in (0, 1)]
    text = f"h0 up to {most}, three scales: m is at most 11 and 3 and each last weight at most the next of the chain ({shape}); each step keeps {float(inner):.5f}; one signer costs 2^{bits(worst):.2f}"
    check("marked: " * (most == 99) + text, shape and inner > 1.9258 and worst < mpf(2) ** -89)
    check(f"h0 up to {most}: the least deviations are {low[0]:.0f} and {low[1]:.1f}, and the least that a profile may ask in the second part is {1200 / most ** 0.5:.1f}", min(low) > least and 1200 / most ** 0.5 > least)
print("   over 2^67 attempts of 67 signers among 100 beside 33: 2^%.1f nat, and 2^%.1f at 2^-89 for each of 100" % (67 + bits(67 * max(rows[k, 34][2] for k in SCALES)), 67 + bits(100) - 89))

print("3. Exact masses of the second chain: h0, (m; a), log2 of the largest excess over the density, beside the bound")
seen = [(h, b, excess(b)) for h in (9, 34, 99) for b in [rows[480, h][1]]]
print("   " + "; ".join(f"{h}, ({b['m']}; {b['last']}), {bits(x):.2f}, {bits(b['nats']):.2f}" for h, b, x in seen))
check("no excess passes its bound", all(x <= b["nats"] for _, b, x in seen))
check("marked: each excess is under 2^-100", all(x < mpf(2) ** -100 for *_, x in seen))
if SHORT:
    print(len(bad), "of 3 marked checks fail")
    sys.exit(len(bad) != 3 or not all(n.startswith("marked") for n in bad))
sys.exit(1 if bad else 0)
