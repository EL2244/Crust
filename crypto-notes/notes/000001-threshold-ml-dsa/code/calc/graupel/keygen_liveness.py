"""The chance that an honest run of Graupel's key generation fails K1 to K4 (proofs/graupel-keygen.md, section 12).

Run: python3 keygen_liveness.py   (about a minute)
The count is in _keygen_liveness.py, on the draws of Table 3 and the bounds of Table 5 of the specification. It takes projected values
as normal. Part 2 gives what the ternary matrix changes, from its exact generating function. Part 3 draws groups at their true sizes,
from the tables and chains of the specification, and compares counts at lower thresholds, since the true tail is too thin to sample.
Streams are ideal. Control: a matrix with no zero entries must miss the count and fail K1 often.
"""
from math import log, log2, sqrt

import numpy as np
from scipy.optimize import brentq

from _keygen_liveness import LENGTH, ROWS, constants, fails, limit, parts, tail

K = constants()
bits = lambda x: f"2^{log2(x[0]):.2f} (bound 2^{log2(x[1]):.2f})"
print("1. The normal count, with Chernoff's bound beside it")
for kind, (energy, count, mask) in parts(K, 17).items():
    mean, fixed = ROWS * (energy / 2 + mask) / limit(kind, 17), tail(limit(kind, 17), energy, 0, mask)
    print(f"T = 17, a {kind} group: mean {mean:.4f} of the limit; fails with {bits(tail(limit(kind, 17), energy, count, mask))}; 2^{log2(fixed[0]):.2f} at the mean norm")
for t in (2, 17, 128):
    all_ = fails(K, t, [(K["LONG"], K["SEED"])], K["DIG"], max(m for _, m in K["classes"]))
    print(f"T = {t}, {K['LONG']} + {K['SEED']} + 1 groups and {K['DIG']} digit sums:", ", ".join(f"{name} {bits(x)}" for name, x in all_.items()) + f"; all four {bits(sum(all_.values()))}")

T, rng = 2, np.random.default_rng(20480)
table = lambda scale, cut: np.cumsum(np.exp(-25 * np.arange(-cut, cut + 1) ** 2 / scale))
draw = lambda cum, shape: np.searchsorted(cum, rng.random(shape) * cum[-1]) - len(cum) // 2
GAUSS, ERROR = table(8712, 155), table(1296, 60)
chain = lambda shape, i, *last: sum(w * draw(GAUSS, shape) for w in K["gw"][:i] + list(last))
summed = lambda f: sum(f() for _ in range(T))


def tie_errors(n):
    """2^24 Gamma - W a for n honest runs, by steps 1 and 5 of round 23. Only W a modulo 2^24 matters."""
    w, low = np.array([K["W0"]] + [K["W1"]] * 127) % 2**24, lambda a: w * (a % 2**24) % 2**24
    opened, out = rng.integers(-20000, 20000, (n, 128)), 0
    for _ in range(T):
        a = chain((n, 128), 12, 5018819977)
        out += 2**24 * ((2**30 * low(a) + chain((n, 128), 19, 650 * 2**43) + 2**53) >> 54) - low(a)
        opened -= a
    return out + 2**24 * ((low(opened) + 2**23) >> 24) - low(opened)


ERRORS = {"long": lambda n: summed(lambda: draw(ERROR, (n, LENGTH))), "seed": lambda n: summed(lambda: chain((n, LENGTH), 2, 22, 8)), "tie": tie_errors}
MASKS = {"long": lambda n: summed(lambda: chain((n, ROWS), 3, 60, 6)), "seed": lambda n: summed(lambda: chain((n, ROWS), 5, 4218)),
         "tie": lambda n: summed(lambda: chain((n, ROWS), 6, 6962) + 2**16 * chain((n, ROWS), 5, 6747))}

print("2. The ternary matrix against a normal one, on one drawn vector at T = 2: change of the exponent of the tail at the limit")
nodes, weights = np.polynomial.hermite_e.hermegauss(120)
for kind, (_, _, mask) in parts(K, T).items():
    x = ERRORS[kind](1)[0].astype(float)
    var = x @ x / 2 + mask
    s = sqrt((1 - ROWS * var / limit(kind, T)) / var) * nodes  # E exp(u X^2) is the mean of E exp(sqrt(2u) g X) over a normal g, here at the best u
    ternary = np.array([2 * np.log(np.cosh(v * x / 2)).sum() for v in s]) + s * s * mask / 2
    gap = ROWS * (log(weights @ np.exp(ternary)) - log(weights @ np.exp(s * s * var / 2))) / log(2)
    print(f"a {kind} group: {gap:+.5f} bit")
    assert -0.001 < gap <= 0


def sample(kind, matrices, each, zeros=True):
    out = []
    for _ in range(matrices):
        errors = ERRORS[kind](each).astype(float)
        matrix = (1 - 2 * rng.integers(0, 2, (ROWS, errors.shape[1]), dtype=np.int8)) * (rng.integers(0, 2, (ROWS, errors.shape[1]), dtype=np.int8) if zeros else 1)
        out.append(((errors @ matrix.T.astype(float) + MASKS[kind](each)) ** 2).sum(1) / limit(kind, T))
    return np.concatenate(out)


print("3. Groups drawn at T = 2: mean over the limit, and counts above the points that the count passes with chance 10% and 1%")
for kind, matrices, each, zeros in (("long", 8, 256, True), ("seed", 2, 128, True), ("tie", 64, 128, True), ("long", 1, 256, False)):
    model, got = parts(K, T)[kind], sample(kind, matrices, each, zeros)
    mean, n = ROWS * (model[0] / 2 + model[2]) / limit(kind, T), len(got)
    fits, line = abs(got.mean() - mean) < 4 * got.std() / sqrt(n), []
    for p in (0.1, 0.01):
        above = (got > brentq(lambda r: tail(r * limit(kind, T), *model)[0] - p, 0.5, 1)).sum()
        fits &= abs(above - n * p) < 4 * sqrt(n * p * (1 - p))
        line.append(f"{above} ({n * p:.0f} +- {sqrt(n * p * (1 - p)):.0f})")
    print(f"{'' if zeros else 'control, no zero entries: '}{n} {kind} groups: mean {got.mean():.4f} +- {got.std() / sqrt(n):.4f} against {mean:.4f}; {', '.join(line)}; {(got > 1).sum()} above the limit")
    assert fits == zeros and ((got > 1).sum() == 0) == zeros
