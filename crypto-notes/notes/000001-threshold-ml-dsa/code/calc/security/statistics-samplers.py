"""How close Moulin's Gaussian sampler is to the distribution that the proof assumes (security/moulin-distributions.md).

Run: python3 statistics-samplers.py

A draw sums table draws of D_13.2 times a chain of weights. The proof needs an upper bound on the ratio of masses.
"""
from mpmath import exp, floor, log, mp, mpf, pi, sqrt

mp.dps = 120
P = 240 * 8380417 * 2**13 + 1
s = mpf(66) / 5
rho = [exp(-mpf(k * k) / (2 * s * s)) for k in range(1200)]
whole = 1 + 2 * sum(rho[1:])


def table_ratio(top):
    """The largest ratio of the table's mass (128-bit floors on -top..top, the rest at 0) to the mass of D_13.2."""
    cut = 1 + 2 * sum(rho[1:top + 1])
    masses = [floor(2**128 * rho[k] / cut) / 2**128 for k in range(1, top + 1)]
    return max([m * whole / rho[k + 1] for k, m in enumerate(masses)] + [(1 - 2 * sum(masses)) * whole])


def chain(count):
    weights = [1, 6]
    while len(weights) < count:
        weights.append(7 * weights[-1] - weights[-2])
    return weights


ratio = table_ratio(155)
print(f"table on -155..155: largest ratio 1 + 2^{float(log(ratio - 1, 2)):.1f}")
print(f"control, table on -140..140: 1 + 2^{float(log(table_ratio(140) - 1, 2)):.1f}")
for name, weights in (("y, row small", chain(20) + [715 * 2**44]), ("y', row small", chain(19) + [925 * 2**41]),
                      ("y, row large", chain(20) + [658 * 2**44]), ("y', row large", chain(19) + [754 * 2**41]),
                      ("wide mask", chain(13))):
    square, inner = mpf(1), []
    for w in weights[1:]:  # adding w X to a sum of width s sqrt(square) costs 1 + 2 exp(-2 pi^2 inner^2), by Poisson's formula
        inner.append(s * sqrt(square / (square + mpf(w)**2)))
        square += mpf(w)**2
    loss = len(weights) * log(ratio) + sum(log((1 + 2.000001 * exp(-2 * pi**2 * i**2))) for i in inner)
    print(f"{name}: width 2^{float(log(s * sqrt(square), 2)):.3f} ({float(s * sqrt(square) / P):.1f} P), least inner width "
          f"{float(min(inner)):.4f}, log ratio 2^{float(log(loss, 2)):.1f} a draw, 2^{float(log(loss * 2816 * 2**60, 2)):.1f} over 2^60 attempts")
