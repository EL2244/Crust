"""Figures for proofs/lower-bounds/reject-gap.md, section 3: Theorem 14, its table, and rows (i) and (j).

Run: python3 reject-gap-reads.py
"""
import math
from mpmath import mp, mpf, quad
from _gap_weights import B0, MARGIN, WEIGHTS, bound, from_hermite, rises, square, undo, weight

SIZES = (3, 5, 7, 9, 13, 17)


def smoothed_over_w(nodes, variance, centre, theta, damping):
    """(T g)(y) / w(y) at two points, by quadrature."""
    sd, centre, theta = mp.sqrt(mpf(variance)), mpf(centre), mpf(theta)
    q2, c = square(nodes)
    h, centre_g, sd_g = undo(c, centre, sd, theta, damping)
    value = lambda p, m, s: lambda y: mp.polyval(p[::-1], (y - m) / s) * mp.exp(-((y - m) / s) ** 2 / 2 + y * y / 2) / s
    g, w = value(from_hermite(h), centre_g, sd_g), value(q2, centre, sd)
    with mp.workdps(60):
        return [round(float(quad(lambda n: g(mp.sqrt(theta) * y + mp.sqrt(1 - theta) * n) * mp.npdf(n), list(range(-40, 41, 4))) / w(y)), 4)
                for y in (mpf("2.1"), mpf(7))]


print("T g / w:", smoothed_over_w(14, 0.92, 0.5, 0.2, 1), "| control, damping wrong by 1%:", smoothed_over_w(14, 0.92, 0.5, 0.2, mpf("1.01")))
print("T =", *SIZES)
for theta, listed in WEIGHTS.items():
    ws = [weight(*z, theta) for z in listed]
    for bits in (64, 80, 100, 128, 20):
        row = [max(bound(w, t, 2.0 ** -bits) for w in ws) for t in SIZES]
        print(f"theta {theta}, Adv 2^-{bits}" + (" (control)" if bits == 20 else "") + ":", " ".join(f"{math.exp(v):.5g}" for v in row),
              f"| slope at 17: {row[-1] / (17 ** 1.5 * B0):.3f}")
print(f"largest rise of a supremum on a grid eight times finer: {max(rises):.3f} nats, against a margin of {MARGIN}")
