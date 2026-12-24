#!/usr/bin/env python3
# Section S4: the reduction on the flat energy (Theorem S4.6) and with nested filters (Theorem Q), at a given constant
# of the main term.
# Both are tuned for the least 3 log T_2 + log weight, where the weight multiplies Fill's collapsing gap, with b = 1/4,
# the least y, and an error of Cut that adds 2^-20 to p_h. Logarithms are to base 2.
import itertools, os, sys
from math import asin, ceil, log, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from six_round import SETS

N0, LEAK, LINKS = 2.0**38, 2.0**-20, 10  # candidates, Cut's share of p_h, links in a chain
AMP = 0.25 * (1 - 0.275)  # b'
# the main term is MAIN q^2 times the error that the energy sees, over the threshold
MAIN = 4.12
grid = lambda a, b, step: [a + i * step for i in range(round((b - a) / step))]


def flat(eps, bits, t, l, main):
    "log T_2/T, log weight, log of the length of Cut's window, and the parameters"
    top = max(e * 2.0**-b for e, b in zip(eps, bits))
    best = None
    for e, slack in itertools.product(grid(0.35, 0.86, 0.025), (0.1, 0.15, 0.25, 0.4, 0.6, 1)):
        constant = (
            lambda x: MAIN
            * max(
                2.0**-b * ((sqrt(p) + sqrt((1 + slack) / x)) ** 2 + (i == 0) / x)
                for i, (p, b) in enumerate(zip(eps, bits))
            )
            / e
            / top
        )
        lo, hi = 40, 140  # the least log stiffness that gives this main term
        if constant(2.0**hi) > main:
            continue
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if constant(2.0**mid) > main else (lo, mid)
        for gap, J, zeta, C in itertools.product(
            grid(0.02, 0.3, 0.02), range(13, 21), (0.04, 0.06, 0.09, 0.13, 0.18, 0.24, 0.3), (1, 2, 4)
        ):
            e1 = e + 2**-10
            e2 = e1 + gap
            margin = 1 - e2 - t * 1.63**-J - zeta - 2**-9
            if margin < 0.03 or zeta / 2.25 / J / l > 1.63**-J / 1000:
                continue
            W0 = 1 - (1 - AMP) ** C
            y = N0 * (1 + e / slack)
            m = sqrt(3 * y + 4) / 4
            # in units of sqrt x
            delta = LEAK * margin * W0 / (C * y / 4)
            window = log(36 / delta) / (sqrt(e2) - sqrt(e1))
            time = log2(2 * (2 * C * m * 9 * window / 16 + 3.55 * J * J * l / zeta)) + hi / 2
            weight = log2(1.63 * J * LINKS / margin / W0)
            if best is None or 3 * time + weight < best[0]:
                best = (
                    3 * time + weight,
                    time,
                    weight,
                    log2(window) + hi / 2,
                    'log x %.1f, l %g, e %.3f, e2 %.3f, J %d, zeta %g, C %d' % (hi, slack, e, e2, J, zeta, C),
                )
    return best[1:]


def nested(eps, bits, t, l, main):
    top = max(e * 2.0**-b for e, b in zip(eps, bits))
    best = None
    for e in grid(0.3, 0.9, 0.02):
        seen = main * e / MAIN * top
        if seen <= 1.02 * top:
            continue
        tau = [(2.0**b * seen - p) / (1 + (i == 0)) for i, (p, b) in enumerate(zip(eps, bits))]
        norm = 1 + sum(2.0**b * seen / v for b, v in zip(bits, tau))
        turn = 4 * 1.25 / sqrt(min(tau))
        for gap, zeta, C in itertools.product((0.005, 0.01, 0.02, 0.04), grid(0.04, 0.6, 0.02), (1, 4, 8, 16)):
            e2 = e + gap
            margin = 1 - e2 - 0.03 - zeta
            if margin < 0.03:
                continue
            W0 = 1 - (1 - AMP) ** C
            m = sqrt(3 * N0 + 4) / 4
            delta = sqrt(LEAK * margin * W0 / (C * N0 / 4 * norm))
            angle = asin(sqrt(e2 / norm)) - asin(sqrt(e / norm))
            window = 10.0
            for _ in range(6):
                window = log(4 * (window + 1) / delta) / angle
            J = ceil(log(2 * t / zeta) / log(1.25))
            time = log2((2 * C * m * (window + 4) + 14 * pi * (norm + 2) * J * J * l / zeta) * turn)
            weight = log2(J * LINKS / 2 / margin / W0)
            if best is None or 3 * time + weight < best[0]:
                best = 3 * time + weight, time, weight, 'e1 %.2f, e2 %.3f, J %d, zeta %.2f, C %d' % (e, e2, J, zeta, C)
    return best[1:]


for name in ('base', 'middle'):
    S = SETS[name]
    for main in (8.2, 12, 16):
        a, b = nested(S['ep'], S['b'], S['t'], S['l'], main), flat(S['ep'], S['b'], S['t'], S['l'], main)
        print(
            '%s, main term %g: nested time %.1f, weight %.1f (%s); flat time %.1f, weight %.1f, window %.1f (%s)'
            % (name, main, *a, *b),
            flush=True,
        )
x, e1, gap, delta = 2.0**116, 0.7 + 2**-10, 0.005, 2.0**-80
print(
    "Cut's window at the choices of Section S13: %.1f" % log2(log(36 / delta) / (sqrt(e1 + gap) - sqrt(e1)) * sqrt(x))
)
