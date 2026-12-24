#!/usr/bin/env python3
"""Constants of Lemma 45(c) and (e), and the fit of both routes to the published instances, in Appendix B.
The output is in dual_route.out. The two modulus switches are built and tested in key_switches.py."""

import os, sys
from math import exp, lgamma, log, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, sis_block_l2

p = 2**254 + 45560315531419706090280762371685220353
d, L, columns = 64, 170, 31
# The bound on the fold: the padded node's, and that of the capped setting of the lattice-node design.
BOUNDS = ('padded node', sqrt(2**42 - 1 + 5 * 2**37)), ('capped setting', sqrt(2**42 - 1 + 2**37))


def show_margin(name, ratio):
    print('  %s: margin %.3f bit, or %.1f%% of B' % (name, log2(ratio), 100 * (ratio - 1)))


print('(c) the cap')
norms = {0: 1.0}
for _ in range(d):
    step = {}
    for x, w in norms.items():
        for square, share in (0, 0.2), (1, 0.4), (4, 0.4):
            step[x + square] = step.get(x + square, 0) + w * share
    norms = step
within = sum(w for x, w in norms.items() if x <= L) ** columns
print('  all %d challenges within %d with probability %.4f' % (columns, L, within))
fails = 1 - 0.999 * within  # 0.999: a run finishes without the cap (Theorem H'' of the lattice merge proof)
print(
    '  a run, which otherwise finishes with probability 0.999, fails with probability %.4f, and 27 runs with 2^%.1f'
    % (fails, 27 * log2(fails))
)
print(
    '  distance of two releases at 27 runs for 16: 2^%.2f, with tails cut 2^%.2f'
    % (-130.5 + log2(27 / 16), -129.69 + log2(27 / 16))
)


# (e) The volume test. Scale the noise <v, b> to unit variance at each embedding, so that its squared
# length has mean n, the dimension. Accept if it lies within squared distance u n of the scaled lattice.
# On LWE samples Markov's inequality gives 1 - 1/u, from second moments alone. On uniform samples the
# test passes with probability at most the ball's volume times g^n, where g is the product in (e).
def uniform_passes(g, n, u):
    return exp(min(0, n / 2 * log(pi * u * n * g * g) - lgamma(n / 2 + 1)))


def largest_product(n, u, allowed):
    """The g at which uniform samples pass with the allowed probability."""
    return exp((log(allowed) + lgamma(n / 2 + 1)) / n) / sqrt(pi * u * n)


print('(e) the volume test at u = 16/15, which LWE samples pass with probability 1/16')
print('  1 / sqrt(2 pi e) = %.4f' % (1 / sqrt(2 * pi * exp(1))))
LIMIT = {}
for tests in 1, 32:
    LIMIT[tests] = largest_product(d * tests, 16 / 15, 1 / 32)
    print('  %d closest vector problems: advantage 1/32 up to a product of %.4f' % (tests, LIMIT[tests]))

print('Errors, besides the digest terms')
for name, points in ('first', 1), ('second', 128):
    print('  %s route: log2 %.2f' % (name, log2(2**-135 + columns * points / 5**d + 64725 / p)))

print('First route: CauchyFold, Table 7, row linear/0/A (rank 21, q = 2^48 - 59, norm 5,050,168,746)')
growth = sqrt(1 + 16 / 15 * 21 * d / 12)
print('  the switch at theta = 1/15 multiplies the norm by 2^%.3f and divides the advantage by 16' % log2(growth))
for name, B in BOUNDS:
    show_margin(name, 5050168746 / (1.911 * 8 * sqrt(L) * B * growth))

print('Second route: Jeudy and Sanders, Table B.2 (degree 2,048, ternary secret, errors within 5)')
Q, degree, var_secret, var_error = 55473438037, 2048, 2 / 3, 10
E8, CUBE = 929 / 12960, 1 / 12  # normalized second moments


def relative_noise(moment):
    """Eight entries modulo Q go to one modulo p. A uniform offset within 1 / 2Q keeps the key uniform."""
    rounding = moment * p ** (-1 / 4) + CUBE / Q**2
    return sqrt(var_error / Q**2 + degree * var_secret * rounding)


print(
    '  log2 relative noise: %.3f by E8, %.3f one coordinate at a time'
    % (log2(relative_noise(E8)), log2(relative_noise(CUBE)))
)
for name, B in BOUNDS:
    g = 2.812 * sqrt(L) * B * relative_noise(E8)
    best = max(1 - 1 / u - uniform_passes(g, degree, u) for u in (1 + i / 10000 for i in range(1, 3000)))
    print(
        '  %s: product %.4f, uniform samples pass at u = 16/15 with probability 2^%.0f, best advantage 1/%.1f'
        % (name, g, log2(uniform_passes(g, degree, 16 / 15)), 1 / best)
    )
    show_margin(name, LIMIT[32] / g)
    show_margin(name + ', one coordinate at a time', LIMIT[32] / g * relative_noise(E8) / relative_noise(CUBE))
    show_margin(name + ', openings not ruled', LIMIT[32] / g * 2.812 / 8)

# By Lemma (reference run), part (b), the solver runs the extractor once and repeats it from two later states.
print('Loss in expected time: the runs of the solver times the factor on the advantage')
for name, points, factors in ('first', 2, (16,)), ('second', 128, (16, 32)):
    runs = 4 + columns * (points - 1)
    solver = 3 * runs - 3
    print(
        '  %s route: extractor %d runs, solver %d, log2 loss %s'
        % (name, runs, solver, ' to '.join('%.1f' % log2(solver * f) for f in factors))
    )
    print('    with a second level: %s' % ' to '.join('%.1f' % log2(runs * solver * f) for f in factors))
print('If strict time t wins with advantage at most t / W, then stopping the solver gives an error of at most')
print('2 sqrt(loss T / W), for a prover of time T. Take W = 2^(0.292 b) at block size b.')
# The width is that of Table 7, and 581 is quoted from Table B.2.
for name, b, points, factor in (
    ('first', sis_block_l2(21 * d, 1198464, 2**48 - 59, 5050168746), 2, 16),
    ('second', 581, 128, 32),
):
    room = core_svp(b) - log2((3 * (4 + columns * (points - 1)) - 3) * factor)
    print(
        '  %s route: block size %d, error 1/2 at T = 2^%.1f, and 2^%.1f at T = 2^128'
        % (name, b, room - 4, 1 + (128 - room) / 2)
    )
