# Smaller figures: challenges reduced from short strings and seeds (Section 2), lists that admit cohorts of one
# (Section 6), room in the types of Section 9, and the work factor of Section 10.
from math import ceil, exp, log2

import node_sizes as ns

print('log2 growth of the last-round error when a position is reduced from a string of 16 or 32 bits')
for name, p in ns.TYPES.items():
    ell, t = p.get('ell', 20480), p.get('t', 32)
    sizes = [ell // t] * (t - ell % t) + [ell // t + 1] * (ell % t)
    print(' ', name, ['%.5f' % sum(log2(ceil(2**w / s) * s / 2**w) for s in sizes) for w in (16, 32)])

T, r, n, b = 114.8, 8, 64, 30
print("log2 of 2 r Q' T 2^-sigma at T = 2^114.8:", [(s, round(log2(2 * r * n) + 2 * T - b - s, 1)) for s in (256, 128)])
print('seconds that 63 entries last at 12 cohorts of one a second, beside the clock: %.1f' % (63 / 13))

# z_0 of 176 bytes (11 elements), and n = 128: ticks and evaluation lists one level deeper
Z, J, old = 11, 27, ns.messages


def messages(J, c, *a):
    m = old(J, c, *a)
    return [m[0] + 16 * (Z - 4) * (1 + c)] + m[1:]


ns.messages, ns.TICK, ns.PLACE = messages, 10, 7
room = 64 * J - 1 - ns.up(Z + (Z + 1) * 2, 8)
print('room of a two-slot type', room, '; calls of Check and calls left, by type of child')
for name, p in ns.TYPES.items():
    print(' ', name, ns.check(J, **p)[0], room - ns.check(J, **p)[0])

L = 255.5
print(
    'collision bound for 2^255.5 calls: random oracle %.3f, claimed excess %.3f'
    % (2 ** (2 * L - 513), 1 - exp(-(2 ** (2 * L - 513))))
)
