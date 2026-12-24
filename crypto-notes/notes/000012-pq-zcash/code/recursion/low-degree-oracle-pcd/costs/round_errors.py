# The error of each round of the prototype's oracle proof, in bits after grinding, by the step numbers of
# Appendix B (Theorem 27 and Proposition 29), with the constants of the two levels, the probes and the
# mean number of grinding queries.
from fractions import Fraction
from math import ceil, isqrt, log2

D = 2048      # degree of f
GROUP = 112   # gates in a group
GRIND = dict(nu=15, r1=19, batch=8, fold=14, pins=4, tail=3, own_round=6)


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def level(strata, points, bits, k, height, kappa, max_list):
    """Finds a0, L, D', d' and theta for Lemma 5 so that pins and folds have 128 bits, with a1 as small as it can."""
    n = strata * points
    start = isqrt(n * (k - 1)) + 1
    for a0 in range(start, int(start * 1.05), max(1, start // 4000)):
        L = n * (a0 - k + 1) // (a0 * a0 - n * (k - 1))
        if L > max_list:
            continue
        found = []
        for lg_lines in range(2, 40):
            lg_theta = max((3 * (128 + log2(L) - lg_lines) - (4 + i) * (128 - (kappa + height - i))) / i
                           for i in range(1, height + 1))
            luck = height * 2.0 ** (lg_theta + 128)              # q R theta
            rest = 2 ** GRIND['fold'] - 2 ** lg_lines - 2 - luck
            if rest <= 1 or luck + 1 > 2 ** GRIND['pins']:
                continue
            d = ceil(n / rest)
            if a0 - height * d >= k:
                found.append((a0 + height * d, 2 ** lg_lines, d, luck, lg_theta))
        if found:
            a1, lines, d, luck, lg_theta = min(found)
            print('  n %d  strata %d  a0 %d  L %d  D\' %d  d\' %d  lg theta %.2f' % (n, strata, a0, L, lines, d, lg_theta))
            return dict(L=L, pins=128 + GRIND['pins'] - log2(luck + 1),
                        fold=128 + GRIND['fold'] - log2(n / d + lines + 2 + luck),
                        miss=2.0 ** (128 + strata * lg(Fraction(a1 - 1, strata * 2 ** bits))),   # q times the first term
                        claims=strata + height + 4,
                        refused=strata * (bits - log2(points)))   # bits lost to addresses out of range


def proof(name, children, level0, level1, z0, z1, max_list):
    """level0 and level1 are (strata, points in a stratum, address bits); z0 and z1 are ground at the places."""
    four = children == 4
    groups, nodes, k0, kappa, height1 = (51, 58, 14848, 14, 5) if four else (25, 28, 7232, 13, 4)
    g_r2 = 18 if four else 17
    print(name)
    a = level(*level0, k0, 6, kappa, max_list)
    b = level(*level1, k0 >> height1, height1, 9, 2 ** 12)
    L = a['L']
    own_round = level0[0] * level0[2] > 512   # the places fill all five challenge words
    bits = {'1a': 128 + GRIND['nu'] - log2((9 if four else 7) * L), '1b,1c': 128 + GRIND['nu'] - log2(5 * L),
            '2': 256 - 2 * (kappa + 6) + 1 - 2 * log2(L), '3': 128 + GRIND['r1'] - log2(GROUP * D), '4': a['pins'],
            '5': 128 + g_r2 - log2(nodes * D), '6': 128 + GRIND['batch'] - log2(140), '7': a['fold'], '8': b['pins'],
            '9': 128 + z0 - log2(a['miss'] + (0 if own_round else a['claims']))}
    if own_round:
        bits['9, second round'] = 128 + GRIND['own_round'] - log2(a['claims'])
    bits.update({'10': b['fold'], '11': 128 + z1 - log2(b['miss'] + b['claims']), '12': 128 + GRIND['tail'] - log2(6)})
    print('  bits by step:', ', '.join('%s %.2f' % x for x in bits.items()))
    print('  least %.3f' % min(bits.values()))
    assert min(bits.values()) >= 128
    probes = max((groups * GROUP + children) * L, children + groups * ((GROUP - 1) * D + 1), (nodes - 1) * D + 1)
    tries = (3 * 2 ** GRIND['nu'] + 1 + 2 ** GRIND['r1'] + 2 ** g_r2 + 2 ** GRIND['batch']
             + (6 + height1) * 2 ** GRIND['fold'] + 2 * 2 ** GRIND['pins'] + 5 * 2 ** GRIND['tail']
             + own_round * 2 ** GRIND['own_round'] + 2 ** (z0 + a['refused']) + 2 ** (z1 + b['refused']))
    print('  probes %d = 2^%.2f, grinding queries %d = 2^%.2f' % (probes, log2(probes), tries, log2(tries)))


proof('two children, mergeable', 2, (35, 5 ** 6, 14), (26, 2 * 5 ** 5, 13), 17, 8, 2978)
proof('two children, final', 2, (27, 2 ** 16, 16), (19, 2 ** 16, 16), 22, 20, 2978)
proof('four children, mergeable', 4, (35, 2 * 5 ** 6, 15), (26, 2 * 5 ** 5, 13), 18, 9, 2935)
proof('four children, final', 4, (27, 2 ** 17, 17), (19, 2 ** 16, 16), 22, 21, 2935)
