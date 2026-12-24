# Lemma 7: the errors of the plain binary-field IOP with challenges in GF(2^256), one out-of-domain point in its commit phase,
# and the added linear claims. The rows are those of Theorem 1 of the page on that IOP, with one lane and one dot-product lane.
# Section I: the verifier's calls, and what a load gains over rehashing once they are charged to it.
from math import ceil, comb, log2, sqrt
from verify_cost import best
LOG_Q, M = 256, 1024
LOAD, REHASH, ZONE = 653, 4096, 128  # units at P1; ZONE is the price of 256 blocks in place of 128
def errors(nb, levels):
    "levels are (variables folded, log of leaves per stratum, check bits, strata)"
    m = [nb + 8 - sum(x[0] for x in levels[:l + 1]) for l in range(len(levels))]; code = []
    for l, (_, d, _, t) in enumerate(levels):
        n, D = t << d, 2**m[l] - 1; A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
        code.append((n, A, n * (A - D) // (A * A - n * D), 8 / 3 * n * n * (M + .5)**3 / D))
    L0 = code[0][2]; bits = lambda x: LOG_Q - log2(x)
    out = {'ambiguous point': bits(comb(L0, 2) * (2**(nb + 8) - 1)), 'rho': bits(3 * 2**(nb + 2) * L0), 'z': bits(126 * L0), 'sumcheck': bits(2 * L0),
           'alpha': bits(8 * L0), 'ring switch and claims': bits(2**31 * L0)}
    for l, ((n, A, L, B), (_, _, g, t)) in enumerate(zip(code, levels)):
        out['fold %d' % l] = bits(B + 2 * L)
        if l: out['zeta %d' % l] = bits(comb(L, 2) << m[l - 1])
        out['queries %d' % l] = g - log2(((A - 1) / n)**t + (t + 1) * (code[l + 1][2] if l + 1 < len(code) else 1) / 2**LOG_Q)
    return L0, out
def calls(nb, levels, rows, e):
    "the verifier's hash calls in a plain shape, counted as in zero-knowledge/hiding-binary-iop/parameters.py, for challenges of e words"
    up = lambda a, b: -(-a // b)
    last = nb + 8 - sum(x[0] for x in levels)
    total, squeezes = 1, 1
    for l, (k, d, g, t) in enumerate(levels):
        total += t * (up((e << k if l else rows) - 4, 8) + 2 * (d // 3) + d % 3) + up(t - 1, 2)
        squeezes += up(up(g + t * d, 64) + e, 4) - 1
    words = [4, 63 * e] + [2 * e] * (nb + 8) + [6 * e] + [2 * e] * 14 + [64 * e] + [2 * e] * levels[0][0]
    for k, _, _, _ in levels[1:]:
        words += [4, e + 1] + [2 * e] * k
    words += [2 * e] * last + [(e << last) + 1]
    return total + squeezes + sum(up(w, 8) for w in words)
SHAPES = ((11, [(6, 12, 18, 48), (4, 12, 19, 28)], 49), (14, [(6, 12, 20, 88), (4, 12, 19, 41), (4, 10, 16, 32)], 52))
for nb, levels, _ in SHAPES:
    L0, e = errors(nb, levels)
    print('2^%d blocks, list at level 0: %d; bits:' % (nb, L0), ', '.join('%s %.1f' % x for x in e.items()), '; least %.2f' % min(e.values()))
for nb, levels, rows in SHAPES:
    three, four, full = calls(nb, levels, rows, 3), calls(nb, levels, rows, 4), calls(nb, levels, 64, 4)
    in_step, separate = LOAD + four - three + min(full - four, ZONE), LOAD + min(full, four + ZONE)
    print('2^%d blocks, %d rows, calls: %d at e = 3, %d at e = 4, %d with 64 rows (+%d);' % (nb, rows, three, four, full, full - four),
          'factor gained by a load: in-step %.2f, separate proof %.2f' % (REHASH / in_step, REHASH / separate))
print('model of verify_cost.py at 2^22 bits, (units, calls):', [best(22, r, g) for r, g in ((6, 20), (4, 20), (4, 16), (3, 20))])
