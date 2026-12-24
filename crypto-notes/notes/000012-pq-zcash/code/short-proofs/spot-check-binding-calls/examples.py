# Small figures of Sections D and F: the worked window of the 42-call shape, dense linear maps, the all-checked chain,
# the price of unchecked calls, the batch challenge and the price of grinding.
from fractions import Fraction
from math import log2, ceil

C, X, B, ELL = 640, 74, 768, 133
S = {
    int(l.split()[0][2:]): [tuple(map(int, w.split('x'))) for w in l.split(':')[1].split()][::-1]
    for l in open('shapes.txt')
}
sh = S[42]
M = 2**19
bits = M + sum(n * s + 3 + ceil(log2(n + 1)) for n, s in sh)
right = (bits - (C - X) - 1) // C
c = [0] * len(sh)
for _ in range(right):
    i = min((i for i in range(len(sh)) if c[i] < sh[i][0]), key=lambda i: c[i])
    c[i] += 1
print(
    '42 calls, window from 0: bits',
    bits,
    'right calls at most',
    right,
    'of',
    sum(n for n, _ in sh),
    'log2 of the pass probability %.1f' % sum(log2(a / n) for a, (n, _) in zip(c, sh)),
)
z = M
ops = 0
for n, s in sh + [(1, 0)]:
    ops += n * B * z
    z += n * s
print('42 calls: output bits of the maps', B * (1 + sum(n for n, _ in sh)), 'entries of dense matrices %.2e' % ops)
a, b = C - 4, C - X - (ELL + 1)
print('single calls of %d bits: M <= %d J + %d; at 2^19 bits v = %d' % (ELL + 1, a, b, ceil((M - b) / a) + 1))
for v in (65, 73):
    p = 1 + sum(n for n, _ in S[v])
    print(v, 'calls: p', p, 'in checked calls, at the ratios 12,000 and 2,800: %.0f, %.0f' % (p / 12000, p / 2800))
for v in (42, 43):
    print(v, 'calls: total at the ratio 2,800: %.0f' % (v + (1 + sum(n for n, _ in S[v])) / 2800))

# The batch challenge: the largest probability of a tuple of calls, over uniform, when k bits are reduced modulo the
# product.
f, g = [], []
for sh in S.values():
    P = 1
    for n, _ in sh:
        P *= n
    assert P & (P - 1)
    k = round(sum(log2(n) for n, _ in sh))
    f.append(log2(Fraction(-(-(2**k) // P) * P, 2**k)))
    g.append(log2(Fraction(P, 2 ** (k + 16))))
print(
    'batch challenge: log2(1 + zeta) from %.2f to %.2f; with 16 more bits, log2 zeta below %.2f'
    % (min(f), max(f), max(g))
)
# Grinding against checked calls, at 2^19 bits: the saving per string against the 58-call shape, and the batch that
# repays it.
total = lambda v, r: v + (1 + sum(n for n, _ in S[v])) / r
for bits, vs in ((44, (42, 43)), (24, (50,))):
    for r in (12000, 2800):
        save = total(58, r) - min(total(v, r) for v in vs)
        cost = 2**bits / r
        print(
            '%d bits of grinding, ratio %d: %.3g checked calls, saving %.1f a string, batch %.3g'
            % (bits, r, cost, save, cost / save)
        )
