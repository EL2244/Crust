"""An estimate of the field products that the extractor of Theorem 2 makes with the decoder of Lemma S1.

An additive FFT of length M takes (M / 2) log2 M products. In the Cantor basis, a change between monomials and the
polynomials X_I takes only additions.
"""

from math import log2

from shape import SLOTS, levels, lg


def fft(M):
    return M * lg(M) // 2


def level(v, first):
    R, N, k = v['R'], v['N'], v['k']
    e = v['r0'] if v['last'] else R * v['j']
    A = v['a'] if v['last'] else v['a'] + (R - 1) * v['j']
    symbols = 129 if first else 2**R  # symbols in a column
    rows = 33 if first else 2**R  # at level 0, four rows over B are decoded as one
    # evaluate g' and the multipliers, and mix every column
    if v['last']:
        find = (1 + symbols) * -(-N >> lg(k + e)) * fft(2 ** lg(k + e)) + symbols * N
    else:  # evaluate the decoded g, and fold every column
        find = -(-N >> lg(k)) * fft(2 ** lg(k)) + symbols * N
    # Some coset of M points holds its share of the A points. Take the least M for which that is more than k + 2e.
    M = next(2**d for d in range(lg(N) + 1) if -(-A // -(-N >> d)) > k + 2 * e)
    # Z, by a tree of products
    vanishing = sum(3 * (M >> d) * fft(2 ** (d + 1)) // 2 + M for d in range(lg(M)))
    vanishing += 6 * fft(M) + 4 * M  # values of Z and Z' on two cosets, and inverses
    # mix, power sums, Berlekamp-Massey, roots
    locate = rows * (k + 2 * e) + 2 * fft(M) + 2 * e * e + 2 * e
    decode = rows * (fft(M) + 2 * fft(M) + 2 * M)  # interpolate, evaluate, divide, interpolate
    return find, vanishing, locate, decode


print('slots   find  vanishing  locate  decode   all (log2 of products)')
for n in SLOTS:
    parts = [sum(x) for x in zip(*(level(v, l == 0) for l, v in enumerate(levels(n))))]
    print('%5d %6.1f %10.1f %7.1f %7.1f %5.1f' % (n, *map(log2, parts), log2(sum(parts))))
