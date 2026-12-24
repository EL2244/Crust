# Parts 8 and 9: the hash calls in the slot of a payment, and the parameter sets of the final proof.
from fractions import Fraction as Fr
from math import ceil, comb, floor, log2, prod


def up(a, b):
    return -(-a // b)


def lg(n):
    return (n - 1).bit_length()  # log2, rounded up


def calls(n):
    return up(n + 8, 136)


def bits(e):
    return floor(10 * (log2(e.denominator) - log2(e.numerator))) / 10


def leaf(name, ell, t, k, r, step, w0, ports):
    column = 32 + 2 * w0 + 8 + 2  # salt, symbols, one element of K', position
    first = 64 * (ports + 2 * t)
    later = [8 * (k + r), 16 * (2 * k // step - 1), 6 * (k + 128 * step)]  # g, P, the three z
    parts = [t * calls(column), t * lg(ell // (2 * t)), up(first, 128), *map(calls, later), 4]
    print(name, 'bytes', [column, 128, first, *later], 'calls', parts, 'total', sum(parts))
    return sum(parts)


spend = leaf('spend', 65536, 16, 512, 98, 2, 1996, 3)
approval = leaf('approval', 6400, 25, 160, 19, 1, 92, 1)
print('payment', spend + 2 * approval, 'calls, room for', 64 * 23 - 16)

q, ell, label = 2**128, 2**16, 31
for J, m, k, mu, r, t, A, b_zeta in [
    (896, 1, 448, 16, 197, 16, 900, 0),
    (1536, 2, 768, 32, 290, 18, 1397, 1),
    (1792, 1, 896, 32, 298, 19, 1689, 1),
    (1792, 2, 896, 32, 298, 19, 1689, 1),
    (3120, 4, 960, 32, 337, 19, 1689, 1),
    (6240, 8, 1664, 32, 481, 22, 2729, 2),
    (10240, 8, 1984, 64, 561, 23, 3127, 2),
]:
    assert J % 16 == 0 and k % 64 == 0 and A >= max(k + 2 * r + 1, k + 7 * mu + r)
    l, H, N, rows = lg(J), k // mu, k + 2 * r, 25 * up(J, 16 * (k // 64))
    tall = 2 ** lg(t) - t  # the t subtrees have two adjacent heights
    heights = [17 - lg(t)] * tall + [16 - lg(t)] * (t - tall)
    assert sum(2**h for h in heights) == ell
    errors = [
        Fr(comb(ell, N + 1), comb(A - r - 1, k + r) * ell ** (2 * (r + 1))),
        Fr(H + r - 1, q - 2**64),
        Fr(A - 1, t) ** t / prod(2**h for h in heights),
    ]
    grinding = [10, b_zeta, 21]
    eps = max(Fr(3, q), *(e / 2**b for e, b in zip(errors, grinding)))
    assert eps <= Fr(1, 2**120)
    elements = (
        m
        + 2 * (23 + 2 * lg(m))
        + 2 * l
        + 8 * (2 * l + 23)
        + 15  # steps 1, 3, 4, 5, 6
        + 2 * (5 + lg(rows // 25) + lg(mu))
        + H
    )  # step 7
    size = {
        'elements': 16 * elements,
        'polynomials': 2 * (2 * (k + r) + k + 7 * mu),
        'columns': 2 * t * rows,
        'paths': label * sum(heights),
        'root and nonces': 32 + sum(up(b, 8) + 1 for b in grinding if b),
    }
    products = rows * N * (N + 4 * r) + 4 * N**2 + (2 * rows + 2) * 2**19 + rows * 2**17
    steps = 2**18 + J + rows * (ell + 2 * r + 2) + 2 * (k + r) + up(products, 16)
    assert steps < 2**30
    print(f'J={J} m={m}: error bits before grinding', [bits(e) for e in errors], 'after', bits(eps))
    print('  bytes', sum(size.values()), size)
    print('  Unseal: log2 products', ceil(10 * log2(products)) / 10, 'log2 steps', ceil(10 * log2(steps)) / 10)
