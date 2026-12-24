# prices of tickets in calls, and the price that the first tree of each of the seven top formats would have as a ticket
from math import log2 as lg, sqrt, pi, ceil


def tree(N, l, t, w):
    lo, hi = 1e-6, 1.0
    for _ in range(60):
        f = (lo + hi) / 2
        if f * N * l < (8 * f**t * 2.0**-w) ** -0.5:
            lo = f
        else:
            hi = f
    return lo, lo * N * l


if __name__ == '__main__':
    for n in (24, 27, 30, 33, 36, 37, 39):
        print(
            'pair',
            n,
            'lg P %.2f, P* %.2f, maker %.2f'
            % (n / 3 - 1, lg(2 ** (n / 3) / 2 / 1.062), lg(sqrt(pi / 2) * 2 ** (n / 2))),
        )
    for lN, l, t, w in (
        (19, 16, 16, 20), (18, 16, 16, 19), (18, 16, 32, 16), (18, 16, 24, 18), (17, 32, 16, 19), (19, 16, 8, 21),
        (16, 16, 16, 16), (15, 16, 16, 16), (15, 16, 8, 17), (14, 16, 8, 16),
    ):
        f, P = tree(2**lN, l, t, w)
        d = lN - lg(t)
        print(
            'tree',
            lN,
            l,
            t,
            w,
            'phi %.3f lg P %.2f maker %.2f check calls %d bytes %d'
            % (f, lg(P), lg(2**lN * (l + 1) + 2**w), t * (l + ceil(d)) + t, t * ceil(d) * 32 + 68),
        )
    # rule R2's hashing before any ticket: the items of a full block (64 bytes each), a string of 2^19.6 bits and the
    # tree's bytes, with BLAKE3's parent nodes
    n = (13443 + 2**19.6 / 512 + 7236 / 64) * 17 / 16
    b = lg(n) + 15.85 - 19.6
    print(
        'R2 digests: %d compressions, lg gates per bit %.2f, share of the cap at 2^81 gates %.2f'
        % (n, b, 2 ** (81 + b - 94.4))
    )
    for g, (lN, w) in enumerate(((20, 19), (21, 21), (22, 21), (22, 20), (23, 22), (23, 21), (24, 21))):
        print(
            'top',
            g,
            'first tree: phi %.2f lg P %.2f'
            % (lambda x: (x[0], lg(x[1])))(tree(2**lN, 7, (42, 41, 41, 50, 49, 63, 63)[g], w)),
        )
