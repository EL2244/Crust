"""Widths when an assumption of the opening table is changed, at length 2^16 and by the cubic bound."""

from dataclasses import dataclass, replace
from math import ceil, factorial, log2, sqrt
from multiprocessing import Pool
from bound import Case, log_time, search


@dataclass(frozen=True)
class Slow(Case):
    work: float = 60  # log of the attacker's steps, of which 2^attacker are queries

    @property
    def T(self):
        return 2.0**self.work + 2.0 ** (self.proofs + self.steps)


BASE = Case()
UNIT = 2 * 24 * 6400  # gates to compute and uncompute Keccak-f[1600]
KEYED = 4  # calls of a keyed hash that take the place of the table's own hash function


def database(mu, a, n, e=20):
    """Lemma 6 of the quantum tower theorem: 2^mu entries, points of a bits, answers of n bits, error below 2^-e.

    Returns the gates of an access, and those not spent on the table's hash function."""
    r = 3 * mu + 2 * e + 8
    B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 2 * e + 7))
    k = r - mu
    assert 6 * 2**mu * sqrt(1 / factorial(B) + 2.5 * 2.0 ** (mu - r)) < 2.0**-e
    rest = B * (20 * k + 8 * (k + a + n + 1) + 40) + 3 * mu + 2 * a + 11 * n + k + 64
    return 2 * a * r + 2 * B * (r * r + 4 * r) + rest, rest


# a point holds a context, a statement and two digests; an answer holds 12 bits of grinding and 70 positions of 16 bits
GATES, REST = database(128, 826, 12 + 70 * 16)
# one of the three units of a clock step is the access to the database
C_TABLE, C_KEYED = 2 + ceil(GATES / UNIT), 2 + KEYED + ceil(REST / UNIT)

CASES = [
    ('2^60 queries within 2^70 steps', Slow(work=70)),
    ('t = 74 at 2^64 queries', replace(BASE, t=74, attacker=64)),
    ('t = 81 at b = 2^-20', replace(BASE, t=81, b=2.0**-20)),
    *[
        (f'a check of 2^{s} steps on every proof', replace(BASE, steps=log2(2**BASE.steps + 2**s)))
        for s in (20, 22, 40)
    ],
    ('the proof guessed among 2^40.5', replace(BASE, b=BASE.b * 2**-BASE.proofs)),
    (f'c = {C_TABLE}, database from addressable memory', replace(BASE, c=C_TABLE)),
    (f'c = {C_KEYED}, the same with a keyed hash', replace(BASE, c=C_KEYED)),
]


def row(item):
    name, x = item
    v = search(x)
    return (
        f"{name}: node {v['node']} ({v['width']:.2f}), digest {v['digest']}, "
        f"log T {log2(x.T):.2f}, log q {log2(x.q):.2f}, log e {log2(x.e):.1f}"
    )


if __name__ == '__main__':
    print('Widths at length 2^16')
    with Pool(2) as pool:
        print(*pool.map(row, CASES), sep='\n')
        for s in (20, 40):
            x = replace(BASE, steps=log2(2**BASE.steps + 2**s))
            found = pool.map(search, [replace(x, log_len=n) for n in (14, 16, 18)])
            print(f"a check of 2^{s} steps on every proof, lengths 2^14 / 2^16 / 2^18:", *(v['node'] for v in found))

    print('\nBits of error from one opening')
    each = -log2(BASE.e) / BASE.t
    print(f'{each:.2f} bits at t = {BASE.t}')
    for name, x in (('2^64', replace(BASE, attacker=64)), ('2^128', replace(BASE, attacker=128))):
        print(f'{name} queries: {ceil(-log2(x.e) / each)} openings')
    print(f'b = 2^-20: {ceil(-log2(replace(BASE, b=2.0**-20).e) / each)} openings')

    print('\nA database of 2^128 entries, within 2^-20')
    for a, n in ((300, 1132), (826, 1132), (1338, 1132)):
        s, rest = database(128, a, n)
        print(
            f'points of {a} bits, answers of {n}: {s / 1e6:.1f} million gates = {s / UNIT:.0f} units; '
            f'with a keyed hash {KEYED} + {rest / UNIT:.1f} units'
        )

    print('\nThe switch of keys: one run with the oracle simulated')
    print(f'log time {log_time(BASE, BASE.T):.1f}, with scans {log_time(replace(BASE, scan=2.0**-10), BASE.T):.1f}')

    print('\nMeasure and reprogram, 2 rounds and 2^60 queries')
    loss = 2 * BASE.r * BASE.attacker
    print(f'loss 2^{loss}, grinding returns 2^{BASE.r * BASE.g}, round errors below 2^{BASE.r * BASE.g - loss}')

    print('\nA preimage of any of 2^40.5 targets')
    v = search(BASE)
    time = log_time(BASE, v['X'] * v['one'])
    print(f'{int(2 * time + 2 - log2(BASE.extract * BASE.b) + BASE.proofs) + 1} bits')

    print('\nPaths at length 2^16 with TurboSHAKE256: 70 openings, a leaf of two hashes, 136 bytes a block')
    for arity, top, size in ((2, 128, 50), (2, 128, 32), (4, 256, 32)):
        depth = round((16 - log2(top)) / log2(arity))
        nodes = BASE.t * depth * (arity - 1) + top
        print(
            f'arity {arity}, {top} top nodes of {size} bytes: {BASE.t * (depth + 2)} calls, {nodes} nodes, '
            f'{nodes * size / 1000:.1f} kB; {top * size // 136 + 1} calls to digest the top nodes'
        )
