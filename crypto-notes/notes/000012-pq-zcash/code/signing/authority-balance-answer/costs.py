#!/usr/bin/env python3
"""Sizes off the table of sets, and an estimate of the early proof's circuit in hash calls (BLAKE3 compressions).

The link E3 is an identity over the integers, G (t0 + A s1) + res - round(q t / D) = q x, checked modulo primes of
about 23 bits that have a number-theoretic transform. Its products are priced by scaling from the circuit that we
built for the same kind of relation, a shifted ML-DSA-87 key (../../keys/stock-verifier-key-shift/circuit)."""

import os, re, sys
from math import ceil, log2, sqrt

sys.dont_write_bytecode = True
from sets import d, Q, N2, M2, SETS, BASE

AND = 10416  # AND gates in one compression
PRIME = 22.9  # bits of each prime
transform = lambda d: d // 2 * int(log2(d))  # products in one transform
# the shifted key: transforms of 7 inputs and 8 outputs, then 8 x 7 slot products
BUILT = (7 + 8) * transform(256) + 8 * 7 * 256
PRICE = {'adders': 393 / BUILT, 'lane': 117 / BUILT}
# chunks of 1,024 bytes are joined by one call each
hashing = lambda b: ceil(b / 64) + ceil(b / 1024) - 1
WORD = 139  # bits of a word


def link(s):
    """Returns the number of primes, the products of each part for one prime, and the calls for hashing."""
    n, M, q, words = s['n'], s['M'], s['q'], s['words']
    bits = ceil(log2(q))
    # |<row of G A mod q, s1>|, by Cauchy-Schwarz and the bound on s1
    product = q / 2 * sqrt(n * d) * s['bs']
    other = (5 * q if words else q) + q + s['br']  # G t0, the rounded key and res
    x = 2 ** ceil(log2((product + other) / q + 1))  # x is range-checked to (-x, x)
    # an entry is range-checked to a power of two above its bound
    square = lambda b: 2 ** (2 * ceil(log2(b + 1)))
    norms = max(M * d * square(s['br']), n * d * square(s['bs']) if s['law'] == 'G' else 0)
    primes = ceil(max(log2(2 * (product + other + q * x)), log2(2 * norms)) / PRIME)
    # t0 and the rounded key are reduced by one product each
    wide = 2 if bits > PRIME else 0
    parts = {
        'transforms': (n + M) * transform(d),
        'slot products': n * M * d,
        # q x; four additions for g t0, a third of a product each
        'right-hand side': (1 + wide) * M * d + 4 * words * d // 3,
        # a ternary s1 needs only its range check
        'norms': (M + (n if s['law'] == 'G' else 0)) * d,
    }
    size = ceil(M * d * bits / 8)
    return primes, parts, {'t0': hashing(32 + size), 'rounded key': hashing(size)}


def link_calls(s):
    primes, parts, h = link(s)
    return {k: primes * sum(parts.values()) * p + sum(h.values()) for k, p in PRICE.items()}


if __name__ == '__main__':
    print('the link, in hash calls: with adders, on the product lane')
    for name, s in [(law + ' sets', max((SETS[law, k] for k in (2, 3, 5)), key=lambda s: s['br'])) for law in 'GT'] + [
        ('baseline ' + law, BASE[law]) for law in 'GT'
    ]:
        primes, parts, h = link(s)
        print(
            name,
            '|',
            primes,
            'primes |',
            ' | '.join('%s %.0f, %.0f' % (k, *(primes * v * p for p in PRICE.values())) for k, v in parts.items()),
            '|',
            ' | '.join('hash of %s %d' % x for x in h.items()),
            '| total %.0f, %.0f' % tuple(link_calls(s).values()),
        )
    # E1: w + chi v = tag + k N over the integers, with chi, tag and N public: 52 additions for chi v, 53 for k N, and w
    # < N
    tags = 5 * ((52 + 53) * (WORD + 1) + WORD)
    print(
        'E1: generator %d calls, five tags %.1f calls | E0: %s calls for 2, 4, 8, 16 actions'
        % (ceil(1264 / 512), tags / AND, [hashing(32 + 34 * a) for a in (2, 4, 8, 16)])
    )

    print('\nbytes')
    up = lambda bits: ceil(bits / 8)
    for law in 'GT':
        s = SETS[law, 2]
        print(law, 'export', up((s['M'] + M2) * d * log2(Q)) + 64, '| matrix', up((s['M'] + M2) * s['n'] * d * log2(Q)))
    for (law, k), s in SETS.items():
        print(
            law, k, 'advert', up(d * (6 * log2(s['kw'][0]) + (s['M'] - 6) * log2(s['kp'][0])) + 6 * 138.13) + 158 + 64
        )
    for k in (2, 3, 5):
        b = SETS['G', k]['nl'] * N2 * d * 4 * 2**29 / Q
        print('k', k, 'hash output for the vectors', round(b), 'bytes,', ceil(b / 64), 'calls')
    print('to each partner, with ML-KEM-1024: key 1568, post and share', 1568 + 32 + up(2 * WORD) + 32 + 32)

    print('\nbalance close plus a key and signature, per party, k = 2, 3, 5')
    here = os.path.dirname(os.path.abspath(__file__))
    read = lambda f: open(os.path.join(here, f)).read()
    closes = read('../../commitments/field-challenge-stateless-balance/closes.out')
    balance = [int(re.search(r'set %d, k = %d:.*?(\d+) fixed' % (k, k), closes, re.S).group(1)) for k in (2, 3, 5)]
    ours = [int(x) for x in re.findall(r'^G \d .*read per party (\d+)', read('honest.out'), re.M)]
    base = int(re.search(r'baseline G .*key and proof (\d+)', read('honest.out')).group(1))
    print('balance alone', balance, '| ours', ours)
    for name, b in (('list rejection, set 3', 2881), ('baseline G', base), ('shifted ML-DSA-87', 2592 + 4627)):
        print(name, b, [x + b for x in balance], '| ours saves', [x + b - y for x, y in zip(balance, ours)])
