#!/usr/bin/env python3
"""Prices of our main LWE instances under the lattice attacks of the lattice estimator, beside the primal block size.

lattice_size.py counts the primal attack alone. The estimator's prices, with the dual and hybrid attacks, are stored in
lattice_prices.json, which lattice_prices_estimator.py writes with the settings of note 000001 (code/calc/margins).
'Rough' is one sieve call at 0.292 bits per unit of block size, and
'gates' is the estimator's default count of classical gates. As in that note, the rough price also admits the primal
and dual formulas of the round-3 specifications; the primal one gives the first two columns. Each price is the least over the attacks, in bits, and
the last two columns subtract the price of ML-DSA-65's instance in the same model.
An instance with many samples is given eight for each unknown, since lattice attacks use no more."""

import json
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(
    0, os.environ.get('MARGINS') or os.path.join(HERE, '../../../000001-threshold-ml-dsa/code/calc/margins')
)
import _coresvp
import _model

U = lambda eta: {'type': 'uniform', 'eta': eta}
B = lambda eta: {'type': 'cbd', 'eta': eta}
G = lambda sigma: {'type': 'gaussian', 'sigma': sigma}
T = {'type': 'ternary', 'p_nonzero': 2 / 3}

# name, degree, rank of the secret, ring samples, modulus, secret, error
SETS = (
    ('ML-DSA-65', 256, 5, 6, 8380417, U(4), U(4)),
    ('ML-DSA-87, and D87', 256, 7, 8, 8380417, U(2), U(2)),
    ('ML-KEM-768', 256, 3, 4, 3329, B(2), B(2)),
    ('ML-KEM-1024', 256, 4, 5, 3329, B(2), B(2)),
    ('list rejection, set 3', 128, 9, 7, 105269, B(2), B(2)),
    ('list rejection, set 4', 128, 9, 7, 154501, B(2), B(2)),
    ('list rejection, set 6', 256, 5, 4, 455053, B(2), B(2)),
    ('shift after signing, set I', 128, 9, 7, 319733, B(2), B(2)),
    ('shift after signing, set II', 128, 9, 8, 288733, B(2), B(2)),
    ('diversified KEM, category-256 set', 256, 4, 32, 2**32, G(4), G(2**17.503)),
    ('L34, key side', 256, 3, 24, 65537, G(23), G(23)),
    ('L34, sender side', 256, 4, 4, 65537, B(2), B(2)),
    ('L35, sender side', 256, 5, 4, 65537, B(3), B(3)),
    ('L24, key side', 256, 2, 16, 65537, G(29), G(29)),
    ('L24, sender side', 256, 4, 3, 65537, B(2), B(2)),
    ('L24a, key side', 256, 2, 16, 32257, G(19), G(19)),
    ('L24a, sender side', 256, 4, 3, 32257, B(1), B(1)),
    ('ticket KEM, tickets for N = 64', 64, 22, 24, 2**21, B(1), B(1)),
    ('broadcast key shift, ternary keys', 1, 2672, 2442, 2**43, T, T),
    ('additive multisignature, 2^10 atoms', 256, 6, 48, 4198429, T, T),
    ('additive multisignature, 2^20 atoms', 256, 11, 88, 4398050705453, T, T),
    ('additive multisignature, 194 * 2^10 atoms', 256, 10, 80, 157857619981, T, T),
    ('authority with balance, Gaussian keys', 128, 13, 104, 387420277, G(3.19), G(3.19)),
    ('authority with balance, ternary keys', 128, 14, 112, 387420277, T, G(3.19)),
    ('authority with balance, roster rows', 128, 8, 64, 387420277, G(128), G(128)),
)


def least(prices):
    return min((v['bits'], a) for a, v in prices.items() if isinstance(v, dict))


def instance(s):
    name, n, l, k, q, secret, error = s
    return {'kind': 'MLWE', 'n': n, 'l': l, 'k': k, 'q': q, 'secret': secret, 'error': error}


def row(s, stored):
    inst = instance(s)
    dim, _, lq, sb, eb = _model.as_lwe(inst)
    formulas = _coresvp.lwe(dim, lq, _model.widths(sb, eb), 'classical')
    runs = stored[_model.estimator_key(inst)]  # the key depends on the priced values alone
    assert not any(isinstance(v, str) for run in runs.values() for v in run.values())  # each attack gave a result
    return (
        s[0],
        formulas['primal']['beta'],
        formulas['primal']['bits'],
        least({**formulas, **runs['rough']}),
        least(runs['default']),
    )


if __name__ == '__main__':
    with open(os.path.join(HERE, 'lattice_prices.json')) as f:
        stored = json.load(f)
    rows = [row(s, stored) for s in SETS]
    print('%-42s %5s %7s  %-24s %-24s %s' % ('instance', 'block', 'primal', 'rough', 'gates', 'over ML-DSA-65'))
    for name, b, primal, rough, gates in rows:
        print(
            '%-42s %5d %7.1f  %5.1f %-18s %5.1f %-18s %+.1f %+.1f'
            % (name, b, primal, *rough, *gates, rough[0] - rows[0][3][0], gates[0] - rows[0][4][0])
        )
