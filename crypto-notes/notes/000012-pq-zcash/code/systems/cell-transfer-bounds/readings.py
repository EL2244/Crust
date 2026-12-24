"""Other readings of the figures in Sections 3 to 5 of cell-transfer-bounds.md.

The bounds are those of bits.py, and all budgets are base-2 logarithms there.
"""

import io
from contextlib import redirect_stdout
from math import log2
from pathlib import Path
from runpy import run_path

with redirect_stdout(io.StringIO()):
    B = run_path(str(Path(__file__).with_name('bits.py')))
G = B['terms'].__globals__  # the names that the functions of bits.py read
P1, ANY, KEYS, EVENTS = B['P1'], B['ANY'], B['KEYS'], B['EVENTS']
bound, bits, row, kap, terms = (B[x] for x in ('bound', 'bits', 'row', 'kap', 'terms'))


def allowance(L, n):
    return 2.0 ** (P1['honest'] + P1['cells']) + n * (2.0 ** P1['tx_cell'] + L * 2.0 ** P1['tx_merge'])


print('log2 of the classical allowance T_c*')
for L in (12, 0):
    for n in (40, 11, 0):
        print(f'  L = {L}, n = 2^{n}: {log2(allowance(L, 2.0**n)):.1f}')

print('\nOne-wayness granted at time/2^128, L = 12: log2 of the bound at T = 0; classical bits')
generic = G['one_way']
for label, loss in (('for one key, Lemma O(i)', KEYS), ('for all keys at once', 1)):
    G['one_way'] = lambda T, D, Tc, P: loss * (4 * T + 2 * Tc + 2.0 ** P['inverter']) / 2.0**128
    for name in ('authority', 'burn'):
        f = bound(name)
        print(f'  {label}, {name}: {log2(f(0, None)):.1f}; {bits(f, None):.1f}')
G['one_way'] = generic

print(
    '\nMining, 2^83 calls' + ''.join(f'{x:>11}' for x in (' ' * 26 + '  classical', 'quantum', 'D = 2^40', 'D = 2^62'))
)
core = dict(P1, core=log2(2.0**80 + 2.0**83))
honest = dict(P1, honest=log2(2.0**28 + 2.0**43))
for label, P in (('in R', core), ('as honest work', honest)):
    for L in (12, 0):
        for name in EVENTS:
            if (L, name) != (0, 'recorded twice'):
                row(f'  {label}, L = {L}, {name}', bound(name, L, P=P))
for name in ('FOLD', 'COL', 'Forge'):
    row(f'  in R, {name}', bound(name, P=core))


def associative(name, c, L=12):
    """Theorem 5 of tower-quantum-theorem, class AM: step j has budget ((1 + c)^j T, D + 3j)."""
    n, used = {
        'supply': (2.0**40, 'FOLD COL'),
        'recorded twice': (1, 'FOLD COL'),
        'authority': (2**11, 'FOLD COL Forge'),
        'burn': (2.0**40, 'FOLD COL Forge'),
    }[name]
    eps, p, Tc = 2.0 ** -P1['eps'], 2.0 ** -P1['proof'], allowance(L, n)

    def f(T, D):
        K = sum(
            kap(
                (1 + c) ** j * T,
                D + 3 * j,
                Tc,
                eps,
                p,
                13 * 2 ** P1['pos_cell' if j == L else 'pos_merge'] + 12 * 2**10,
            )
            for j in range(L + 1)
        )
        t = terms((1 + c) ** (L + 1) * T, D + 2 * L + 2, L, n, P1)
        return K + sum(t[x] for x in used.split())

    return f


print('\nAssociative memory, 2^15 gates a call, L = 12, any depth')
for gates in (0, 5186, 5186 + 7 * 256):  # none; answers of 256 bits; of 512 bits
    for name in EVENTS:
        row(f'  {gates} more gates a call, {name}', associative(name, gates / 2**15), columns=(ANY,))

print('\nlog2 of the quantum bound, L = 12, at T = 2^68')
for name in EVENTS:
    print(f'  {name}: {log2(bound(name)(2.0**68, ANY)):.1f}')
