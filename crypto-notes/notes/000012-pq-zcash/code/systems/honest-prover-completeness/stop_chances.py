#!/usr/bin/env python3
"""Probabilities that honest provers stop, with hashes modeled as random functions.

Every probability is held as its base-2 logarithm, and printed rounded up to a tenth.
"""

from math import ceil, e, log, log1p, log2

import wallet_budget

Q, Q3, K = -128, -192, -64  # 1/q, 1/q' and the share of the subfield K in the field of size q
NU = -208


def total(*terms):
    top = max(terms)
    # a term too small for a float still counts
    return top + log2(sum(2.0 ** (t - top) for t in terms)) + 1e-9


def dry(g, cap):
    """A line with g grinding bits and cap nonces has no winner."""
    return cap * log1p(-(2.0**-g)) / log(2)


def no_pair(bits, calls):
    """No two of calls values of bits bits agree."""
    return -calls * (calls - 1) / 2 ** (bits + 1) * log2(e)


def salted(alpha):
    """Theorem 2(c)."""
    return 1 + total(alpha, -80)


def show(name, x):
    print(f'  {name}: 2^{ceil(10 * x) / 10:.1f}')


EXP = log2(e)
barred = {  # Theorem 1
    'history proof': log2(26) + Q3,
    'recursive step': total(K, 9 + Q3),
    'wallet proof': total(K, log2(24) + Q),
    'seal': log2(61) + Q,
    'batch proof': log2(84 + 24 * 128) + Q,
}
dependent = log2(12 * (2 + 8 + 212)) + Q3  # 12 layers
trials = 2000 * log2(1 - 0.284)  # Lemma B
lines = [8] * 16 + [19, 16, 17]  # grinding bits of the history proof at 16,384 rows
fast = total(barred['history proof'], dependent, log2(12) + trials)
capped = total(fast, *(dry(g, 64 * 2**g) for g in lines))
alpha = {
    'history, basic': barred['history proof'],
    'history, fast': fast,
    'history, capped or salted': capped,
    # Proposition 7(b) of the hiding of steps
    'hiding step': total(log2(81 + 44) + Q3, K, 1 - 256 * EXP),
    'wide step or wrap, before the first nonce': 9 + Q3,
    'wide step or wrap, after it': total(K, 9 + Q3, 1 - 256 * EXP),
    'wallet proof, bounded-depth variant': max(
        log2(wallet_budget.search_by_search(*wallet_budget.read(n))) for n in 'VS'
    ),
    # Lemma 6 of the hiding of masked proofs
    'wallet proof, tower': total(-63.9 - 102, log2(80) - 369),
    # Proposition 6 of the seal, with the cap as its script gives it
    'seal': total(-87.3, -62.3, -67.3, -32.47),
    'batch proof': total(log2(48) + K, barred['batch proof'], log2(703) + dry(20, 2**27)),
    # Proposition 9(b), (c) of the hiding of masked proofs
    'top proof': total(log2(410) - 96, log2(516) - 256 * EXP),
}
relay = log2(5 * 8) + K
ticket, seal_ticket = no_pair(27, 3 * 2**14), no_pair(37, 3 * 2**19)

if __name__ == '__main__':
    print('Section 3: barred challenges')
    for name, x in barred.items():
        show(name, x)
    print('Section 3: one attempt')
    for name, x in alpha.items():
        show(name, x)
    show('the first trial basis fails in one of 12 layers', log2(12) - 24)
    show('a line with a cap of 64 2^g is dry', -64 * EXP)
    show('a batch search with a cap of 2^(g+7) fails', log2(703) + dry(20, 2**27))
    show('relay rule', relay)
    show('no ticket for a wallet proof', ticket)
    show('no ticket for a seal', seal_ticket)

    print('Section 4: searches, in hash calls')
    trial = log2(844 + 8 * 2**8 + 200)
    print(f'  capped history prover: 2^{trial:.1f} a trial, 2^{trial - 3 - dry(8, 64 * 2 ** 8):.1f} in all')
    print(f'  unsalted batch prover: 2^{24 - alpha["batch proof"]:.1f}')
    # a quantum search makes 1/sqrt(a) runs; against the history prover, each line is charged its cap
    full = log2(844 + 8 * 64 * 2**8 + 200)
    print(f'  capped history prover, quantum: at most 2^{full - (3 + dry(8, 64 * 2 ** 8)) / 2:.1f}')
    print(f'  unsalted batch prover, quantum: 2^{24 - alpha["batch proof"] / 2:.1f}')
    print(f'  Theorem 2(c): exp(-2^40/3) 2^(2^35) = 2^-(2^{log2(2 ** 40 / 3 * EXP - 2 ** 35):.2f})')

    print('Section 7: Statement 1')
    show('basic prover, per query', total(1 + Q3, NU))
    show('fast prover, per query', total(log2(3 * 212) + Q3, NU))
    show('a dry line at g = 20, cap 2^31', dry(20, 2**31))
    show('any of 2^746 lines', 746 + dry(20, 2**31))
    show('all trial bases fail for some triple', 3 * 192 + trials)
    show('salted prover, three tries, 2^40 groups', 40 + 3 * capped)
    print(f'  847 u epsilon at epsilon = c/2^128, per query: 2^{log2(847) + 40 - 128:.2f}')

    print('Section 7: Statement 2, plain schedule')
    step, wallet = salted(alpha['hiding step']), salted(alpha['wallet proof, bounded-depth variant'])
    seal, batch, top = salted(alpha['seal']), salted(alpha['batch proof']), salted(alpha['top proof'])
    tower = salted(total(alpha['wallet proof, tower'], relay))
    show('hiding steps, 8 tries', 48 + 8 * step)
    show('wide steps and wraps, per query', total(8 + Q3, NU))
    show('wallet proofs, 3 tries', 41 + 3 * wallet)
    show('their tickets, per try', 1 + ticket)
    show('seals, 4 tries', 31 + 4 * seal)
    show('their tickets, per try', 1 + seal_ticket)
    show('tower wallet proofs, relay rule untested', 41 + tower)
    show('batch proofs, per query', total(-12 + K, NU))
    show('batch proofs, at 2^61 honest queries', 61 + total(-12 + K, NU))
    show('top proofs, 1 try', 31 + top)

    print('Section 7: Statement 2, under U2 to U4')
    history = 40 + 3 * salted(capped)
    rows = {
        'recursive': {'steps, 3 tries': 48 + 3 * step},
        'bounded-depth': {
            'wallet proofs, 7 tries for each of 16 tickets': 45
            + 7 * salted(total(alpha['wallet proof, bounded-depth variant'], relay)),
            'their tickets, 16 tries': 41 + 16 * (1 + ticket),
            'seals, 6 tries': 31 + 6 * seal,
            'seal tickets, 16 tries': 31 + 16 * (1 + seal_ticket),
        },
        'tower': {
            'wallet proofs, 3 tries': 41 + 3 * tower,
            'batch proofs, 3 tries': 37 + 3 * batch,
            'top proofs, 3 tries': 31 + 3 * top,
        },
    }
    show('history proofs, 3 tries', history)
    show('steps without masks, 7 salted tries', 48 + 7 * salted(alpha['wide step or wrap, after it']))
    for design, terms in rows.items():
        for name, x in terms.items():
            show(f'{design}: {name}', x)
        show(f'{design}: total', total(history, *terms.values()))
