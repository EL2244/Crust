#!/usr/bin/env python3
"""Each attack with its rule switched off and on. Prints the wins without and with the rule.
Usage: rules.py [function ...]"""
import sys
from math import log2
from multiprocessing import Pool

import attacks_on_balance as balance
import attacks_on_hiding as hiding
from scheme import Scheme
from sets import SETS

SMALL, GENERAL, ASSETS = ('2', '3', '5'), ('3', '5'), ('2 assets', '5 assets')
# description, attack, switch, forms kept on both sides, sets in turn, runs
TESTS = [
    ('one name for two kernels', hiding.kernels, 'name', [], SMALL, 6),
    ('other noise on one vector', hiding.noise, 'noise', ['stub'], SMALL, 21),
    ('other derivation of the KEM key', hiding.kem_key, 'kem', [], SMALL, 30),
    ('the same, hardened', hiding.kem_key, 'kem', ['harden'], SMALL, 30),
    ('share hashes x, k = 2', hiding.share_x_two, 'share x', ['stub'], SMALL, 21),
    ('share hashes x, k = 3', hiding.share_x_three, 'share x', ['stub'], GENERAL, 20),
    ('share hashes one post', hiding.lock, 'one post', ['stub'], SMALL, 21),
    ('share under the incoming key', hiding.lock, 'incoming key', ['stub'], SMALL, 21),
    ('coins in clear, k = 2', hiding.clear_two, 'clear', ['stub'], SMALL, 21),
    ('coins in clear, k = 3', hiding.clear_three, 'clear', ['stub'], GENERAL, 20),
    ('no padding, equal length on a right guess', hiding.length_right, 'padding', [], SMALL, 12),
    ('no padding, equal length on a wrong guess', hiding.length_wrong, 'padding', [], SMALL, 12),
    ('locked filler', hiding.filler, 'filler', ['stub'], SMALL, 51),
    ('key not checked against its digest', hiding.key_digest, 'key digest', ['stub'], SMALL, 21),
    ('unsorted roster', hiding.order, 'order', ['stub'], GENERAL, 4),
    ('digest outside the post', hiding.digest, 'digest in post', ['stub'], ('8', '16'), 20),
    ('late row without st, assets', hiding.late_assets, 'late', [], ASSETS, 4),
    ('late rows without st, digits', hiding.late_digits, 'late', ['stub'], ('16',), 6),
    ('V outside lab, assets', hiding.balance_outside_label, 'lab V', ['stub'], ('5 assets',), 10),
    ('no rep(r)', hiding.no_remainder, 'rep', [], tuple(SETS), 210),
    ('notes outside msg', hiding.message, 'message', [], SMALL, 3),
    ('roster of 0', balance.nobody, 'k', [], SMALL, 9),
    ('roster of 1', balance.alone, 'k', [], SMALL, 12),
    ('surplus answer', balance.surplus, 'layout', [], GENERAL, 4),
    ('64-bit norms', balance.wrap, 'range', [], SMALL, 6),
    ('empty row list, class 3', balance.empty, 'edge rows', None, ('3',), 2),
    ('empty row list, class 5', balance.empty, 'edge rows', None, ('5',), 2),
    ('advert one row short', balance.short_advert, 'layout', None, ('2', '3'), 2),
    ('sums outside x', balance.sums_after_x, 'x sums', [], SMALL, 3),
    ('rows outside x', balance.row_after_x, 'x rows', None, ('2', '3'), 2),
    ('offsets outside x0', balance.offsets_after_x0, 'x0 offsets', [], SMALL, 3),
    ('cw outside x0', balance.string_after_x0, 'x0 cw', ['projection'], SMALL, 3),
    ('digest not recomputed, ties', balance.trusted_digest, 'digest check', None, ('3',), 2),
    ('no trace check, digits', balance.inflated, 'trace check', [], ('16',), 3),
    ('T outside gamma, digits', balance.inflated, 'mask traces', [], ('16',), 3),
    ('U outside st and gamma, digits', balance.targets_after_gamma, 'trace targets', [], ('16',), 3),
    ('omega outside c, assets', balance.other_fraction, 'product', [], ASSETS, 4),
    ('o outside c, assets', balance.offset_after_c, 'late offset', [], ASSETS, 4),
    ('index outside the tag, assets', balance.other_row, 'tag asset', [], ASSETS, 4),
    ('V outside gamma, assets', balance.balance_after_gamma, 'gamma V', [], ASSETS, 4),
    ('adverts outside gamma, assets', balance.values_after_gamma, 'gamma adverts', [], ('5 assets',), 3),
]


def run(test):
    """An attack with forms None searches once, and tries its result on both sides."""
    name, attack, switch, forms, sets, runs = test
    wins = [0, 0]
    del balance.TRIES[:]
    for r in range(runs):
        s = sets[r % len(sets)]
        if attack is balance.trusted_digest:  # class 3 with the list rows of class 8
            result = attack(Scheme(s, {switch, 'ties at 3'}, dict(list=SETS['8']['types']['list'])), r)
        elif forms is None:
            result = attack(Scheme(s, {switch}), r)
        else:
            result = attack(Scheme(s, {switch, *forms}), r), attack(Scheme(s, forms), r)
        wins = [w + bool(y) for w, y in zip(wins, result)]
    tries = ', log2 hashes ' + ' '.join('%.1f' % log2(x) for x in balance.TRIES) if balance.TRIES else ''
    return '%s: %d / %d of %d%s' % (name, *wins, runs, tries)


if __name__ == '__main__':
    unknown = set(sys.argv[1:]) - {t[1].__name__ for t in TESTS}
    if unknown:
        sys.exit('no such function: ' + ' '.join(sorted(unknown)))
    with Pool() as pool:
        for line in pool.imap(run, [t for t in TESTS if not sys.argv[1:] or t[1].__name__ in sys.argv]):
            print(line, flush=True)
