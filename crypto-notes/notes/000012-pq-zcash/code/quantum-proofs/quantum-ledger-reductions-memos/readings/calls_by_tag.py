#!/usr/bin/env python3
# Section S18: Theorem E for set W with the key searched and N = 2^38, when calls of h are counted at one unit each.
# Part (b) is taken without its term for the signature scheme and the KEM. A line gives log2 q at which the bound
# reaches 1/2, 2^-10 and 2^-20, and log2 of its least value, each for the hash bounds R, Y and M; '-' means above the
# target from 2^30 on.
import os, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
import by_tag
from by_tag import P, SETS, lev, level, r1, show, total

W = SETS['W134']

# The grinding tries of the wallet proofs, as calls of h, are capped at 1 + 2^-10 times their mean, or at the option
# tries times it.
plain = by_tag.setload


def setload(S, x, load):
    plain(S, x, load)
    X = by_tag.X
    if X.get('padded'):
        return
    more = P(load['N']) * (load.get('tries', 1 + P(-10)) - 1)
    all_rounds = more * sum(P(b) for b in S['b'])
    for part in X['H']:
        X['H'][part] += (
            all_rounds if load.get('union') or part == 'all' else more * P(S['b'][part]) if type(part) is int else 0
        )
    X['cap'] += all_rounds
    X['padded'] = True


by_tag.setload = setload

ALL = dict(union=1, seek=1)  # every program counts every call of h
# 2^64 further approvals, and their signer
SHA2, SHAKE = dict(A=64, dev='sha2x16'), dict(A=64, dev='shake16')


def line(job):
    name, part, options = job
    load = dict(N=38, **options)
    op = dict(a='K', b='KL')[part]
    return '%s, part (%s): %s | least %s' % (
        name,
        part,
        ' | '.join(' '.join(str(level(W, load, h, 'key', op, s)) for h in 'RYM') for s in (0.5, P(-10), P(-20))),
        ' '.join(str(r1(min(total(W, x, load, h, 'key', op) for x in (20, 30, 38, 46)))) for h in 'RYM'),
    )


if __name__ == '__main__':
    print(
        'log2 Lev on Y at q = 2^63: all calls',
        r1(lev(W, 63, dict(N=38, **ALL), 'Y', '')),
        ', by tag',
        r1(lev(W, 63, dict(N=38), 'Y', '')),
        flush=True,
    )
    show(
        [
            (line, job)
            for job in (
                ('all calls', 'b', ALL),
                ('by tag', 'b', {}),
                ('2^64 approvals, all calls', 'b', dict(ALL, **SHA2)),
                ('2^64 approvals, by tag', 'b', SHA2),
                ('the same, every proof at its limit of nonces', 'b', dict(SHA2, tries=2**11)),
                ('2^64 approvals by SLH-DSA-SHAKE, by tag', 'a', SHAKE),
                ('2^64 approvals by SLH-DSA-SHAKE, by tag', 'b', SHAKE),
                ('the same on one permutation, Lemma S18.2(c)', 'a', dict(SHAKE, wire=1)),
                ('the same on one permutation, Lemma S18.2(c)', 'b', dict(SHAKE, wire=1)),
                ('scans for 2^30 addresses, by tag', 'b', dict(W=30)),
            )
        ]
    )
