#!/usr/bin/env python3
"""The table of S10: lg T at which each bound reaches 1/2 and 2^-20, for ideal and for bridged oracles.

Collision costs: 'full' is the generic cost of each width. 'capped' takes 2^240, that of the 60-byte digests, for all wide
hashes. '2^228' takes the generic cost of 57 bytes, the width of note commitments in flat-ledger-theorems."""

from merging_bound import flat, run

COST = {'2^228': dict(Wb=57, om=57, sig=57, ap=57), 'capped': dict(Wb=60, om=60), 'full': dict()}
CAP = {'2^228': 228, 'capped': 240, 'full': 999}
ORACLES = {1: 'ideal', 4: 'bridged'}
ROWS = (
    ('first stage, supply, Theorem M', dict(nonode=1, ap=0)),
    ('first stage, theft', dict(nonode=1)),
    ('first stage, privacy', dict(nonode=1, xb=1)),
    ('first stage, late victim, 2^30 keys', dict(nonode=1, goal=30)),
    ('second stage, supply and theft', dict()),
    ('second stage, privacy', dict(xb=1)),
    ('second stage, late victim, 2^30 keys', dict(goal=30)),
)
if __name__ == '__main__':
    for ct, o in ORACLES.items():
        for c, cap in CAP.items():
            print('%-58s %s; %s' % ('%s, %s: first stage, supply, Lemma S9.2' % (o, c), *flat(60, 62, ct, 0, cap)))
            print('%-58s %s; %s' % ('%s, %s: flat design, set A, supply' % (o, c), *flat(59, 61, ct, 0, cap, cg=1)))
        # the parameters of flat-ledger-theorems, with the errors in S1 of flat-ledger-theorems-details
        print(
            '%-58s %s; %s'
            % (
                '%s: flat design, six rounds, 52-byte digests' % o,
                *flat(
                    52,
                    57,
                    ct,
                    0,
                    cg=1,
                    eps=116,
                    nm=126.5,
                    e=(96.0, 119.7, 120.7, 118.7, 117.3, 93.86),
                    b=(19, 18, 18, 18, 18, 20),
                    kap=1,
                ),
            ),
            flush=True,
        )
    run(
        [
            ('%s, %s: %s' % (o, c, s), {**COST[c], **k, 'ct': ct})
            for ct, o in ORACLES.items()
            for c in COST
            for s, k in ROWS
        ]
    )
