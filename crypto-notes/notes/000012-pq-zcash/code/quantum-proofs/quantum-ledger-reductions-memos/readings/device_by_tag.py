#!/usr/bin/env python3
# Section S18, for the device of Section S11: the bound on inflation, double spends and altered payments, plus the term
# of Theorem S11.2, on the middle set with 59-byte digests and 60-byte commitments. There are 2^38 transactions, 2^40
# accounts and 2^64 slots for approvals, each padded to 2^(b+11) tries a round. There are two approval proofs: a larger
# one, and the flat ledger's own with masked leaves.
# A line 'at' gives log2 q at which the sum reaches the target, for the hash bounds R, Y and M; '-' means above it from
# 2^30 on.
import os, sys
from math import floor, log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from by_tag import P, SETS, opt, show, total

LEDGER = dict(SETS['middle'], d=472, om=480)
# opened columns, and the grinding bits of the two rounds
PROOFS = ((152, (16, 14)), (144, (6, 8)))


def approval(opened, bits):
    "The proof's parameters, and the load that its approvals make"
    columns = 16 * opened
    degree = 256 + opened
    agree = max((columns + degree + 1) // 2, degree + 768)
    proof = dict(
        ep=[(columns + 5) * P(-128), ((agree - 1) / columns) ** opened],
        b=list(bits),
        l=columns,
        t=opened,
        io=0,
        lb=6,
        kap=130,
        d=472,
        om=456,
        nm=254,
        gw=256,
        dev=1,
    )
    tries = 2**11 * sum(P(b) for b in bits)
    # pa: calls and blocks of one approval proof
    return proof, dict(N=38, A=64, dev='s16', tm=2**11, pa=(3 * columns + tries, 6 * columns + tries))


def body(opened, salt):
    "Bytes of the body: key, rk and nonces, the two messages, and each opened column with its salt and path"
    return 104 + 16 * (1280 + 2 * opened) + opened * (salt + 380 + 256)


def reach(proof, load, h, target):
    bound = (
        lambda x: total(LEDGER, x, load, h, 'key', 'K')
        + (sqrt(opt(proof, x, load, h, 'dev', 'K')[0]) + P(x + 20 - 127)) ** 2
    )
    hi = 64.0
    while hi > 30 and bound(hi) > target:
        hi -= 2
    if hi <= 30:
        return '-'
    lo, hi = hi, hi + 2
    for _ in range(6):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if bound(mid) > target else (mid, hi)
    return floor(10 * lo) / 10


def line(job):
    opened, bits, target = job
    proof, load = approval(opened, bits)
    if target is None:
        error = max(e * P(-b) for e, b in zip(proof['ep'], bits))
        sizes = (body(opened, 32), body(opened, 128), sum(2**b for b in bits))
        head = '%d of %d columns, grinding bits %d and %d: ' % (opened, proof['l'], *bits)
        return head + 'round error 2^%.1f, body %d bytes with salts and %d with masks, mean tries %d' % (
            log2(error),
            *sizes,
        )
    return 'at 2^%d: %s' % (target, ' '.join(str(reach(proof, load, h, P(target))) for h in 'RYM'))


if __name__ == '__main__':
    show([(line, (opened, bits, target)) for opened, bits in PROOFS for target in (None, -1, -10)])
