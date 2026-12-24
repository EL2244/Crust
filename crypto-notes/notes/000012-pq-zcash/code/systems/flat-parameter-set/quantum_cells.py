# Quantum bounds: log2 of the queries at which a bound reaches 1/2, 2^-10 and 2^-20, and log2 of its least value
# ("floor").
# K is clause (a) of Theorem E (supply integrity) and KL clause (b) (with theft and freezing, less the signer's term).
# R, Y, M, D name the hash bounds R, Y, M, M_2, one column each. caps: the loads of Section S3 of
# quantum-ledger-reductions-segments. cm: bytes of a note commitment. key, read: the reduction searches for ke, or reads
# it.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_bound import *

c = CH[:3]
both = ('key', 'read')
U = lambda d, om, **w: mk(EA, B7, 59, d, om, 133, **w)
if __name__ == '__main__':
    show(
        [
            (cells, n, S, o, 'caps', 'RYMD', both, c)
            for n, S in (('W', W), ('A cm 61', dict(A, om=488)), ('A cm 60', A))
            for o in ('K', 'KL')
        ]
        + [(cells, 'W names 255, cm 61', dict(W, nm=255, om=488), 'KL', 'caps', 'M', both, c)]
        + [
            (cells, 'U 40 B cm %d%s' % (om, ' keyed' * (nf > 0)), U(40, om, nf=nf), o, 'caps', 'YM', ('key',), c)
            for om in (61, 60)
            for nf in (0, 341)
            for o in ('K', 'KL')
        ]
        + [
            (cells, 'U 40 B cm 61', U(40, 61), 'K', 'caps', 'RD', ('key',), c),
            (cells, 'U 36 B cm 61', U(36, 61), 'K', 'caps', 'YM', ('key',), c),
        ]
    )
