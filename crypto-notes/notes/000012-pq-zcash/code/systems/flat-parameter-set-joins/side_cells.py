# The quantum bound under heavier loads and at small probabilities, with 60-byte commitments. K is clause (a) of Theorem
# E and KL clause (b).
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_bound import *

both = ('key', 'read')
U = lambda d, **w: mk(EA, B7, 59, d, 60, 133, **w)
R = [('W', W, 'K'), ('W', W, 'KL'), ('A', A, 'K'), ('A', A, 'KL')]
K = [('U 40 B keyed', U(40, nf=341), 'YM'), ('U 40 B wide', U(40), 'YM'), ('U 41 B wide', U(41), 'YM')]
if __name__ == '__main__':
    show(
        [(cells, *r, 'caps', 'RD', both, CH[:3]) for r in R]
        + [(cells, *r, ld, 'R', both, CH[:1]) for ld in ('s28', 'u512') for r in R]
        + [(cells, *r, ld, 'YM', both, (s,)) for ld, s in (('u64', CH[2]), ('caps', CH[3])) for r in R]
        + [(cells, n, S, 'K', ld, rd, ('key',), (s,)) for n, S, rd in K for ld, s in (('u64', CH[2]), ('caps', CH[3]))]
        + [(cells, 'U 41 B wide', U(41), 'K', 'caps', 'RD', ('key',), CH[:3])]
    )
