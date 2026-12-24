# Quantum cells with 32-bit symbols: more points, one more tree level. K = supply, KL = with theft and freezing.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_bound import *

b = [19] * 6 + [20]
SS = (
    ('W', W),
    ('2^17 points, b_1 19, t 37', mk(EA, [19] + B7[1:], 37, 59, 60, 133, l=2**17, lb=12)),
    ('110,592 points, t 41', mk(EA, b, 41, 59, 60, 133, l=110592, lb=12)),
    ('110,592 points, t 59', mk(EA, b, 59, 59, 60, 133, l=110592, lb=12)),
    ('2^17 points, cm 61, t 37', mk(EA, b, 37, 59, 61, 133, l=2**17, lb=12)),
    ('2^17 points, cm 61, t 59', mk(EA, b, 59, 59, 61, 133, l=2**17, lb=12)),
    # a chain that has also admitted a type that grinds 18 bits
    ('110,592 points, b 18, t 41', mk(EA, B7, 41, 59, 60, 133, l=110592, lb=12)),
    ('2^17 points, cm 61, b 18, t 59', mk(EA, B7, 59, 59, 61, 133, l=2**17, lb=12)),
)
XL['s26.6'] = (38, 8, 26 + lg(1.5), 70)
if __name__ == '__main__':
    show(
        [(cells, n, S, o, 'caps', 'RMD') for o in ('K', 'KL') for n, S in SS]
        + [(cells, n, S, 'KL', ld, 'RMD') for ld in ('u64', 's28') for n, S in SS]
        + [(cells, *SS[5], 'KL', 's26.6', 'R', ('key', 'read'), CH[:3])]
        + [(layers, n, S, 'KL') for n, S in SS]
    )
