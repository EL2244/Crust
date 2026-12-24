# One seed, cap and note set at two fee bases: a level released at the small base is tried at the large one.
from attacks import *

for M.BASE in (False, True):
    s = W()
    th = rb()
    a, wa = s.vpay(base=1, k=8, j=8, theta=th)
    b, wb = s.vpay(base=20, k=8, theta=th)
    g = s.pr(b, wb)
    rel = a.fee(), b.fee()
    b.parts[0].j, b.parts[0].wj = 8, a.parts[0].wj
    try:
        s.L.apply(Block([b], g, b.fee()))
        r = 'mined at %d' % b.fee()
    except Reject as e:
        r = 'rejected: %s' % e
    print('base in the ladder start:', M.BASE, '| fees released', rel, '|', r)
