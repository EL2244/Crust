# Reused and split tolls under the record rule, then with the height and with the sum deleted.
import os

os.environ['RECORD'] = '1'
from attacks import *
import model as M


def two(s, b2):
    a = s.one([s.an[0]], [Out(s.a, 1000)], base=2)
    b = s.one([s.an[1]], [Out(s.a, 1000)], base=b2)
    o = Out(s.a, 0)
    cm = o.cm()
    sa = s.pr(*a)
    sb = s.pr(*b)
    st, tr = merge(sa + sb, (cm, 50))
    return a[0], b[0], cm, st, tr, sa, sb


def fin(s, cm):
    n = [x for x in notes(s.L) if CO[x.calc()[0]][0] == cm]
    got = 0
    for x in n:
        try:
            s.run(*s.one([x], [Out(s.a, x.amt)], base=0))
            got += x.amt
        except Reject:
            pass
    return 'records %s, spendable %d' % ([x.amt for x in n], got)


for off in ([], ['adj.ht'], ['toll.sum']):
    for b2 in (2, 3):
        M.OFF.clear()
        M.OFF.update(off)
        s = W()
        a, b, cm, st, tr, sa, sb = two(s, b2)
        try:
            s.L.apply(Block([a], [(st, prune(tr, {sa[0][1][1]}))]))
            s.L.apply(Block([b], [(st, prune(tr, {sb[0][1][1]}))]))
            r1 = fin(s, cm)
        except Reject as e:
            r1 = 'block rejected: %s' % e
        s = W()
        a, b, cm, st, tr, sa, sb = two(s, b2)
        e = ('join', ('trim', ('use', st), tr, [0], 0), ('trim', ('use', st), tr, [0], 1))
        st2 = aggregate(e, 2)
        try:
            s.L.apply(Block([a, b], [(st2, ('N', tr[:3] + (tr[3][1],), tr[:3] + (tr[3][2],)))]))
            r2 = fin(s, cm)
        except Reject as e:
            r2 = 'block rejected: %s' % e
        print('deleted', off, 'bases 2,%d' % b2, '| reuse in two blocks:', r1, '| split:', r2)
M.OFF.clear()
