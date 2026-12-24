"""empty.py OUT TRACE: before each begin of a trace, the same request with M' empty, M' = ff and M' = 00 goes to a clone; the second must change nothing, the others are taken."""
import sys, struct, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + '/..']; from world import *
B = CBack(sys.argv[1], inplace=True); d, k, P, n, bad = open(sys.argv[2], 'rb').read(), 0, {}, 0, 0
while k < len(d):
    e, h = NAMES[d[k]], struct.unpack_from('<I', d, k + 1)[0]; k += 5; x = []
    for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
    if e in NAMES[:5]: P[h] = B.proc(); P[h].start(e, *x[:4]); continue
    if e == 'begin' and x[4]:
        for m in (b'', b'\xff', b'\0'):
            c = P[h].copy(); o = c.call(e, x[0], m); same = all((a == b).all() for a, b in zip(P[h].store, c.store)); n += 1
            bad += (o == (b'', b'') and same) != (m == b'\xff')
    assert P[h].call(e, x[0], x[1]) == (x[4], x[5]), (e, h)
print(n, 'requests,', bad, 'wrong'); sys.exit(bad > 0)
