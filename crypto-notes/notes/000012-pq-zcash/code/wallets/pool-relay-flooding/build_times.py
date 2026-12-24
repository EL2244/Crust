# build_times.py Q|M : seconds to build parts of a template with real proofs, on THR threads, at capacity 256 (the least of five runs).
# Q: a block proof on n unmerged groups. M: merging n groups into one tree, a block proof on that tree, and block proofs on mixed lists.
import os, sys
sys.path.insert(1, os.path.dirname(os.path.abspath(__file__)) + '/../../systems/logged-design/chain')
stage = sys.argv.pop(1); os.environ.update(REAL='lans', BR='0:%s:256' % stage)
from blocks import *

MOST = 1330                       # groups in a full template of default payments
N = fund(2 * MOST + 32); A = [d.addr(0, 5) for d in D_]
pay = lambda i: H[i % 8].pay(W.F, [(A[(i + 1) % 8], 1000 + i, b'x')], fr(i), first=i & 8, ins=N[i % 8][i // 8 * 2:i // 8 * 2 + 2])[0].wire()
R = list(map(rrel, pmap(lambda i: cached(('pool', i), lambda: pay(i)), range(MOST))))

def seconds(f):                   # the least time of five runs, and the last result
    t = []
    for _ in range(5): a = time.time(); r = f(); t.append(time.time() - a)
    return min(t), r
def proved(o):                    # time of a block proof on the list o, which must then be valid
    t, raw = seconds(lambda: mine(W.F, [o])); W.P.add(raw); W.P.undo(); return t

say('threads', pf.THR, 'processor', [l.split(':')[1].strip() for l in open('/proc/cpuinfo') if 'model name' in l][0])
mine(W.F, [join(R[:1]) if P.Q else join([merge(W.F, join(R[:8]))] + R[8:9])])      # loads the circuits
if P.Q:
    for n in 1, 2, 4, 5, 8, 16, 32, 64, 128, 256, 400, 512, 665, 800, 1008:
        say('unmerged', pf.THR, n, '%.2f' % proved(join(R[:n])))
else:
    for n in 2, 4, 5, 16, 32, 64, 128, 176, 256, 512, 665, 1000, MOST:
        t, o = seconds(lambda: merge(W.F, join(R[:n])))
        say('merge', pf.THR, n, '%.2f' % t); say('merged', pf.THR, n, '%.2f' % proved(o))
    for trees, size, more in (4, 80, 10), (8, 160, 48), (16, 80, 48):
        T = [merge(W.F, join(R[i * size:(i + 1) * size])) for i in range(trees)]
        say('mixed', pf.THR, trees, size, more, '%.2f' % proved(join(T + R[trees * size:][:more])))
        say('join', pf.THR, trees, size, '%.2f' % seconds(lambda: merge(W.F, join(T)))[0])
