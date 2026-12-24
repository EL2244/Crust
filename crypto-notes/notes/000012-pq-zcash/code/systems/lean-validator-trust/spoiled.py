"""spoiled.py OUT : blocks whose proof commits, in one of its trees, to a table that differs in one bit from the table of its messages. The Merkle paths are
right, so that only the algebraic tests on the opened columns can refuse it. LD names libraries whose block prover reads SPOIL (tree, byte); run.sh makes them."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain'); os.environ.update(BR='0:Q:64', REAL='lans')
from hostile import *
trees = {int(w[0]): int(w[3]) for w in (l.split(',') for l in open(HERE + '/../../../shared/logged-design/seal_shapes.txt'))}
A = Host(Device(rb(32)), 4); W = Twin(); out = open(sys.argv[1], 'wb'); out.write(json.dumps(dict(NET, pid=PID.hex(), pre=[])).encode() + b'\n'); n = collections.Counter()
def put(b, v=''): out.write(le(len(b), 4) + b + le(len(v), 1) + v.encode())
sizes = 1, 3, 4, 16, 270; put(W.mine(mint=[A.addr(G('m', j), 12) + (10**8,) for j in range(max(sizes))])); [put(W.mine()) for _ in range(MD + BACK)]; N = A.notes(W.F)
R = list(map(rrel, pmap(lambda i: A.pay(W.F, [], G('fr', i), ins=[N[i]])[0].wire(), range(max(sizes)))))
for k in sizes:
    o = join(R[:k]); I, _ = items(o.P, [o.tops], (), o.ct(W.F)); t = trees[min(J_ for J_ in trees if J_ >= o.P.sites(I[0]))]
    for j, b in [(0, 0)] + [(x, b) for x in range(1, t + 1) for b in rnd.sample(range(64), 4)]:
        os.environ['SPOIL'] = '%d %d' % (j, b); raw = forge(W.F, [o]); v = tr(W, raw); put(raw, v); n['tree %d of %d' % (j, t) if j else 'unspoiled', v or 'taken'] += 1
for k, v in sorted(n.items()): print(*k, v)
