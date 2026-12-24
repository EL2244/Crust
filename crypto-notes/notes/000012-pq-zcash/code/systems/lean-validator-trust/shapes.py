"""shapes.py OUT [MAX] : rival blocks on one parent, one for each shape of block proof up to MAX sites that a list of this branch's items can take.
FULL=n makes one block of n payments in their place."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain'); os.environ.setdefault('BR', '0:Q:64'); os.environ['REAL'] = 'lans'
from hostile import *
top = int((sys.argv + [2**21])[2]); Js = [int(l.split(',')[0]) for l in open(HERE + '/../../../shared/logged-design/seal_shapes.txt')]
P = lib(1); P.sites([]); calls = [num(open(P.files + '/' + n, 'rb').read(4)) for n in ('pair0', 'full0')]; cost = lambda n, c: n * (c if n < 3 else -(-c // 64) * 64)
want = {}
for lo, hi in zip([0] + Js, Js):      # a groups with an approval proof, b without
    x = [(a, b) for b in range(15) for a in {0, 1, 2, max(hi - cost(b, calls[1]), 0) // cost(3, calls[0]) * 3, (hi - cost(b, calls[1])) // (cost(3, calls[0]) // 3)} if a >= 0 and lo < cost(a, calls[0]) + cost(b, calls[1]) <= hi]
    if x and hi <= top: want[hi] = x[0]
if ev('FULL'): want = {0: (ev('FULL'), 0)}
n = max(a for a, _ in want.values()); D_ = [Device(rb(32)) for _ in range(8)]; H = [Host(d, 4) for d in D_]; W = Twin(); out = open(sys.argv[1], 'wb'); out.write(json.dumps(dict(NET, pid=PID.hex(), pre=[])).encode() + b'\n')
def put(b): out.write(le(len(b), 4) + b + b'\0')
for i in range(0, n + 8, 1000): put(W.mine(mint=[H[j % 8].addr(G('m', j), 12) + (10**8,) for j in range(i, min(i + 1000, n + 8))]))
for _ in range(MD + BACK): put(W.mine())
N = [h.notes(W.F) for h in H]; ring = H[0].pay(W.F, [], rb(32), ins=[N[0].pop()], n=32)[0]
R = list(map(rrel, pmap(lambda i: H[i % 8].pay(W.F, [(D_[0].addr(0, 1), 9, b'')], G('fr', i), ins=[N[i % 8][i // 8]])[0].wire(), range(n))))
for J_, (a, b) in want.items():
    o = join(R[:a] + [ring] * (b > 0)); full = o.tops[a + 2:a + 2 + b]; rest = [t for t in o.tops[a:] if t not in full]
    raw = forge(W.F, [Obj(o.fs, T, o.x) for T in (o.tops[:a] + full, rest) if T]); assert not tr(W, raw); put(raw); out.flush()
print('shapes', len(want), 'of', len(Js), 'largest list', n)
