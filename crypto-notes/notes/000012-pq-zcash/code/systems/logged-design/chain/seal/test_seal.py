"""test_seal.py Q|M [flips]: whole block proofs on real payments (run in chain/). Honest lists of every sort must verify. A flipped bit of the proof,
another list, a false item or a non-null pay field must be refused."""
import os, sys, random
stage = sys.argv[1]; flips = int(sys.argv[2]) if len(sys.argv) > 2 else 300
os.environ.update(REAL='lans', BR='0:%s:64+256' % stage, T0=str(16 * 63 + 4), LIVE='3', SUB=str(1 << 45)); sys.path.insert(0, os.getcwd())
from parties import *
rnd = random.Random(1); W = Twin(); a, b = Device(b'a' * 32), Device(b'b' * 32); A = Host(a, 4); fr = lambda i: G('fr', i); P = lib(1); used = [0]
W.mine(mint=[A.addr(fr(99 + i), 12) + (10**7,) for i in range(80)]); W.mine(n=MD + 1); N = A.notes(W.F)
def pay(n=2): i = used[0]; used[0] += n; return A.pay(W.F, [(b.addr(0, 1), 5, b'')] * (n - 1), fr(i), ins=N[i:i + n])[0]
early = [pay() for _ in range(4)] + [pay(10)]      # ten inputs: five groups, three of them without an approval proof
while ix(W.F.t - 1) <= 64: W.mine()
late = [pay() for _ in range(3)] + [pay(6)]
lists = {'one': early[:1], 'two': early[:2], 'three': early[:3], 'ring of five': early[4:], 'four and the ring': early, 'later capacity': late, 'both capacities': early + late}
lists = {k: join(v) for k, v in lists.items()}
if stage == 'M':
    m = merge(W.F, join(early + late)); lists.update({'four-slot top': m, 'one-slot top': merge(W.F, m, ty=3), 'tops of one level': merge(W.F, join(early + late), levels=1),
        'top and full items': join([merge(W.F, join(early))] + late), 'cut top': m.cut(lambda f: f.wid == early[1].f.wid)})
flip = lambda s, i: s[:i // 8] + bytes([s[i // 8] ^ 1 << i % 8]) + s[i // 8 + 1:]
of = lambda o: items(P, [o.tops], (), o.ct(W.F))[0][0]
proofs = {}
for k, o in lists.items():
    I = of(o); s = proofs[k] = P.close(I, b'\0'); n = len(s)
    at = list(range(0, 16 + 8 * num(s[:2]), 7)) + [rnd.randrange(8 * n) for _ in range(flips)]
    print('%-20s items %2d sites %6d verifies %d, flipped %d taken %d, cut or longer taken %d, other pay taken %d, an item less taken %d' % (k, len(I), P.sites(I), P.verify(I, b'\0', s),
        len(at), sum(P.verify(I, b'\0', flip(s, i)) for i in at), sum(P.verify(I, b'\0', x) for x in (s[:-1], s + b'\0', s[:-32], b'')), P.verify(I, b'\1', s), len(I) > 1 and P.verify(I[1:], b'\0', s)))
print('proofs taken for another list', sum(P.verify(of(lists[k]), b'\0', proofs[j]) for k in lists for j in lists if j != k))
count = collections.Counter()
for k, o in lists.items():      # one bit of one body, approval proof, head or statement is false; the prover goes on all the same
    for r in range(4):
        I = of(o); j = r and rnd.randrange(len(I)); x = I[j]
        if x[0] == 2: part = 'top'; I[j] = x[:2] + (flip(x[2], rnd.randrange(8 * len(x[2]))),); true = P.ncheck(*I[j][1:])
        else:
            c = x[1]; part = 'head' if x[0] else rnd.choice(['body', 'ab'] if c.ap else ['body']); setattr(c, part, flip(getattr(c, part), rnd.randrange(8 * len(getattr(c, part))))); true = bool(P.open(c) if x[0] else c.ok())
        s = P.close(I, b'\0', 1); assert s
        count[part, 'true' if true else 'false', 'closed' if P.close(I, b'\0') else 'not closed', 'forced proof', 'taken' if P.verify(I, b'\0', s) else 'refused'] += 1
for k in sorted(count): print(*k, count[k])
