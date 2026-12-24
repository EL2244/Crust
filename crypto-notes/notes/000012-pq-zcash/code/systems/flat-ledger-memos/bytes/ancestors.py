# ancestors.py [mutants]: directed traces for a lent thin output that inherits rule (Cov) from an earlier payment (first
# contact one block deep, any fork)
from funds import *

MU.update(sys.argv[1:])


def go(sd, mode, hops):
    r = random.Random(sd)
    rb = r.randbytes
    KT.clear()
    A, B, Z = [Acct(rb(32)) for _ in range(3)]
    SG = set()
    LOG = {}
    n = [0]

    def rq(ins, outs, w):
        vb = sum(o['v'] for o in ins if o) - sum(o['v'] for o in outs if o) - w
        n[0] += 1
        return dict(
            n=2, out=outs, w=w, cap=2, lm=99, vbal=vb, id=n[0] * (vb < 0), r=rb(12), th=rb(32), post=b'', **{'in': ins}
        )

    def mine(c, f, w):
        g = prove(c, f, w, c.t, 1, SG, rb(8))
        return g and post(c, [g])

    pay = lambda st, i, v: dict(st=st, z=0, i=i, v=v, tx=rb(TX))
    chg = lambda c, f: next(o for o in c.sync(A).values() if o['a'] == f['a'] and o['j'] == 0)
    c1 = mine(Ch(), *device(Z, rq([None] * 2, [pay(A.addr(1), 0, 40)], 2), SG, {}))
    x = list(c1.sync(A).values())[0]
    st = B.addr(5)
    q = rq([x, None] if mode != 'deposit' else [None] * 2, [pay(st, 0, 3)], 37)
    F = [device(A, q, SG, LOG)]
    c = mine(c1, *F[0])
    for _ in range(hops):
        o = chg(c, F[-1][0])
        F.append(device(A, rq([o, None], [None], o['v']), SG, LOG))
        c = mine(c, *F[-1])
    o = chg(c, F[-1][0])
    J = device(A, rq([None, o], [pay(st, 1, 2)], o['v'] - 2), SG, LOG)
    cnt = collections.Counter()
    cand = [F[0]]  # what the prover and a miner can put in the opening's place on a fork from c1
    f, w = F[0]
    g = dict(f, pt=[f['pt'][0], rb(FA)])
    SG.add((Z.vk, txid(g)))
    cand.append((g, dict(w, vk=Z.vk, kd=Z.kd)))
    cand.append((g, w))
    if mode == 'host':
        cand.append(device(A, dict(q, out=[pay(st, 2, 3)]), SG, LOG))
    if mode == 'host z':
        cand.append(device(A, dict(q, out=[dict(pay(st, 0, 3), z=1)]), SG, LOG))
    if mode == 'host salt':
        cand.append(device(A, dict(q, out=[dict(pay(st, 0, 3), z=4)]), SG, LOG))
    if mode == 'host string':
        cand.append(device(A, dict(q, out=[pay(dict(st, pk=Z.addr(1)['pk']), 0, 3)]), SG, LOG))
    for first in [None] + cand:
        for sub in range(2**hops):
            b = c1
            for P in [first] + [F[1 + i] for i in range(hops) if sub >> i & 1]:
                if P:
                    b = mine(b, *P) or b
            b = mine(b, *J)
            cnt['refused' if not b else 'found' if b.cm[J[0]['cm'][1]] in b.sync(B) else 'HIDDEN'] += 1
    return cnt


for mode in ('real input', 'deposit', 'host', 'host z', 'host string', 'host salt'):
    print(mode, dict(sum((go(s, mode, s % 3) for s in range(120)), collections.Counter())))
