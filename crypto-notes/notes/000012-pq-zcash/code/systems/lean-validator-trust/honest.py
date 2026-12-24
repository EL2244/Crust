"""honest.py OUT : a chain of honest payments, written to OUT.ch, and the wallets' openings of its notes, accounts and plans, written to OUT.json.
BR, REAL, SEED as for the chain. STOPS lists the heights at which a run of LEN blocks with payments begins; SIZES the payments a block may hold."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain'); os.environ.setdefault('BR', '0:Q:64')
from hostile import *
out = sys.argv[1]; stops = [int(x) for x in os.environ.get('STOPS', '8').split(',')]; sizes = [int(x) for x in os.environ.get('SIZES', '0,1,1,2,3,5').split(',')]
ds = [Device(rb(32)) for _ in range(5)]; R, Dq, _ = found('w', 2, ds[2:]); H = [Host(ds[0], 4), Host(ds[1], 4), Host(0, R, Dq)]; W = Twin(); plans = []; blocks = []
coins = [d.tkey(4) for d in ds[:2]]
def add(raw): assert not W.add(raw); blocks.append(raw)
def mint(n): return [a.a.handle(rb(12)) + (rnd.randrange(10**7, 10**8),) for a in rnd.choices(H, k=n)]
def pay(used):
    a = rnd.choice(H); S = W.F; N = [o for o in a.notes(S, S.t - BACK) if o['c'] not in used and o['v'] > 10**6]; c = [x for x in a.coins(S) if x[1] not in used] if a.x == 4 else []
    if c and rnd.random() < .15: k = dict(ins=[], tin=c[:1], rt=rnd.choice((1, 2))); used.add(c[0][1]); v = c[0][2]
    else:
        must(N); n = rnd.sample(N, min(len(N), rnd.choice((1, 2, 2, 2, 3, 5)))); used.update(o['c'] for o in n); v = sum(o['v'] for o in n); k = dict(ins=n, tout=[(rnd.choice(coins), v // 8)] * (rnd.random() < .15))
    r, p = a.pay(S, [(rnd.choice(H).a.string(rnd.randrange(3)), rnd.randrange(v // 4), b'') for _ in range(rnd.randrange(3))], rb(32), first=rnd.randrange(2), sg=tuple(rnd.sample(range(len(a.devs)), a.a.t)), **k)
    plans.append(p); return r
add(mine(W.F, mint=mint(max(30, 6 * max(sizes))), to=coins[0], more=10**9 - lg.SUB // 2))
for t in stops:
    while W.F.t < t: add(mine(W.F))
    for _ in range(ev('LEN', 20)):
        used, L = set(), []
        for _ in range(rnd.choice(sizes)):
            try: L.append(pay(used))
            except Bad: pass
        k = rnd.randrange(len(L)) if L and rnd.random() < .2 else 0
        add(mine(W.F, [join(x) for x in (L[:k], L[k:]) if x], mint=mint(rnd.randrange(3) + len(L)), to=rnd.choice(coins), more=10**9 - lg.SUB // 2))
with open(out + '.ch', 'wb') as f:
    f.write(json.dumps(dict(NET, pid=PID.hex(), pre=[])).encode() + b'\n'); [f.write(le(len(b), 4) + b + b'\0') for b in blocks]
mined = {f.m for x in W.F.b for f in x.B.fs}; hx = lambda *a: [x.hex() if type(x) is bytes else x for x in a]
notes = [hx(i, *a.a.keys(*o['o'][:2])[:2], *o['o'][2:]) for i, a in enumerate(H) for o in a.notes(W.F, live=0)]      # account, bl, nk, rcm, v, a, j
accts = [[a.a.t, a.a.hv.hex(), a.a.kd.hex(), [hx(*a.key(p)) for p in range(len(a.devs))]] for a in H]
pl = [hx(p.f.m, x['th'][:44], p.ow[0] if g < 1 else Z, p.f.idw, p.I[2 * g]['c'], p.I[2 * g + 1]['c'], p.a.kd, p.f.n, g, x['w'], x['cap'], x['lm']) for p in plans if p.f.m in mined for g, x in enumerate(p.G)]
pressed = sorted({(a.key(p)[0].hex(), e[0].hex()) for a in H for p, d in enumerate(a.devs) for e in d.log})
json.dump(dict(notes=notes, accts=accts, plans=pl, pressed=pressed, balance=sum(a.bal(W.F) for a in H)), open(out + '.json', 'w'))
print('blocks', len(blocks), 'payments', len(mined), 'notes', len(notes), 'plans', len(pl))
