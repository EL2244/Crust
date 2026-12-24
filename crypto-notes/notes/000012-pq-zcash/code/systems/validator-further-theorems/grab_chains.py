"""grab_chains.py OUT SEED : a chain that spends transparent coins by both routes, the openings of its addresses, and three altered copies."""
import chain, json, os, sys
out = sys.argv[1]; os.environ['SEED'] = sys.argv[2]; sys.argv[1:] = []
from hostile import *
H = [Host(Device(rb(32)), 4) for _ in range(2)]; W = Twin(); OFF.add('h.tail'); numbers = [4 + 8 * i for i in range(4)]; pressed, spends = [], {}
W.add(forge(W.F, [], mint=[h.a.handle(rb(12)) + (10**7,) for h in H * 3], out=[(h.devs[0].tkey(i), 10**6) for h in H for i in numbers])); W.mine(n=6)
for _ in range(8):
    h = rnd.choice(H); c = rnd.choice([x for x in h.coins(W.F) if x[2] > 10**5]); route = 2 if c[0] & 8 else rnd.choice((1, 1, 2)); to = [(rnd.choice(H).devs[0].tkey(rnd.choice(numbers)), c[2] // 3)]
    r = h.pay(W.F, [], rb(32), ins=[], tin=[c], rt=route, tout=to)[0]; spends[route] = W.F.t, r.f; pressed += [[h.cv[3][0].hex(), r.f.m.hex()]] * (route == 1); W.mine([join([r])]); W.mine(n=2)
addresses = [[x.hex() for x in (*cwords(h.cview(), i)[:2], h.cv[1], h.cv[2].hv, *h.cv[3])] for h in H for i in numbers]
def write(name, blocks, pressed):
    open('%s/%s.ch' % (out, name), 'wb').write(json.dumps(dict(NET, pid=PID.hex(), pre=[])).encode() + b'\n' + J(le(len(b), 4) + b + b'\0' for b in blocks))
    json.dump(dict(addresses=addresses, pressed=pressed), open('%s/%s.json' % (out, name), 'w'))
B = [x.B.raw for x in W.F.b]; alter = lambda t, part: B[:t] + [flip(B[t], B[t].index(part) + len(part) - 1)] + B[t + 1:]
write('mined', B, pressed); write('approval', B, pressed[1:]); t, f = spends[rnd.choice((1, 2))]; write('payee', alter(t, f.tp), pressed); t, f = spends[2]; write('signature', alter(t, f.ts[0][-SL:]), pressed)
