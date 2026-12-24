"""wishes.py make OUT : a short chain with real proofs, its circuit files, and four of the wallet's payments as wishes for the builder.
wishes.py judge OUT : the prototype's verdict on the blocks that the builder made, OUT/block.N; each is also written as a chain file for the second validator."""
import chain, json, os, sys
mode, out = sys.argv[1:3]; sys.argv[1:] = []; os.environ['REAL'] = 'lans'
from hostile import *
import branch_files
def write_chain(name, blocks): open(name, 'wb').write(json.dumps(dict(NET, pid=PID.hex(), pre=[])).encode() + b'\n' + J(le(len(b), 4) + b + b'\0' for b in blocks))
d, e = Device(Z32), Device(MX); A, Bob = Host(d, 4), Host(e, 0); R, ds, taus = found('two of three', 2, [Device(bytes([i]) * 32) for i in (1, 2, 3)]); S = Host(None, R, ds); W = Twin()
if mode == 'judge':
    f = open(out + '/chain', 'rb'); f.readline(); blocks = []
    while x := f.read(4): blocks.append(f.read(num(x))); f.read(1); W.add(blocks[-1])
    for i in range(5):
        b = open('%s/block.%d' % (out, i), 'rb').read(); V = fork(W); before = Bob.bal(V.F); w = V.add(b); write_chain('%s/chain.%d' % (out, i), blocks + [b])
        print('block', i, 'the prototype', w or 'accepts', '; actions', [x.n for x in Blk(b).fs], '; the payee finds', Bob.bal(V.F) - before)
    sys.exit()
W.mine(mint=[h.addr(rb(9), 12, t) + (10**7,) for h, t in [(A, None)] * 8 + [(S, taus[0])] * 2]); W.mine(n=6)
W.mine([join([A.pay(W.F, [(e.addr(0, 0), 5, b'')], rb(32))[0]])]); W.mine(n=E + LAG + BACK - W.F.t)      # one closed epoch, with names
write_chain(out + '/chain', [x.B.raw for x in W.F.b]); b = NET['BR'][0]; os.makedirs('%s/files/%s' % (out, b['bd'])); branch_files.write(b, '%s/files/%s' % (out, b['bd']))
for i, (h, k, n, sg) in enumerate(((A, 1, 2, (0,)), (A, 2, 2, (0,)), (A, 3, 4, (0,)), (S, 2, 4, (0, 2)))):
    while True:      # the builder puts real inputs first; with the plan's own words it then arrives at the wallet's txid
        p = h.plan(W.F, [(e.addr(0, i + 1), 1000 + i, b'x')], rb(32), ins=h.notes(W.F, W.F.t - BACK)[:k], n=n, sg=sg)
        if all(p.ins[:k]): break
    l = W.F.t - BACK; fee = least(n, p.f.R, 1, 1, p.q); keys = [h.devs[s].z(h.devs[s].file(h.fx(s))[1]) for s in sg]
    words = [[p.q['th'][g], p.k[g], rb(32), rb(32), rb(32), p.zs[g], rb(32), rb(32), rb(32), rb(32), le((p.q['cap'] - fee) * (g < 1), 32), le(p.q['lm'] - l, 32)] for g in range(n // 2)]
    json.dump(dict(t=h.a.t, hv=h.a.hv.hex(), places=[[x.hex() for x in h.key(s)] for s in range(len(h.devs))], ins=[[x['bl'].hex(), x['nk'].hex(), x['rcm'].hex(), x['al'].hex(), x['j'], x['v']] for x in p.I[:k]],
        outs=[[o.hex(), v] for o, v in zip(p.ow[1:n], p.vo[1:n])], own=p.ow[0].hex(), parts=[x.hex() for x in p.f.parts], fee=fee, l=l, seats=list(sg), salt=num(rb(24)),
        words=[[x.hex() for x in w] for w in words], keys=[[x.hex() for x in y] for y in keys]), open('%s/wish.%d' % (out, i), 'w'))
