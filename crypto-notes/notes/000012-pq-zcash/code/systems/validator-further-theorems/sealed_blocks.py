"""sealed_blocks.py OUT : blocks with the prototype's block proofs over one to five wallet proofs, each with the bodies that were sealed (OUT/chain.N, OUT/bodies.N)."""
import chain, json, os, sys
out = sys.argv[1]; sys.argv[1:] = []; os.environ['REAL'] = 'lans'
from hostile import *
import branch_files
A, e = Host(Device(Z32), 4), Device(MX); W = Twin(); W.mine(mint=[A.addr(rb(9), 12) + (10**7,) for _ in range(20)]); W.mine(n=6); P = lib(1); b = NET['BR'][0]
os.makedirs('%s/files/%s' % (out, b['bd'])); branch_files.write(b, '%s/files/%s' % (out, b['bd'])); notes = A.notes(W.F)
for i, sizes in enumerate(((2,), (2, 2), (6,), (2, 2, 2), (4, 6))):      # actions of each payment; a payment of six has a wallet proof with no approval
    R = [A.pay(W.F, [(e.addr(0, 1), 7, b'')], rb(32), ins=[notes.pop()], n=n)[0] for n in sizes]; raw = mine(W.F, [join(R)]); assert not tr(W, raw); bodies = b''
    for c in join(R).ct(W.F).values():
        C.memmove(c.tab.b, c.hd, 784); u = buf(P.bsz + 64); P.l.pay_wire(u, c.body, P.l.pay_wflag(c.tab.b) + 1); bodies += le(P.bsz, 4) + u.raw[:P.bsz] + le(len(c.ab or b''), 4) + (c.ab or b'')
    open('%s/bodies.%d' % (out, i), 'wb').write(bodies)
    open('%s/chain.%d' % (out, i), 'wb').write(json.dumps(dict(NET, pid=PID.hex(), pre=[])).encode() + b'\n' + J(le(len(x), 4) + x + b'\0' for x in [y.B.raw for y in W.F.b] + [raw]))
