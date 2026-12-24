"""releases.py OUT : payments of many kinds from the chain's wallet. Each release leaves its statements, witnesses and key in OUT/N, tape.cpp proves it again
there, and the result is compared with the wallet's bytes."""
import chain, os, subprocess, sys
os.environ['REAL'] = 'la'; out = sys.argv[1]
from hostile import *
from real_proofs import pwit
P = lib(1); tape = chain.HERE + '/build/tape_%d' % P.K; prove = P.sheaf; count = [0, 0]
subprocess.check_call([tape, 'table', PID.hex(), out + '/table'])
def sheaf(hd, tab, W, ck, *a):
    r = prove(hd, tab, W, ck, *a); d = '%s/%d' % (out, count[0]); os.makedirs(d); count[0] += 1; count[1] += len(hd)
    for name, data in dict(heads=J(hd), records=tab.b.raw, witnesses=J(pwit(w, P.K, len(tab.R)) for w in W), ck=ck,
                           net=P0 + HM[0] + J(le(x, 4) for x in (E, LAG, LA, MD))).items(): open(d + '/' + name, 'wb').write(data)
    subprocess.check_call([tape, 'prove', PID.hex(), d]); same = open(d + '/stub', 'rb').read() == r[0]
    for j, wire in enumerate(r[1]):
        C.memmove(tab.b, hd[j], 784); body = buf(P.bsz + 64); P.l.pay_wire(body, wire, P.l.pay_wflag(tab.b) + 1)
        same &= body.raw[:P.bsz] == open('%s/body.%d' % (d, j), 'rb').read()
    print('release', count[0] - 1, 'groups', len(hd), 'same bytes as the wallet', same, flush=True); return r
P.sheaf = sheaf
d, e = Device(Z32), Device(MX); A = Host(d, 4); W = Twin(); OFF.add('h.tail'); me = d.tkey(4); to = lambda i: (e.addr(0, i), 100 + i, b'x')
R, ds, taus = found('two of three', 2, [Device(rb(32)) for _ in range(3)]); S = Host(None, R, ds)
W.add(forge(W.F, [], mint=[h.addr(rb(9), 12, t) + (10**7,) for h, t in [(A, None)] * 30 + [(S, taus[0])] * 6], out=[(me, 10**6)] * 2)); W.mine(n=22)
def pay(h, *a, **k): r = h.pay(W.F, *a, rb(32), **k)[0]; W.mine([join([r])])
pay(A, [to(1)]); pay(A, [to(2)], n=4); pay(A, [to(3)], n=3); pay(S, [to(4)], sg=(0, 2))
pay(A, [], tout=[(me, 5000)])
big = lambda: [max(A.coins(W.F), key=lambda c: c[2])]
pay(A, [], ins=[], tin=big()); pay(A, [], ins=[], tin=big(), rt=1)
W.mine(n=2 * E + LAG + BACK - W.F.t)      # two closed epochs, with names
pay(A, [to(5)]); pay(A, [to(6), to(7)], ins=A.notes(W.F)[:3], n=6); pay(S, [to(8)], sg=(1, 2), n=5)
W.mine(n=3 * E - 2 - W.F.t); pay(A, [to(9)]); pay(A, [], n=12)      # anchors that serve the next epoch too
print('groups', count[1])
