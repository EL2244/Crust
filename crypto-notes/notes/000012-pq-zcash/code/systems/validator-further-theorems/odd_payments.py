"""odd_payments.py OUT : a payment with no approval, and one with fee 0, whose statement and witness go to OUT for the prover in Lean."""
import chain, os, sys
out = sys.argv[1]; sys.argv[1:] = []; os.environ['REAL'] = 'la'
from hostile import *
from real_proofs import pwit
A, e = Host(Device(Z32), 4), Device(MX); W = Twin(); W.mine(mint=[A.addr(rb(9), 12) + (10**7,) for _ in range(4)]); W.mine(n=6); P = lib(1)
p = A.plan(W.F, [(e.addr(0, 1), 7, b'')], rb(32)); f, bodies = A.prove(p, W.F, rb(32)); c = contents(W.F, f.but(aps=[bytes(180)], ts=[]))[0]; c.body = bodies[0]
print('presses of the device:', len(A.devs[0].log), '; the wallet proof passes its check:', bool(P.check(c)))
def free(f, w): w[0]['vo'][0] = w[0]['w']; return f.but(fee=0, cm=[cmf(w[0]['ow'][0], f.al[0], 0, w[0]['w'])] + f.cm[1:])
f, hd, tab, w, ck = A.job(p, W.F, rb(32), edit=free)
try: proved = bool(P.sheaf(hd, tab, w, ck, 0, f.core))
except AssertionError: proved = False      # the library refuses a witness that meets the relation
print('fee 0: the prototype proves it:', proved)
wit = bytearray(pwit(w[0], P.K, len(tab.R))); wit[144:176], wit[376:408] = rb(32), rb(32)      # nu and ke
for name, data in {'heads': hd[0], 'records': tab.b.raw, 'wit.0': wit, 'net': P0 + HM[0] + J(le(x, 4) for x in (E, LAG, LA, MD))}.items(): open(out + '/' + name, 'wb').write(data)
