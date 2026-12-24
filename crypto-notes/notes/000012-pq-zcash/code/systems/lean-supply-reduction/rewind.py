"""rewind.py DIR : the rewinding part of the finder, on one honest wallet proof. The prover is run again from its first round query, with fresh answers, until the
reruns have opened every place that the first run opened. LD names libraries whose oracle reads the number of the rerun; finder.sh makes them."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain'); os.environ.update(BR='0:Q:64', REAL='la', REL='0')
from hostile import *
d = Device(rb(32)); A = Host(d, 4); W = Twin(); W.mine(mint=[A.addr(rb(9), 12) + (10**7,) for _ in range(4)]); W.mine(n=40)
p = A.ask(A.plan(W.F, [(d.addr(0, 1), 5, b'')], rb(32), ins=A.notes(W.F)[:2])); f, hd, tab, Wt, ck = A.job(p, W.F, rb(32)); P = lib(1); rerun = u64.in_dll(P.l, 'RERUN')
o = (u64 * 11)(); P.l.pay_offsets(o); oC, CS = o[9], o[10]; P.l.pay_coins.restype = sz
def run(k):      # (stub, body, {place: salt and symbols})
    rerun.value = k and num(hashlib.sha256(le(k)).digest()[:8]); stub, (w,) = P.sheaf(hd, tab, Wt, ck); b = buf(P.bsz + 64); C.memmove(tab.b, hd[0], 784); P.l.pay_wire(b, w, P.l.pay_wflag(tab.b) + 1)
    assert not P.l.pay_derive(tab.b, stub); c = buf(1 << 17); n = P.l.pay_coins(c); x = struct.unpack('<40i', c.raw[n - 160:n]); b = b.raw; e = CS - 640
    return stub, b, {x[q]: (lambda u: u[:16] + u[e - 16:e] + u[16:e - 16])(b[oC + CS * q:oC + CS * q + CS]) for q in range(40)}
stub, body, want = run(0); cover = {}; k = 0; first = None
while not set(want) <= set(cover):
    for s, _, c in pmap(run, range(k + 1, k + 201)):
        k += 1; assert s[:60] == stub[:60] and all(cover.get(x, y) == y for x, y in c.items()); cover.update(c); first = first or (len(cover) > 6496) * k
        if set(want) <= set(cover): break
print('reruns', k, 'places covered', len(cover), 'reruns to pass 6,496 places', first)
out = sys.argv[1]; w = lambda n, b: open(out + '/' + n, 'wb').write(b); w('item', b'\0' + hd[0] + stub + bytes(180) + J(tab.R)); w('body', body[:P.bsz])
w('columns', J(le(x, 2) + le(len(y), 2) + y for x, y in cover.items())); w('notes', J(h('ak', i['bl'], A.a.kd) + i['nk'] + i['rcm'] + i['al'] + le(i['j']) + le(i['v']) for i in Wt[0]['in']))
