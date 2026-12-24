"""dump_items.py STAGE K DIR [SECTIONS]: groups as files for test_items, each with the verdict of the proof libraries' own Check.
Without SECTIONS it makes four honest payments, the last with three groups. With them it runs those parts of the scripted suite and keeps every group checked."""
import os, sys
stage, K, out, sec = sys.argv[1], int(sys.argv[2]), sys.argv[3], ' '.join(sys.argv[4:])
os.environ.update(REAL='la', BR='0:%s:%d' % (stage, K), SEC=sec)
if not sec: os.environ.update(T0=str(16 * (K - 3) + 7), LIVE='38', SUB=str(1 << 45))
chain = os.path.dirname(os.path.abspath(__file__)) + '/..'
sys.path.insert(0, chain)
from hostile import *
os.makedirs(out, exist_ok=True)
seen, check = set(), pf.Ct.ok
def write(name, b): open(out + '/' + name, 'wb').write(b)
def ok(c):
    r = check(c); key = G('item', c.hd, c.stub, c.ap, c.body, c.ab)
    if c.body and key not in seen and not {'s.ap', 'vcover.ap'} & OFF:
        k = len(seen); seen.add(key); rows = 'rows-' + c.hd[336:344].hex()
        if not os.path.exists(out + '/' + rows): write(rows, c.tab.b.raw[784:784 + RL * K])
        for name, b in dict(head=c.hd, recs=J(c.tab.R), stub=c.stub, astub=c.ap or b'', body=c.body, approval=c.ab or b'', ok=bytes([bool(r)])).items(): write('%d.%s' % (k, name), b)
    return r
pf.Ct.ok = ok
P = lib(1); P.l.test_tables.restype = sz; b = buf(P.l.test_tables(None)); P.l.test_tables(b)
write('tables', b.raw); write('aty', P.tya); write('hm', HM[0]); write('pid', P0)
if sec:
    sys.stdout = open(os.devnull, 'w'); exec(open(chain + '/suite.py').read()); sys.stdout = sys.__stdout__
else:
    W = Twin(); d = Device(G('seed', 0)); H = Host(d, 4); fr = lambda i: G('fr', i)
    W.mine(mint=[H.addr(fr(i), 12) + (10**8,) for i in range(16)]); W.mine(n=MD + 1); N = H.notes(W.F)
    for i in range(4):
        if i == 2: W.mine(n=7)
        H.pay(W.F, [(d.addr(0, 1), 1000 + i, b'x')], fr(100 + i), ins=N[2 * i:2 * i + (2 if i < 3 else 5)])
write('count', str(len(seen)).encode())
