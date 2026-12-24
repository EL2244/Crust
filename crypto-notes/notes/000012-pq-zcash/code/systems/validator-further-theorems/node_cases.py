"""node_cases.py OUT : scripted lives of the node, one folder each, in the format of node_moves.py. The last word of each line says what the case shows."""
import json, sys
out = sys.argv[1]; sys.argv[1:] = [out, '1', '0']
from node_moves import *
import node_moves as nm
def life(name): d = '%s/%s' % (out, name); os.makedirs(d); nm.out = d; nm.log = open(d + '/moves', 'w', 1)
rec = lambda t0, K=64 if REALP else 3, **k: dict(t0=t0, K=[K], rules=dict(BASE, **k))
def start(net):
    why_ = net.refused(); emit('start', dict(boot=dict(pid=PID.hex(), timing=[E, LAG, LA, MD], stop=net.stop, cap=net.cap, dear=net.dear, flow=net.flow, notice=net.notice, brs=list(map(files, net.brs)))), why_)
    install(net); return replay([])
def add(S, *blocks, undo=0):      # S is the state after the undo
    T = S.upto(S.t); w = next(filter(None, (why(T.add, b) for b in blocks)), ''); emit('add', dict(go=undo, blocks=[b.hex() for b in blocks]), w)
    if not w: [S.add(b) for b in blocks]
    return w or 'taken'
def quiet(S, n):
    for _ in range(n): assert add(S, forge(S, [])) == 'taken'
capped = lambda B, **k: Net(B, **dict(dict(cap=2**63, dear=4, flow=10**8, notice=5), **k))
A, Z_ = Host(Device(rb(32)), 4), Host(Device(rb(32)), 4); me = A.devs[0].tkey(4); mint = lambda n=1: [A.a.handle(rb(12)) + (10**7,) for _ in range(n)]
pay = lambda S, **k: A.pay(S, [(Z_.a.string(0), 999, b'')], rb(32), **k)[0]
def relink(blocks, net):      # the same columns under new headers and announcements
    install(net); S = replay([]); o = []
    for B in blocks: o.append(mkblk(S.t, S.hd, S.peek(native(S, [f.but(br=brat(S.t)[1]) for f in B.fs])), B.out, B.mint, B.fs, B.col[9], B.seals)); S.add(o[-1])
    return o
def large():
    life('large'); S = start(Net([rec(0, BCAP=2**28, SUB=10**9)])); add(S, forge(S, [], mint=mint(ev('LARGE', 13)))); quiet(S, 6)
    def padded(o):      # a payment whose second part has the greatest length
        p = A.plan(S, [], rb(32), ins=[o], cap=1000); return zrel(A, p, S, lambda f, X: refit(f.but(parts=[f.parts[0], bytes(2**19 - 1)]), X), fee=10**6)
    b = forge(S, [[padded(o) for o in A.notes(S)]]); print('a block of %.1f MB, for the prototype:' % (len(b) / 1e6), add(S, b))

if 'STEPS' in os.environ: life('plain'); start(capped([dict(rec(0), K=list(map(int, os.environ['STEPS'].split('+'))))])); sys.exit()
if REALP:      # only the cases that need real files
    import branch_files; life('junk'); b = dict(rec(0), stage='Q'); b['hashed'] = rb(544); b['f0'] = branch_files.digest(b, b['hashed']).hex(); start(capped([b]))
    life('routes'); start(capped([rec(0, ROUTES=2**40 + 8)])); large(); sys.exit()
life('end'); S = start(capped([rec(0, K=1)])); add(S, forge(S, [], mint=mint(4), out=[(me, 10**6)] * 2)); last = 2 * E + LAG - 1      # the last anchor within K
quiet(S, last - MD - 1 - S.t); print('a mint born at the last anchor within K:', add(S.upto(S.t), forge(S, [], mint=mint())))
life('end2'); S = start(capped([rec(0, K=1)])); add(S, forge(S, [], mint=mint(4), out=[(me, 10**6)] * 2)); quiet(S, last - MD - S.t)
print('one block later:', add(S, forge(S, [], mint=mint()))); quiet(S, last - 1 - S.t); dep = lambda: A.pay(S, [], rb(32), ins=[], tin=A.coins(S)[:1])[0]
print('the last deposit:', add(S, forge(S, [dep()]))); print('a deposit one block later:', add(S, forge(S, [dep()])))
p = pay(S); print('a payment inside the pool, in that block:', add(S, forge(S, [p]))); n = [o for o in Z_.notes(S)]
print('its output lies under an anchor within K:', any(ix(l) <= 1 for l in range(n[0]['t'] + 1, S.t + LA)))

life('notice'); net = capped([rec(0)]); S = start(net); quiet(S, 20); T = S.upto(14); add(T, undo=6); new = net.named([rec(19, PRC=2)], net.brs)[1:]
w = '' if net.may_load(new, net.stop, 14) else 'not allowed'; emit('load', dict(load=list(map(files, new)), stop=net.stop), w or net.load(new, net.stop, 14).refused())
print('notice 5, tip 20, six blocks undone: a record that starts at 19 loads:', not w)

life('backdate'); net = capped([rec(0)]); S = start(net); add(S, forge(S, [], mint=mint(3))); quiet(S, 6); add(S, forge(S, [pay(S)])); quiet(S, 6); old = [d.B for d in S.b]
late = capped([rec(0), rec(12, PRC=4)]); blocks = relink(old, late); S = start(late)
print('a fresh start on relinked headers, with a record dated 12 at height 14:', add(S, *blocks), '; payments kept', sum(len(d.B.fs) for d in S.b))
life('lift'); net = capped([rec(0)], stop=14); S = start(net); add(S, forge(S, [], mint=mint(3))); quiet(S, 6); p = pay(S); add(S, forge(S, [p])); quiet(S, 6); old = [d.B for d in S.b]
print('a block at the stop:', add(S, forge(S, []))); free = capped([rec(0)]); blocks = relink(old, free); S = start(free)
print('the same payments with the stop lifted:', add(S, *blocks), ', a block at 14:', add(S, forge(S, [])), '; one branch name', free.brs[0]['bd'] == net.brs[0]['bd'])

sides = [capped([rec(0), rec(20, PRC=x)]) for x in (2, 3)]; life('split'); S = start(sides[0]); add(S, forge(S, [], mint=mint(3))); quiet(S, 14); shared = [d.B.raw for d in S.b]
b = forge(S, []); add(S, b); p = pay(S); print('side one takes a payment after the announcement:', add(S, forge(S, [p])))
life('split2'); S = start(sides[1]); add(S, *shared); print('side two refuses the announcing block of side one:', add(S, b)); quiet(S, 1)
print('and takes the same payment:', add(S, forge(S, [p])))

life('shut'); S = start(capped([rec(0, ROUTES=6)])); add(S, forge(S, [], mint=mint(2))); quiet(S, 6)
with off('tr.route'): b = forge(S, [zrel(A, A.plan(S, [], rb(32), tout=[(me, 10**5)]), S)])
print('a record that loads and admits no withdrawal:', add(S, b))
life('routes'); net = capped([rec(0, ROUTES=2**40 + 8)]); start(net); print('a record that admits no known route loads:', not net.refused())
large()
