"""node_moves.py OUT SEED MOVES : random moves of a node, with the verdict of the extended prototype's replay on each, for the node in Lean.
A move is taken if it is allowed and the replay accepts the resulting records and chain. OUT/moves has one move a line; OUT/NAME holds a branch's files."""
import json, sys
out, seed, total = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); sys.argv[1:] = []
from extended import *
import collections
r = rnd; rnd.seed(seed); REALP = 's' in RE; DEPTH = 6; BASE = dict(NET['BR'][0]['rules'], SUB=10**8); STEPS = [[64]] if REALP else [[1], [1], [2], [1, 2], [3], [2, 4], [5], [3, 6]]
OFF.update('h.live h.deep h.old h.tail h.retry h.held h.pool h.br'.split()); OFF.update(os.environ.get('DEL', '').split()); log = open(out + '/moves', 'w'); count = collections.Counter()
def files(b):
    d = out + '/' + b['bd']
    if not os.path.exists(d):
        os.makedirs(d)
        if REALP: import branch_files; branch_files.write(b, d)
        else:      # placeholders: only the capacities and the rules are read
            n = len(b['K']); put = lambda name, x: open(d + '/' + name, 'wb').write(x)
            put('m', PID + bytes([n]) + bytes(144) + bytes.fromhex(b['bd']) + bytes(160) + z(J(le(k, 2) for k in b['K']), 4) + J(le(b['rules'][k]) for k in RN) + bytes(512 * n + 21840))
            put('tabs', bytes(64) + J(le(32768) + z(bytes(528) + le(k), 32768) for k in b['K']))
    return dict(b['told'], t0=b['t0'], bd=b['bd'])
def emit(kind, move, why):
    count[kind, 'taken' if not why else 'refused'] += 1; log.write(json.dumps(dict(move, want=not why, why=why, kind=kind)) + '\n'); return not why
def branch(t0, low, fault=None):      # a record, good or with one fault
    b = dict(t0=t0, K=r.choice([k for k in STEPS if k[-1] >= low] or [[low]]), rules=dict(BASE, SUB=r.choice((10**8, 5 * 10**7, 0)), PRC=r.choice((1, 1, 2)), ROUTES=r.choice((7, 7, 3, 5)), RIPE=r.choice((1, MD))))
    if fault == 'K': b['K'] = [max(low - 1, 0)]
    if fault in BASE: b['rules'][fault] = dict(PRC=r.choice((0, 99)), SUB=10**12, ROOM=r.choice((1040, 1056, 1057, 2**14 + 1)), BCAP=r.choice((322835, 322836)), GROUPS=r.choice((15, 16)),
        SLOW=r.choice((15, 16)), NIT=r.choice((15, 2**13 + 1)), TCAP=r.choice((10**5, 4 * 10**5, 10**6)), NSEAL=0, BURN=4097, RIPE=2**15 + 1, DS=0, E=E + 1, RS=r.choice((0, 17)))[fault]
    return b
FAULTS = ['PRC', 'SUB', 'ROOM', 'BCAP', 'GROUPS', 'SLOW', 'NIT', 'TCAP', 'NSEAL', 'BURN', 'RIPE', 'DS', 'E', 'RS'] + ['K'] * 3 * (not REALP)
class Life: pass
L = None
def boot():
    global L
    fault = r.choice(FAULTS) if L and r.random() < .3 else None; notice = r.choice((0, 1, 3, 5, E, E + 1)); t0 = r.randrange(1, 40)
    B = [dict(branch(0, 0, fault if fault != 'K' else None))]; B[0]['rules']['SUB'] = B[0]['rules']['SUB'] or 10**8
    B += [branch(t0 + 9 * i, B[0]['K'][-1]) for i in range(r.choice((0, 0, 1, 2)))]; stop = r.choice((NEVER, NEVER, 60, 90))
    net = Net(B, stop=stop) if r.random() < .3 else Net(B, r.choice((2**63, 10**8 * min(stop, 2**32), 10**8 * 60)), r.choice((2, 4)), 10**8, notice, stop)
    why = net.refused(); move = dict(boot=dict(pid=PID.hex(), timing=[E, LAG, LA, MD], stop=net.stop, cap=net.cap, dear=net.dear, flow=net.flow, notice=net.notice, brs=list(map(files, net.brs))))
    if not emit('start', move, why): return L or boot()
    L = Life(); L.net = net; install(net); L.blocks, L.top, L.S = [], 0, replay([]); d = [Device(rb(32)) for _ in range(2)]; L.H = [Host(x, 4) for x in d]; L.pool = []
def load():
    h = len(L.blocks); net = L.net; kept = net.load([], net.stop, h).brs; t0 = max(h + net.notice + r.choice((-1, 0, 0, 1, 4)), 0); new = []
    for i in range(r.choice((0, 1, 1, 2))): new.append(branch(t0 + 7 * i, (new or kept)[-1]['K'][-1], r.choice(FAULTS) if r.random() < .3 else None))
    new = net.named(new, kept)[len(kept):]; x = r.random()
    if new and x < .05: new[0]['bd'] = rb(32).hex()
    elif new and x < .1: new[0]['told'] = dict(new[0]['told'], **{r.choice(('sub', 'price', 'K', 'rs')): 3})
    stop = r.choice((net.stop, net.stop, net.stop, NEVER, h + max(net.notice, 1) + r.choice((-1, 0, 1, 9, 30)))); after = net.load(new, stop, h)
    why = 'not allowed' if not net.may_load(new, stop, h) else after.refused()
    if not why:
        install(after); S = replay(L.blocks); why = '' if S else 'replay'
        if why: install(net)
    if emit('stop' if stop != net.stop else 'load', dict(load=list(map(files, new)), stop=stop), why): L.net, L.S, L.pool = after, S, [p for p in L.pool if p.f.br <= len(kept)]
def block(S):      # a block on the state S, honest or with one fault
    fault = r.choice(('word', 'no word', 'long word', 'coinbase', 'header', 'rule', 'rule', 'rule')) if r.random() < .2 else None
    t = S.t; a = r.choice(L.H); me = a.devs[0].tkey(4); x = r.random(); forms = []; room = ru(t).SUB
    mint = [h.a.handle(rb(12)) + (r.randrange(10**6, 10**7),) for h in r.choices(L.H, k=r.choice((0, 0, 1, 2)))] if room and (ix(t + 2 * MD + 1) <= brat(t)[3] or r.random() < .3) else []
    try:
        if x < .45:
            n, c = a.notes(S, t - BACK), a.coins(S); k = r.choice(('pay', 'pay', 'out', 'in', 'ring'))
            q = dict(ins=[], tin=[max(c, key=lambda y: y[2])], rt=1 + (k == 'in')) if k in ('in', 'ring') and c else dict(ins=r.sample(n, min(len(n), r.choice((1, 2, 3)))), tout=[(me, 10**5)] * (k == 'out'))
            must(q['ins'] or q.get('tin')); L.pool.append(a.pay(S, [(r.choice(L.H).a.string(0), 999, b'')] * (k == 'pay'), rb(32), **q)[0])
    except Bad: pass
    proved = lambda p: not why(lambda: must(all(c.derive() for c in contents(S, p.f))))      # its anchor is still on this chain
    for p in (r.sample(L.pool, min(len(L.pool), 2)) if fault == 'rule' else L.pool[-3:]):
        if proved(p) and (fault == 'rule' or r.random() < .7 and not why(native, S, [y.f for y in forms + [p]])): forms.append(p)
    w = L.net.word(t); k = {}
    if fault == 'word': k['col'] = lambda c: c.__setitem__(11, c[11][:len(c[11]) - len(w)] + r.choice((b'\0', b'\1', b'\2' + rb(32), b'\2' + BD[0])))
    if fault == 'no word': k['col'] = lambda c: c.__setitem__(11, c[11][:len(c[11]) - len(w)])
    if fault == 'long word': k['col'] = lambda c: c.__setitem__(11, c[11] + b'\0')
    if fault == 'header': i = r.randrange(4, 164); k['hdr'] = lambda b: b[:i] + bytes([b[i] ^ 1]) + b[i + 1:]
    with off(*r.sample('vname.0 vname.1 vname.blk vanchor.life vform.exp vform.floor vform.br tr.once tr.ripe tr.route'.split(), 10 * (fault == 'rule'))):
        return forge(S, [forms] * bool(forms), mint=mint, to=me, more=1 if fault == 'coinbase' else -r.choice((0, 10**5)), **k)
def go():
    h = len(L.blocks); most = min(h, h + DEPTH - L.top); k = r.choice((0,) * 9 + (min(1, most), min(2, most), r.randrange(most + 1), most, most + 1)); S = L.S.upto(max(h - k, 0)); new, reason = [], ''
    for _ in range(r.choice((1, 1, 2, 3, k + 1, 0 if k else 5))):
        try: b = block(S)
        except (Bad, AssertionError, OverflowError): break
        new.append(b); reason = why(S.add, b)
        if reason: break
    if reason in ('vseal', 'vderive') and not REALP: count['left out', 'only a proof check refuses'] += 1; return
    if k > h or L.top + k > h + DEPTH: reason = 'not allowed'
    if emit('undo' if k else 'add', dict(go=k, blocks=[b.hex() for b in new]), reason): L.blocks = L.blocks[:h - k] + new; L.S = S; L.top = max(L.top, len(L.blocks))
    if not reason: count['blocks with payments', 'taken'] += sum(bool(Blk(b).fs) for b in new)
if total: boot()
while sum(v for (k, _), v in count.items() if k in ('start', 'load', 'stop', 'add', 'undo')) < total:
    x = r.random(); stuck = len(L.blocks) >= min(L.net.stop, 130)
    (boot if x < (.2 if stuck else .01) else load if x < (.06 if REALP else .2) else go)()
if total: print(sorted(count.items()))
