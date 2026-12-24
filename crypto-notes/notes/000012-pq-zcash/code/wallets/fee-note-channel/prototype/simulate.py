# simulate.py N MOVES KW [mutants]: block tree, advice of any age, liars, hostile hosts and payers, on bytes. Wallet 0 is the adversary.
# Counters that start with _ are tallies of payments and of refused moves; any other counter is a flag. 'list index o' counts moves that ask a wallet for more notes than it knows of (nt[i] in World.pay).
import sys, random
from server import *
def small(E=4, L=1, A=0, q=3, life=3, g=1, t=8, lazy=None, wid=True, clear=True, lm=False, mu=()): Q.lm = Q.sess = lm; Q.clear = clear; lazy = clear if lazy is None else lazy; K.P.E, K.P.L = E, L; Q.A, Q.q, Q.life, Q.g, Q.t, Q.lazy, Q.M, Q.wid, Q.mu, Q.cls = A, q, life, g, t, lazy, 2, wid, frozenset(mu), 4
seed = lambda w: blake3(b'seed%d' % w).digest(); ky = lambda w: keys(seed(w)); live = lambda d: sorted((z['n'] for c, z in d['got'].items() if c not in d['spent'] and z['n'][0]), reverse=True)
class World:
    def __init__(s, rs=0, n=3): s.R = random.Random(rs); s.tip = K.Blk(); s.blks = [s.tip]; s.snap = {w: [] for w in range(n)}; s.adr, s.ap, s.ver, s.sig, s.log, s.tr, s.burnt, s.birth = [], [], [], set(), [], [], set(), 0
    z = lambda s: s.R.randbytes(32)
    cid = lambda s: s.R.getrandbits(63) | 1
    adv = lambda s, w, k: nil() if k is None or k >= len(s.snap[w]) else s.snap[w][-1 - k]
    def sv(s, lie): lie = dict(lie); return Srv(lie.pop('tip', s.tip), **lie)
    def sync(s, w, k=0, lie={}, keep=True, key=None):
        s.tr = []; d, st = run(sync(key or ky(w), s.adv(w, k), s.birth), s.sv(lie), s.tr); st = dict(st, last=d)
        if keep: s.snap[w].append(st)
        return st
    def issue(s, w, k=0): a, f, j, st = issue(ky(w), s.adv(w, k), s.z()); assert shown(seed(w), j) == f; s.snap[w].append(st); s.adr.append((w, a, f, j)); return len(s.adr) - 1
    def press(s, w, p, ev, honest=True): d = check(seed(w), p, ev) if w else []; s.sig.add((p['au'], K.msg(K.publish(p, 0, 0)))); s.ap.append((w, p, ev, d, honest)); return len(s.ap) - 1
    def send(s, w, k, to, ins, vin=0, lie={}, cap=2, **kw): p, ev, st = run(send(ky(w), s.adv(w, k), [(s.adr[a][1], v, t) for a, v, t in to], ins, vin and s.cid(), vin, 0, cap, s.z(), s.birth, **kw), s.sv(lie)); s.snap[w].append(st); return p, ev
    def pay(s, w, k, to, ins, vin=0, lie={}, sy=True, **kw):
        if sy: s.sync(w, k, lie); k = 0
        nt = live(s.adv(w, k).get('last') or derive(ky(w), {})); return s.prove(s.press(w, *s.send(w, k, to, [nt[i] for i in ins], vin, lie, **kw)), 1, lie, k=0)
    def prove(s, a, fee=1, lie={}, back=0, k=-1):
        l = lie.get('tip', s.tip).line; an = l[max(0, len(l) // Q.g * Q.g - 1 - Q.A - back)]; p = s.ap[a][1]
        st = k != -1 and s.ap[a][4] and prove(s.adv(s.ap[a][0], k), p)
        if not an.holds(p, fee): raise Fail('unprovable')
        if st: s.snap[s.ap[a][0]].append(st)
        s.ver.append((p, an, fee, K.ix(an.ht), K.publish(p, K.ix(an.ht), fee), a)); return len(s.ver) - 1
    def mine(s, vs=(), back=0):
        b = K.Blk(s.tip.line[max(0, s.tip.ht - back)], len(s.blks)); ok = [b.add(s.ver[v][:5], s.sig) for v in vs]; b.aps = [s.ver[v][5] for v, o in zip(vs, ok) if o]; s.blks.append(b); s.tip = b; return ok
    def fake(s, vs): b = K.Blk(s.tip, 2**30 + len(s.blks)); [b.force(s.ver[v][4]) for v in vs if 0 <= ep(b.ht) - s.ver[v][4]['x'] < 2]; return b
    def gift(s, ka, v, fee=False):      # A makes a note with kappa ka, as an output or as its fee note; gives the version, psi and the last cell
        p, ev = build(ky(0), s.z(), [], [], s.cid(), v + 2, 0, 2, ep(s.tip.ht) + 2, 0, None)
        if fee: p.update(kF=ka, w=v + 1, cap=1); p['acts'][0][3] = 1
        else: p['acts'][0][4] = ka
        u = s.prove(s.press(0, p, ev, False)); t = s.ver[u][4]; return u, t['A'][-1] if fee else t['pairs'][0][1], cells(p)[0][-1]
    def hostile(s, w, to, how, vin=0):      # A holds w's host: any request and evidence, then edits
        k = ky(w); R = s.R; d = derive(k, facts(s.tip.line)); nt = live(d); s.burnt.add(w); to = [(s.adr[a][1], v, t) for a, v, t in to]; sh = short(to[0][0]); ins = nt[:1]; em = ep(s.tip.ht) + R.choice([0, 2, 2, 5]); x = R.choice([0, 1, em, em + 3, 2**24 - 9]); e = None; w_ = None
        bs = [b for b in d['bats'] if b[1] not in d['spent']]; mine = [b for b in bs if b[0]['s'] == sh]; ev = lambda cm, x, c, be: cm + num(x, 3) + c[0] + b''.join(c[1]) + be + c[2]
        if how in ('thin', 'past', 'xlie') and mine: b = R.choice(mine); ins = list(dict.fromkeys([d['got'][b[1]]['n'], *ins])); e = b[2]; em = max(em, b[0]['x'] + R.randrange(2)) if how != 'thin' else em; e = e[:32] + num((em + 1) % 2**24, 3) + e[35:] if how == 'xlie' else e
        if how == 'other' and bs: b = R.choice(bs); ins = list(dict.fromkeys([d['got'][b[1]]['n'], *ins])); e = b[2]
        if how == 'noin' and mine: e = mine[0][2]
        if how in ('plant', 'plantfee', 'own'):      # a baton on a payment that never was: as A's output, as A's fee note, as w's fee note
            cm = s.z(); n = bat(k, sh, cm, em + 9, 0, 1)
            if how == 'own': p, q = build(k, s.z(), [], ins, 0, 0, 0, 2, em, 0, None); p['kF'] = kap(k['au'], n); p['memo'] = b''.join(want(k, p, [], dec_ev(q)[1], 0, False)[2]); u = s.prove(s.press(w, p, q, False)); c = cells(p)[0][-1]; psi = cellA(*c); be = p['acts'][0][1]; ins = nt[1:2]
            else: u, psi, c = s.gift(kap(k['au'], n), 1, how == 'plantfee'); be = s.z(); c = c if how == 'plantfee' else (Z, [K.ow(k['au'], be)] * 4, Z)
            s.mine([u]); [s.mine() for _ in range(Q.A + Q.g - 1)]; ins = [n[:4] + (psi,)] + ins; e = ev(cm, em + 9, c, be)
        if how == 'gift': n = (9, s.z(), s.z(), s.z()); u, psi, c = s.gift(kap(k['au'], n), 9); s.mine([u]); [s.mine() for _ in range(Q.A + Q.g - 1)]; ins = [n + (psi,)]
        if how == 'big': w_ = 5
        if e: to[0] = (sh, *to[0][1:])
        L = max(len(t[2]) for t in to); to = [(a, v, t.ljust(L, b'\0')) for a, v, t in to]; p, q = build(k, s.z(), to, ins * (how != 'coin'), (vin or how == 'coin') and s.cid(), vin + 30 * (how == 'coin'), 0, 2, em, x, e, w_, R.choice([0, None, None])); _, pl, _, _ = dec_ev(q); m = p['memo']
        if how in ('k', 'chg', 'fee', 'zeta'):
            if how == 'fee': p['kF'] = K.H('k', s.z(), Z)
            elif how == 'zeta': p['ze'][-1] = s.z()
            else: p['acts'][pl[-(how == 'chg')]][4] = K.H('k', s.z(), Z)
            p['memo'] = b''.join(want(k, p, [(a, t) for a, v, t in to], pl, x, False)[2])
        if how == 'flip' or R.random() < .15: i = R.choice([R.randrange(4), R.randrange(4, 16), R.randrange(16, 64), 64 + R.randrange(240), R.randrange(len(m))]) % len(m); p['memo'] = m[:i] + bytes([m[i] ^ 1 << R.randrange(8)]) + m[i + 1:]
        if how == 'cut': p['memo'] = R.choice([m[:-32], m + bytes(32), b'', m[:64] + R.choice(s.ver)[4]['memo'][64:]])
        return s.prove(s.press(w, p, q, False), R.randrange(3), back=R.randrange(2))
    def flags(s, cap=True, slow=True):
        [s.mine() for _ in range(Q.g + (2 * K.P.E + K.P.L + Q.M + Q.A) * Q.lazy * slow)]; line = s.tip.line[:len(s.tip.line) // Q.g * Q.g]; ch = [(b.ht, t, v[0], s.ap[a]) for b in line for t, v, a in zip(b.txs, b.wit, getattr(b, 'aps', []))]; fo = {x[2]: x[0] for x in s.adr}; G = collections.Counter(); win = {}; Fa = facts(line)
        for ht, t, p, a in ch:
            if a[0] and a[4] and not has('nu1'): m = t['memo'].rstrip(b'\0'); G['repeat'] += any(win.setdefault(g, ht_) != ht_ for ht_ in [t['A'][-1]] for g in {*sum(t['pairs'], ()), *t['A'], t['cmF'], *(m[i:i + 8] for i in range(4, len(m) - 7))})
        for w in list(s.snap)[1:]:
            k = ky(w); au = k['au']; d = derive(k, Fa); got = d['got']; sp = {K.ncm(au, x[3]) for ht, t, p, a in ch for x in p['acts'] if x[0] == 'sp' and p['au'] == au}; key = lambda d: (set(d['got']), {c for c in d['spent'] if not (Q.lazy and d['got'][c]['bat'])}, sorted(d['sent']), sorted(l['mk'] for l in d['lk']), sorted(b[1:] for b in d['bats']))
            G['strand' if s.burnt - {0} else 'miss'] += bool(collections.Counter(y + (ht,) for ht, t, p, a in ch if a[0] for y in a[3] if fo.get(y[0]) == w) - collections.Counter((z['fp'], z['n'][0], z['tx'], z['h']) for z in got.values()))
            for ht, t, p, a in ch:
                ins = [K.ncm(au, x[3]) in got for x in p['acts'] if x[0] == 'sp']
                if a[0] == w and (p['coin'] or any(ins)): G['chg'] += t['pairs'][dec_ev(a[2])[1][-1]][0] not in got; G['fee'] += t['cmF'] not in got and (all(ins) or p['w'] > p['cap'])
            G['unsound'] += any(c not in s.tip.leaf or K.ncm(au, z['n']) != c for c, z in got.items()); G['spent'] += d['spent'] != sp & set(got)
            G['view'] += set(s.sync(w, None, keep=False, key=ivk(k))['last']['got']) != {c for c, z in got.items() if z['fp']}
            o = derive(dict(ovk=k['ovk']), Fa); G['ovk'] += not set(d['sent']) <= set(o['sent']); G['sent'] += w not in s.burnt and sorted(y + (ht,) for ht, t, p, a in ch if a[0] == w for y in a[3]) != sorted(d['sent'])
            for i in {None, 0, 1, 2, *s.R.sample(range(len(s.snap[w])), min(6, len(s.snap[w])))}: st = s.sync(w, i, keep=False); G['stale'] += key(st['last'])[:3] != key(d)[:3] or key(st['last'])[4] != key(d)[4] or not st['whole']
        for w in list(s.snap)[1:] * cap:
            for a in range(len(s.adr))[-3:]:
                try: G['cap'] += s.mine([s.pay(w, None, [(a, 1, b'')], [], 9)]) != [True]; [s.mine() for _ in range(Q.g - 1)]
                except Fail as e: G['cap'] += 1; s.log.append(('cap', w, a, e))
        return +G
HOW = 'thin past xlie other noin plant plantfee own gift big coin k chg fee zeta flip cut'.split() + ['']
def trace(rs, n, host=True):
    s = World(rs); R = s.R; c = R.choice; [s.mine() for _ in range(Q.g - 1)]; s.mine([s.pay(w, 0, [], [], v) for w in range(3) for v in (500, 400, 300)]); [s.mine() for _ in range(Q.A + Q.g - 1)]; s.blks = s.blks[-1:]; h0 = s.tip.ht; s.lied = s.tip; s.ref = collections.Counter()
    for _ in range(n):
        k = c([0, 0, 0, 1, 2, None]); w = c([1, 2]); ws = [g for b in s.tip.line[-6:] for t in b.txs for q in t['pairs'] for g in q]; ids = [t['A'][-1] for b in s.tip.line[-6:] for t in b.txs]; on = c([None, 'lst', 'ent', 'look', 'row', 'file', 'hd']); o = c(s.ver)[4]
        lie = {} if R.random() < .6 else c([dict(tip=c(s.blks[-5:])), dict(drop=R.sample(ids, min(len(ids), c([1, 2]))), only=on), dict(add=[o]), dict(fake=[(c8(nn(o['A'][-1], 1)), o['memo'][64:72].ljust(8))]), dict(spoil=R.sample(ws, min(len(ws), 2)), only=on), dict(shift=1, only=on), dict(swap=R, only=c(['ent', 'row']), solo=c([0, 1])), dict(swap=R, only=on), dict(tip=c([s.tip, s.lied]), spoil=ws, at=s.tip.ht - c([0, 1, 2]), only=on), dict(fail=R.randrange(9)), dict(D=s.z()), dict(tip=s.fake(R.sample(range(len(s.ver))[-6:], 2))), dict(tip=s.lied), dict(tip=s.fake([v := c(range(len(s.ver))[-3:])]), drop=[s.ver[v][4]['A'][-1]], below=True, only=on)]); s.lied = lie.get('tip', s.lied)
        m = c(['issue', 'pay', 'pay', 'pay', 'pay', 'blind', 'sync', 'sync', 'mine', 'mine', 'mine', 'mine', 'mine', 'prove', c(['fork', 'idle', 'alien']), 'a', 'a'] + ['host'] * 3 * host); s.log.append((m, w, k, lie))
        to = lambda: [(a, R.randrange(1, 4), c([b'', bytes(32), R.randbytes(512)])) for a in R.choices(range(len(s.adr))[-3:], k=c([1, 1, 1, 2, 5]))]
        try:
            if m == 'issue' or not s.adr: s.issue(c([0, 1, 2, 2]), k)
            elif m in ('pay', 'blind'): s.pay(w, k, to(), *c([([0], 0), ([1], 0), ([2], 0), ([0, 1], 0), ([], 30), ([1], 9), ([0, -1], 0)]), lie, m == 'pay', x0=R.random() < .1)
            elif m == 'sync': s.sync(w, k, lie)
            elif m == 'mine': s.mine(R.sample(range(len(s.ver))[-c([3, 3, 8]):], c([1, 2, 3])), min(c([0] * 6 + [1, 2]), s.tip.ht - h0))
            elif m == 'prove': s.prove(c(range(len(s.ap))[-4:]), c([0, 1, 2]), lie, k=k)
            elif m == 'fork': s.tip = c(s.blks[-6:])
            elif m == 'idle': [s.mine() for _ in range(c([1, 2, 5, 9]))]
            elif m == 'alien': n0 = live(s.sync(w, k)['last'])[-2:]; p, ev = build(ky(w), s.z(), [], n0, 0, 0, sum(x[0] for x in n0), 0, 99, 0, None); p.update(memo=c([b'', R.randbytes(64)]), kF=s.z()); s.prove(s.press(0, p, ev, False), 0); s.burnt.add(w)
            else: u = s.hostile(w * (m == 'host'), to(), c(HOW), c([0, 0, 9])); s.mine([u] * c([0, 1, 1]))
        except (Fail, IndexError, ValueError) as e: s.log.append(repr(e)); s.ref['_' + m + ' ' + str(e)[:12]] += 1
    return s
def batch(a):
    mu, lo, hi, n, kw = a; small(**dict(kw, mu=(mu, *kw.get('mu', ())))); G = collections.Counter(); first = {}
    for rs in range(lo, hi):
        s = trace(rs, n, rs % 3 > 0); G.update('_thin' if dec_ev(s.ap[a][2])[3] else '_fat' for b in s.tip.line for a in getattr(b, 'aps', []) if s.ap[a][3]); f = s.flags(slow=not has('quick')); G.update(dict.fromkeys(f, 1)); G.update(s.ref if not mu else {}); [first.setdefault(x, rs) for x in f]
    return G, first
if __name__ == '__main__':
    import multiprocessing as mp
    with mp.Pool(int(os.environ.get('JOBS',1))) as P:
        for mu in sys.argv[4:] or ['']:
            G = collections.Counter(); first = {}
            for f, g in P.map(batch, [(mu, i, i + 5, int(sys.argv[2]), eval(sys.argv[3])) for i in range(0, int(sys.argv[1]), 5)]): G.update(f); [first.setdefault(x, y) for x, y in g.items()]
            print(mu or 'base', *sys.argv[1:4], dict(sorted(G.items())), first, flush=True)
