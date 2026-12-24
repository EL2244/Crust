"""A small model of the sealed layer of majority and helped Moulin, with copies, repeated draws and falls.

Run: python3 resets-adaptive-moulin-majority.py (about 25 minutes of processor time, spread over up to 8 processes)
1. A good party that is read later opens the recorded disclosure of a copy, and the secret follows. The messages are
   formed by formulas on one value, with no steps of a party. The test moulin_late_read in code/experiments/resets
   plays the move on the crate.
2. Exact count, over a small field, of round 2 of a key run when a changed ciphertext meets a later fall.
3. Exact count of padded sums at the place of a verdict, with falls.
4. The reduction, run against random schedules on a cut-down protocol: five old and three new parties, key generation,
   batches with audit, End and deposit, resharing, and phases in the clear and under pads. It knows only what the
   ideal-channel game shows it. After each fall, and for all parties at the end, the party's own code is run again on
   the programmed oracle and must give every value that was sent. Values are single field elements, and hashes, tags,
   streams and ML-KEM are tables of one oracle. Fallen parties keep to their code. The model has no approvals, clocks,
   complaints, handed tags, long openings or tag tests.
5. The terms of the bound.
"""
import hashlib, itertools, os, random, sys
from math import cosh, log, log2, sinh, sqrt
from collections import Counter
from functools import lru_cache
from multiprocessing import Pool
p = 2**61 - 1
class Broken(Exception): pass
class Drop(Exception): pass
class Oracle:
    def __init__(s, rng): s.t, s.rng = {}, rng
    def __call__(s, *pt):
        if pt not in s.t: s.t[pt] = s.rng.randrange(p)
        return s.t[pt]
    def set(s, v, *pt):
        if s.t.setdefault(pt, v % p) != v % p: raise Broken('overwrite ' + pt[0])
OLD, NEW, F = (1, 2, 3, 4, 5), (6, 7, 8), {1: 2, 6: 1}
x_of = lambda i: i if i < 6 else i - 5
@lru_cache(None)
def weights(xs, x):
    out = []
    for a in xs:
        w = 1
        for b in xs:
            if b != a: w = w * (x - b) * pow(a - b, -1, p) % p
        out.append(w)
    return out
def lag(pts, x): return sum(w * y for w, (_, y) in zip(weights(tuple(a for a, _ in pts), x), pts)) % p
@lru_cache(None)
def L(i, G): return lag([(x_of(j), int(j == i)) for j in G], 0)
def fit(G, vals):
    d = F[G[0]]; pts = [(x_of(j), v) for j, v in zip(G, vals)]
    if any(lag(pts[:d + 1], a) != y for a, y in pts[d + 1:]): raise Drop('fit')
    return lag(pts[:d + 1], 0)
DEALS = {'kg': [(OLD, v) for v in ('a', 's', 'mk', 'g', 'b')],
         'bt': [(OLD, v) for v in ('a', 'x0', 'x1', 'sh', 'y0', 'y1', 'a1', 'a2', 'a3', 'g', 'b')],
         'rs': [(OLD, 'g'), (OLD, 'b'), (NEW, 'kh'), (NEW, 'bh')]}
RUNPADS = {'kg': ['sq'], 'bt': ['sq', 'r0', 'r1'], 'rs': []}
RIDPADS = {'kg': ['cP', 'cq'], 'bt': [(t, j) for t in (0, 1) for j in (1, 2, 3)], 'rs': ['k', 'b']}
def parties(kind): return OLD + NEW if kind == 'rs' else OLD
def taggers(kind, r): return NEW if kind == 'rs' and r == 7 else parties(kind)
def last(task): return {'kg': 9, 'rs': 7, 'bt': 9 if task[-1] == 'helped' else 8}[task[0]]
def signers(task): return (1, 2, 3) if task[-1] == 'helped' else OLD
COMMIT, WRITE = {'kg': 6, 'bt': 7, 'rs': 3}, {'kg': 8, 'rs': 6, 'bt': 8}
def echo(kind, r):  # senders, receivers
    if kind == 'rs': return {3: (OLD + NEW,) * 2, 5: (OLD, OLD + NEW), 6: (OLD + NEW, NEW), 7: (NEW, NEW)}.get(r)
    return (OLD, OLD) if r in {'kg': (3, 5, 6, 8, 9), 'bt': (3, 6, 7, 8)}[kind] else None
@lru_cache(None)
def followers(i, G):
    k = G.index(i) + 1 if i in G else OLD.index(i) + 1
    return [G[(k + n) % len(G)] for n in range(F[G[0]] + 1)]
def labels(kind, i, j):
    st = [(w, a, b, v) for G, v in DEALS[kind] for a, b in ((i, j), (j, i)) if a in OLD and b in G
          for w in ('point', 'deal')]
    both = i in OLD and j in OLD
    return st + [('pad', n) for n in RUNPADS[kind] if both], [n for n in RIDPADS[kind] if both]
def poly(i, G, v, E, x): return lag([(x_of(j), E.st(j, ('point', i, j, v))) for j in followers(i, G)], x)
def deal(kind, i, E):
    return tuple(((j, v), (poly(i, G, v, E, x_of(j)) + E.st(j, ('deal', i, j, v))) % p) for G, v in DEALS[kind]
                 for j in G if i in OLD and j != i and j not in followers(i, G))
def shares(kind, i, E, entries):
    out = {}
    for G, v in DEALS[kind]:
        if i in G:
            out[v] = sum(poly(i, G, v, E, x_of(i)) if d == i else E.st(d, ('point', d, i, v)) if i in followers(d, G)
                         else entries[(d, v)] - E.st(d, ('deal', d, i, v)) for d in OLD) % p
        elif i in OLD: out['part' + v] = poly(i, G, v, E, 0)
    return out
def padsum(i, G, fn): return sum(fn(j) if i < j else -fn(j) for j in G if j != i)
def inner(task, i, r, E, hist):
    """The message of round r >= 3 without tags: (entry of an echo or a list, other values). hist[k] answers round k + 2."""
    kind = task[0]; h = shares(kind, i, E, dict(hist[0][1])); old = i in OLD
    rp = lambda n: padsum(i, OLD, lambda j: E.st(j, ('pad', n))); ip = lambda n: padsum(i, OLD, lambda j: E.pad(j, n))
    c = lambda k: hist[k - 2][0]; m = lambda *v: tuple(z % p for z in v)
    if kind == 'kg':
        if r == 3: return (), m(L(i, OLD) * h['a'] ** 2 + rp('sq'))
        if r == 4: return m(h['g']), ()
        if r == 5: g = fit(OLD, [e[0] for e in c(4)]); return m(h['b'] + g * h['a'] + g**2 * h['s'] + g**3 * h['mk']), ()
        if r == 7: w = E.integer(); return (), m(L(i, OLD) * h['s'] - w + ip('cP'), w - L(i, OLD) * h['mk'] + ip('cq'))
        if r == 8: return m(h['a']), ()
        return (), ()
    if kind == 'bt':
        if r == 3: return (), m(L(i, OLD) * h['a'] ** 2 + rp('sq'), *[L(i, OLD) * h['x%d' % t] + E.dither(t) + rp('r%d' % t) for t in (0, 1)])
        if r == 4: return (), (E.audit(c(3)[1][-1] % 2),)
        if r == 5: return m(h['g']), ()
        if r == 6:
            g = fit(OLD, [e[0] for e in c(5)])
            return m(h['b'] + sum(g**(n + 1) * h[v] for n, (_, v) in enumerate(DEALS['bt'][:-2]))), ()
        if r == 8: return m(E.record() - h['sh']), ()
        if r == 9: return (), (() if i in signers(task) else terms(i, h, ip))
        return (), ()
    if r == 4: return (), (m(L(i, OLD) * E.record() - h['partkh'] + ip('k'), L(i, OLD) * h['b'] - h['partbh'] + ip('b')) if old else ())
    if r == 5: return (m(h['g']) if old else ()), ()
    if r == 6:
        g = fit(OLD, [e[0] for e in c(5)[0]]); return m(h['b'] + g * E.record() if old else h['bh'] + g * h['kh']), ()
    return (), ()
def terms(i, h, ip): return tuple((L(i, OLD) * h['a%d' % j] * h['y%d' % t] + ip((t, j))) % p for t, j in RIDPADS['bt'])
def listed(kind, r): return {'kg': (4,), 'bt': (5,), 'rs': ()}[kind].count(r) > 0
def test(task, i, r, com, own, hist):
    """Own, Fit and the named tests on the inner common part of the reply to round r. Auth is the caller's."""
    kind = task[0]; ec = echo(kind, r)
    if listed(kind, r):
        if com[i - 1] != own: raise Drop('own')
        fit(OLD, [e[0] for e in com])
    elif ec:
        ent = dict(zip(ec[0], com[0]))
        if i in ent and ent[i] != own: raise Drop('own')
        vals = [fit(G, [ent[j][0] for j in G]) for G in (OLD, NEW) if G[0] in ent and ent[G[0]]]
        if kind == 'rs' and r == 6:
            g = fit(OLD, [e[0] for e in hist[3][0][0]]); d, db = hist[2][0][1]
            if (vals[0] - vals[1] - db - g * d) % p: raise Drop('agree')
def output(task, i, E, hist):
    h = shares(task[0], i, E, dict(hist[0][1]))
    if task[0] == 'kg': return h['s']
    if task[0] == 'rs': return (h['kh'] + hist[2][0][1][0]) % p
    return dict(h, s=E.record(), term=dict(zip(RIDPADS['bt'], terms(i, h, lambda n: padsum(i, OLD, lambda j: E.pad(j, n))))))
def online(task, i, ph, r, o, rep):
    """Values of round r of a phase (kind, attempt, message), by place."""
    kind, t, M = ph[:3]; y, W = o['y%d' % t], signers(task)
    if kind == 'six': return y if r == 2 else (y + (M + 2) * o['s']) % p
    if r == 1: return {0: L(i, W) * y % p}
    if r == 2: return {j: (o['term'][(t, j)] - rep[0][0] * L(i, W) * o['a%d' % j]) % p for j in W}
    return {0: L(i, W) * (y + (M + 2) * o['s']) % p}

# ---- the layered form on bytes. A process keeps the log of its inputs and outputs.
def newpair(kind, i, j): return kind == 'kg' or (kind == 'rs' and max(i, j) > 5)
class World:
    def __init__(s, rng): s.O, s.rng, s.reg, s.fallen, s.real = Oracle(rng), rng, {}, set(), {}
    def enc(s, j, m): ct = s.O('ct', j, m); s.reg[(j, ct)] = m; return ct
    def dec(s, j, ct): return s.O('K', j, s.reg[(j, ct)]) if (j, ct) in s.reg else s.O('rej', j, ct)
    def pair(s, a, b, ab, ba):  # ab is the ciphertext from a to b
        ctx = (ab, ba) if a < b else (ba, ab)
        return (s.O('pair', s.dec(b, ab), a, b, ctx) + s.O('pair', s.dec(a, ba), b, a, ctx)) % p
def context(kind, rid, hist):  # the pads of a deposit also read the opened s - mask
    return (rid, fit(OLD, [e[0] for e in hist[6][0][0]])) if kind == 'bt' and len(hist) > 6 else rid
class RealE:
    def __init__(s, O, keys, rid, sv, ths, hist, rec, kind):
        s.O, s.k, s.rid, s.sv, s.ths, s.rec, s.ctx = O, keys, rid, sv, ths, rec, context(kind, rid, hist)
        s.salt = hist[0][0][1] if hist else None
    def rk(s, j): return s.O('run', s.k[j], s.rid)
    def st(s, j, lab): return s.O('st', s.rk(j), lab)
    def pad(s, j, n): return s.O('pad', s.k[j], s.ctx, n)
    def audit(s, t): return s.O('seed', s.sv, s.ths[0], t)
    def dither(s, t): return s.O('dith', s.audit(t), s.rid, s.salt)
    def integer(s): return s.O('int', s.sv, s.ths[5])
    def record(s): return s.rec
class Zero:
    st = pad = lambda s, *a: 1
    audit = dither = integer = record = lambda s, *a: 1
class Proc:
    """Honest code. B is None for a true run, and else the reduction, which fills in all that reads a secret."""
    def __init__(s, w, i, store, B=None, hook=None):
        s.w, s.O, s.i, s.store, s.store0, s.B, s.hook = w, w.O, i, dict(store), dict(store), B, hook
        s.log, s.live, s.hist, s.ths, s.ph, s.used, s.ready, s.r = [], True, [], [], {}, set(), False, 0
    def copy(s):
        c = Proc(s.w, s.i, s.store, s.B); d = dict(s.__dict__)
        for k in ('log', 'hist', 'ths'): d[k] = list(d[k])
        d.update(store=dict(s.store), used=set(s.used), ph={k: dict(v, rep=list(v['rep'])) for k, v in s.ph.items()})
        c.__dict__.update(d); return c
    def step(s, *inp):
        try: out = getattr(s, inp[0])(*inp[1:])
        except Drop as e: s.live, out = False, None
        s.log.append((inp, out)); return out
    def E(s):
        rec = s.w.real.get((s.i, s.task[1])) if s.task[0] != 'kg' else None
        return RealE(s.O, s.keys, s.rid, s.sv, s.ths, s.hist, rec, s.kind)
    def start(s, task, src):
        s.task, s.kind, i, O = task, task[0], s.i, s.O
        if s.kind != 'kg' and i in OLD and task[1] not in s.store: raise Drop('admit')
        d = O('draw', i, src); s.nonce, s.sv, s.r = O('nonce', d), O('sv', d), 1
        s.cts = {j: s.w.enc(j, O('coin', s.sv, task, i, j)) for j in parties(s.kind) if j != i and newpair(s.kind, i, j)}
        if s.B: s.B.draws[(i, s.nonce)] = s.sv
        return s.nonce, tuple(sorted(s.cts.items()))
    def reply(s, com, priv, lst):
        i, O, r, kind, P = s.i, s.O, s.r, s.kind, parties(s.kind)
        if lst[P.index(i)] != O('hp', priv): raise Drop('list')
        if r == 1:
            if com[P.index(i)] != s.nonce: raise Drop('own')
            s.rid = O('rid', s.task, com); s.nonces = com; s.ths = [O('th', s.rid, com, lst)]; s.got = dict(priv); s.r = 2
            s.keys = {j: s.w.pair(i, j, s.cts[j], s.got[j]) if j in s.cts else s.store[s.task[1]][j] for j in P if j != i}
            E = s.E(); out = s.B.round2(s) if s.B else deal(kind, i, E)
            return out, (tuple(O('h', E.rk(j)) for j in s.keys) + tuple(O('h', E.audit(t)) for t in (0, 1)) if kind == 'bt' else ())
        th = s.ths[-1]; inn = priv
        if r >= 3:
            inn, tot = priv
            if tot != s.expect('view', th, r): raise Drop('sum')
            own = s.B.opened[(i, th)][0] if s.B else s.own
            s.auth(echo(kind, r), th, com, inn); test(s.task, i, r, com, own, s.hist); inn = ()
        s.hist.append((com, inn)); s.ths.append(O('th', th, com, lst)); s.r = r + 1
        if s.B: s.B.passed(s, r)
        if r == WRITE[kind] and kind != 'bt':
            s.store[s.ths[-1]] = {j: k for j, k in s.keys.items() if (j in OLD) == (i in OLD)}
            if not s.B: s.w.real[(i, s.ths[-1])] = output(s.task, i, s.E(), s.hist)
        if r == 8 and kind == 'bt':
            s.ready = True
            if not s.B: s.out = output(s.task, i, s.E(), s.hist)
        return s.send(r + 1) if r < last(s.task) else 'done'
    def auth(s, ec, th, com, tags):
        if ec and s.i in ec[1]:
            for j, e in zip(ec[0], com[0]):
                if j != s.i and dict(tags).get(j) != s.O('echo', s.keys[j], j, s.i, th, e): raise Drop('auth')
    def expect(s, lab, ctx, r): return sum(s.O(lab, s.keys[j], j, s.i, ctx) for j in taggers(s.kind, r) if j != s.i) % p
    def body(s, r, msg):
        ec, th = echo(s.kind, r), s.ths[r - 2]
        tags = [s.O('echo', s.keys[j], s.i, j, th, msg[0]) for j in ec[1] if j != s.i] if ec and s.i in ec[0] else []
        return (0,) + msg[0] + msg[1] + tuple(tags)
    def seal(s, lab, ctx, key, vec):
        if s.hook: s.hook('seal', (lab, ctx, s.i, key), vec)
        return tuple((v + s.O(lab, ctx, s.i, key, n)) % p for n, v in enumerate(vec))
    def send(s, r):
        i, th = s.i, s.ths[-1]; key = s.expect('view', th, r); T = [j for j in taggers(s.kind, r) if j != i]
        tags = {j: s.O('view', s.keys[j], i, j, th) for j in T}
        if s.B: c = s.B.sealed(s, r, key, tags)
        else: msg = inner(s.task, i, r, s.E(), s.hist); s.own = msg[0]; c = s.seal('seal', th, key, s.body(r, msg))
        lastm = (s.kind, r) == ('bt', 9) or (s.kind == 'rs' and r == 6 and i in OLD)
        if lastm and not (s.kind == 'bt' and i in signers(s.task)): s.leaves = True
        return c, tags, tuple(s.O('ht', th, j, i, s.O('view', s.keys[j], j, i, th)) for j in T if lastm)
    def end(s):
        if s.kind != 'bt' or not 2 <= s.r < COMMIT['bt']: raise Drop('nothing')
        E = s.E(); key = s.expect('failed', s.rid, 3); vec = (0,) + tuple(E.rk(j) for j in s.keys) + (E.audit(0), E.audit(1))
        tags = {j: s.O('failed', s.keys[j], s.i, j, s.rid) for j in s.keys}; s.live = False
        return (s.B.disclose(s, key, vec, tags) if s.B else s.seal('dseal', s.rid, key, vec)), tags
    def begin(s, ph):
        if ph[1] in s.used: raise Drop('fresh')
        s.used.add(ph[1]); s.ph[ph] = dict(th=s.O('ph', s.ths[7], ph), rep=[], r=1, on=True); return s.psend(ph)
    def psend(s, ph):
        f, i = s.ph[ph], s.i; th, r = f['th'], f['r']
        if ph[0] == 'six':
            e = () if r == 1 else (s.B.six(s, ph) if s.B else online(s.task, i, ph, r, s.out, f['rep']),)
            f['own'] = e; f['on'] = r < 3
            return e, ({j: s.O('echo', s.keys[j], i, j, th, e) for j in s.keys} if r < 3 else {})
        f['on'] = r < 3
        if s.B: return s.B.four(s, ph)
        v = online(s.task, i, ph, r, s.out, f['rep'])
        if s.hook: return s.hook('four', (th, i, r), v)
        m = {n: (x + padsum(i, signers(s.task), lambda j: s.O('pad4', s.keys[j], th, n))) % p for n, x in v.items()}
        if r == 2: f['kept'], m[i] = m[i], 0
        return m
    def preply(s, ph, com, tags):
        f = s.ph[ph]; r = f['r']; ok = True
        if ph[0] == 'six':
            s.auth((OLD, OLD), f['th'], (com,), tags)
            if com[s.i - 1] != f['own']: raise Drop('own')
            if r == 2: fit(OLD, [e[0] for e in com])
        elif r == 2:
            ok = s.B.verdict(s, ph, com) if s.B else s.hook('verdict', None, None) if s.hook else (dict(com)[s.i] + f['kept']) % p == 0
        f['rep'].append(com); f['last'], f['th'], f['r'] = f['th'], s.O('th', f['th'], com), r + 1
        if not ok: f['on'] = False; return 'zeros'
        return s.psend(ph)

# ---- the ideal-channel game with falls and late naming
class Base:
    def __init__(s, rng): s.rng, s.run, s.edge, s.rec, s.fallen, s.ended, s.at = rng, {}, {}, {}, set(), set(), {}
    def draw(s, *k):
        if k not in s.edge: s.edge[k] = s.rng.randrange(p)
        return s.edge[k]
    def e(s, rid, i, j, lab): return 0 if {i, j} & s.at[rid] else s.draw(rid, min(i, j), max(i, j), lab)
    def show(s, rid, i, j, lab):
        if not ({i, j} & s.fallen or (rid in s.ended and lab[0] != 'P')): raise Broken('peek')
        return s.e(rid, i, j, lab)
    def bytes(s, rid, i, *k):  # a dither (k = pair) or an integer, once drawn, at a fall, at End or in the audit
        R = s.run[(i, rid)]; audited = k and 4 in R['sent'] and k[0] == R['hist'][1][0][1][-1] % 2
        if not (i in s.fallen or (k and rid in s.ended) or audited): raise Broken('peek')
        return s.edge[('d' if k else 'w', rid, i) + k]
    def E(s, i, rid):
        R, b = s.run[(i, rid)], s
        class E:
            def st(_, j, lab): return (b.e(rid, i, j, lab) + R['shift'].get(j, lambda l: 0)(lab)) % p
            def pad(_, j, n): return _.st(j, ('P', n))
            def dither(_, t): return b.draw('d', rid, i, t)
            audit = dither
            def integer(_): return b.draw('w', rid, i)
            def record(_): return b.rec[(R['src'], i)]
        return E()
    def start(s, rid, task, src, named):
        s.at[rid] = frozenset(s.fallen)
        for i in parties(task[0]):
            if i in s.fallen: continue
            if src and i in OLD and (src, i) not in s.rec: raise Broken('no record')
            s.run[(i, rid)] = R = dict(task=task, src=src, hist=[], shift=named(i), sent={}, ph={}, used=set())
            R['sent'][2] = deal(task[0], i, s.E(i, rid))
    def feed(s, i, rid, hist, shift=None):
        R = s.run[(i, rid)]; n = len(hist); r = n + 1; task = R['task']; com = [h[0] for h in hist]
        if i in s.fallen or rid in s.ended: raise Broken('feed to a closed run')
        if [h[0] for h in R['hist'][:n]] == com and len(R['hist']) >= n: return
        if [h[0] for h in R['hist']] != com[:-1]: raise Broken('order')
        if r == 2: R['shift'] = {**R['shift'], **(shift or {})}
        else:
            ec = echo(task[0], r)
            for j, e in zip(ec[0], com[-1][0]) if ec and i in ec[1] else ():
                Q = s.run.get((j, rid))
                if j not in s.fallen and ([h[0] for h in Q['hist'][:n - 1]] != com[:-1] or Q['sent'].get(r, (None,))[0] != e): raise Broken('tag')
            try: test(task, i, r, com[-1], R['sent'][r][0], R['hist'])
            except Drop as x: raise Broken('base refused ' + str(x))
        R['hist'].append(hist[-1] if r == 2 else (com[-1], ())); E = s.E(i, rid)
        if r == WRITE[task[0]]:
            o = output(task, i, E, R['hist'])
            if task[0] == 'bt': R['out'] = o
            else: s.rec[(rid, i)] = o
        if r < last(task): R['sent'][r + 1] = inner(task, i, r + 1, E, R['hist'])
    def end(s, rid):
        for (i, d), R in s.run.items():
            if d == rid and i not in s.fallen and len(R['hist']) + 2 >= COMMIT['bt']: raise Broken('end after committed')
        s.ended.add(rid)
    def phase(s, i, rid, ph, rep):
        R = s.run[(i, rid)]
        if 'out' not in R: raise Broken('not ready')
        if ph not in R['ph']:
            if ph[1] in R['used'] or rep: raise Broken('attempt')
            R['used'].add(ph[1]); R['ph'][ph] = dict(rep=None, sent={})
        f = R['ph'][ph]; n = len(rep)
        if f['rep'] is not None and len(f['rep']) >= n and f['rep'][:n] == rep: return f['sent'][n]
        if n and f['rep'] != rep[:-1]: raise Broken('phase order')
        f['rep'] = list(rep)
        if ph[0] == 'six': f['sent'][n] = online(R['task'], i, ph, n + 2, R['out'], rep); return f['sent'][n]
        if n == 2 and (dict(rep[1])[i] + f['kept']) % p: raise Broken('base verdict')
        v = online(R['task'], i, ph, n + 1, R['out'], rep); ctx = (rid, ph, tuple(rep))
        pad = lambda j, k: 0 if j in s.fallen and (ctx, min(i, j), max(i, j), k) not in s.edge else s.draw(ctx, min(i, j), max(i, j), k)
        m = {k: (x + padsum(i, signers(R['task']), lambda j: pad(j, k))) % p for k, x in v.items()}
        if n == 1: f['kept'] = m.pop(i)
        f['sent'][n] = m; return m
    def show4(s, ctx, i, j, k):
        if not {i, j} & s.fallen: raise Broken('peek')
        return s.edge.get((ctx, min(i, j), max(i, j), k), 0)

# ---- the reduction
sg = lambda i, j: 1 if i < j else -1
class Red:
    def __init__(s, w, ghost, ctl):
        s.w, s.O, s.rng, s.base, s.ghost, s.ctl = w, w.O, w.rng, Base(w.rng), ghost, ctl
        s.draws, s.opened, s.pend, s.left, s.formed, s.u, s.kind, s.names, s.chain = {}, {}, {}, {}, {}, {}, {}, {}, {}
        s.dp, s.ip, s.ds, s.fr, s.procs, s.stat, s.here, s.dep = {}, {}, {}, {}, [], Counter(), {}, {}
    def up(s, G): return [j for j in G if j not in s.w.fallen]
    def val(s, rid, key, lab): return s.O('pad', key, rid, lab[1]) if lab[0] == 'P' else s.O('st', s.O('run', key, rid), lab)
    def uu(s, *k): return s.u.setdefault(k, s.rng.randrange(p))
    def shift(s, rid, i, j, key):
        if j in s.w.fallen: return lambda lab: s.val(rid, key, lab) - s.base.show(rid, i, j, lab)
        return lambda lab: s.uu(rid, i, j, key, lab) if s.formed.get((rid, i, j, key)) else 0
    def round2(s, P):
        rid, task, kind, i = P.rid, P.task, P.kind, P.i
        if rid not in s.kind:
            s.kind[rid] = kind; src = s.names[task[1]] if kind != 'kg' else None
            named = lambda a: {c: (lambda lab, k=s.chain[(src, a)][c]: 0 if lab[0] == 'P' else s.val(rid, k, lab)) for c in OLD if c in s.w.fallen} if kind == 'bt' else {}
            s.base.start(rid, task, src, named)
            for a, b in itertools.combinations(s.up(OLD), 2) if kind != 'kg' and 'late run keys' not in s.ctl else ():
                s.formed[(rid, a, b, s.chain[(src, a)][b])] = False
        for j in s.up(P.keys):
            if j in P.cts:
                sv = s.draws.get((j, P.nonces[parties(kind).index(j)]))
                s.formed.setdefault((rid, i, j, P.keys[j]), sv is None or P.got[j] != s.w.enc(i, s.O('coin', sv, task, j, i)))
            else: s.formed.setdefault((rid, min(i, j), max(i, j), P.keys[j]), False)
        y = s.base.run[(i, rid)]['sent'][2]
        if kind == 'bt': return y
        class U:
            def st(_, j, lab): return s.shift(rid, i, j, P.keys[j])(lab)
        return tuple((k, (a + b) % p) for (k, a), (_, b) in zip(y, deal(kind, i, U())))
    def out(s, lab, ctx, P, r):
        return all(s.O(lab, P.keys[j], j, P.i, ctx) in s.left.get((lab, j, P.i, ctx), ()) for j in s.up(taggers(P.kind, r)) if j != P.i)
    def leave(s, lab, i, ctx, tags):
        for j, t in tags.items(): s.left.setdefault((lab, i, j, ctx), set()).add(t)
    def sealed(s, P, r, key, tags):
        th = P.ths[-1]; s.leave('view', P.i, th, tags)
        if (P.i, th) not in s.pend:
            s.pend[(P.i, th)] = R = dict(P=P.copy(), r=r, key=key, c=None); s.here.setdefault(th, []).append((P.i, th))
            if s.out('view', th, P, r): R['c'] = P.seal('seal', th, key, s.open(R))
            else: R['c'] = tuple(s.rng.randrange(p) for _ in P.body(r, inner(P.task, P.i, r, Zero(), P.hist)))
        s.release(th); return s.pend[(P.i, th)]['c']
    def dith(s, i, rid, ts):
        if (i, rid) in s.dp and 'fresh dither' not in s.ctl:
            sv, th, salt = s.dp[(i, rid)]
            for t in ts: s.O.set(s.base.bytes(rid, i, t), 'dith', s.O('seed', sv, th, t), rid, salt)
    def open(s, R):
        P, r = R['P'], R['r']; i, rid, th = P.i, P.rid, P.ths[-1]
        if rid in s.base.ended: msg = inner(P.task, i, r, P.E(), P.hist)
        else:
            sh = {c: s.shift(rid, i, c, P.keys[c]) for c in P.keys if c in s.w.fallen} if P.kind != 'bt' else None
            if sh and r == 3:
                late = [c for c in sh if s.formed.get((rid, i, c, P.keys[c]))]; s.stat['late shift named'] += len(late)
                if 'no late shift' in s.ctl: sh = {c: f for c, f in sh.items() if c not in late}
            s.base.feed(i, rid, P.hist, sh); msg = s.base.run[(i, rid)]['sent'][r]
            if (P.kind, r) == ('bt', 3): s.dp.setdefault((i, rid), (P.sv, P.ths[0], P.hist[0][0][1]))
            if (P.kind, r) == ('bt', 9): msg = (), tuple((v + s.delta(rid, i, n)) % p for v, n in zip(msg[1], RIDPADS['bt']))
            if (P.kind, r) == ('kg', 7): s.ip.setdefault((i, rid), (P.sv, th))
            if (P.kind, r) == ('bt', 4): t = P.hist[1][0][1][-1] % 2; s.dith(i, rid, [t]); msg = (), (P.E().audit(t),)
        s.opened[(i, th)] = msg; vec = P.body(r, msg)
        for n, (c, v) in enumerate(zip(R['c'] or (), vec)): s.O.set(c - v, 'seal', th, i, R['key'], n)
        return vec
    def release(s, at=None):  # a step can open only its own node, and a fall any node
        for i, th in s.here.get(at, ()) if at else list(s.pend):
            R = s.pend[(i, th)]
            if i not in s.w.fallen and (i, th) not in s.opened and s.out('view', th, R['P'], R['r']): s.open(R); s.stat['opened'] += 1
        for (i, rid), D in s.ds.items():
            if i not in s.w.fallen and not D['open'] and s.out('failed', rid, D['P'], 3): s.dopen(i, rid, D)
    def dopen(s, i, rid, D):
        D['open'] = True
        if i not in s.w.fallen and rid not in s.base.ended:
            s.base.end(rid); s.program(lambda d, a, b: d == rid, False); s.stat['ended'] += 1
            for j in s.up(OLD): s.dith(j, rid, (0, 1))
        for n, v in enumerate(D['st'] or ()): s.O.set(v, 'dseal', rid, i, D['key'], n)
    def disclose(s, P, key, vec, tags):
        s.leave('failed', P.i, P.rid, tags)
        if (P.i, P.rid) not in s.ds:
            s.ds[(P.i, P.rid)] = D = dict(P=P.copy(), key=key, open=False, st=None)
            if s.out('failed', P.rid, P, 3): s.dopen(P.i, P.rid, D); D['st'] = [s.O('dseal', P.rid, P.i, key, n) for n in range(len(vec))]
            else: D['st'] = [s.rng.randrange(p) for _ in vec]
        s.release(P.rid); return tuple((a + b) % p for a, b in zip(vec, s.ds[(P.i, P.rid)]['st']))
    def program(s, pick, pads):
        for (rid, a, b, key), changed in s.formed.items():
            if not pick(rid, a, b): continue
            st, pd = labels(s.kind[rid], a, b); ctx = rid
            if s.kind[rid] == 'bt':
                ctx, gone = s.dep.get(rid, (None, None))
                if ctx is None or {a, b} & gone: pd = []
            for lab in st + ([('P', n) for n in pd] if pads else []):
                v = s.base.show(rid, a, b, lab) + (s.uu(rid, a, b, key, lab) if changed else 0)
                if lab[0] == 'P': s.O.set(v, 'pad', key, ctx, lab[1])
                else: s.O.set(v, 'st', s.O('run', key, rid), lab)
    def passed(s, P, r):
        rid = P.rid
        if rid in s.base.ended:
            if r >= COMMIT['bt']: raise Broken('pass after a disclosure')
            return
        if r == WRITE[P.kind]:
            for k in s.up(NEW if P.kind == 'rs' else OLD):
                s.base.feed(k, rid, P.hist); s.chain.setdefault((rid, k), s.pend[(k, P.ths[-2])]['P'].keys)
            if P.kind == 'bt': s.dep.setdefault(rid, (context('bt', rid, P.hist), frozenset(s.w.fallen)))
            s.names[P.ths[-1]] = rid; s.stat['stored or ready ' + P.kind] += 1
        elif r == last(P.task): s.base.feed(P.i, rid, P.hist); s.stat['reported'] += 1
    def six(s, P, ph):
        f = P.ph[ph]; q = ph + (P.ths[7],)
        for k in s.up(OLD) if f['r'] == 2 else (): s.base.phase(k, P.rid, q, [])
        s.stat['six rounds, last message'] += f['r'] == 3
        return s.base.phase(P.i, P.rid, q, f['rep'][1:])
    def known(s, X, th, H, n): return sum(sg(k, c) * s.O('pad4', X['keys'][k][c], th, n) for k in H for c in X['W'] if c in X['was'])
    def delta(s, rid, k, n):  # true pads of a deposit less base pads, toward parties that fell before its context stood
        ctx, gone = s.dep[rid]
        if 'no deposit shift' in s.ctl: return 0
        return sum(sg(k, c) * (s.O('pad', s.chain[(rid, k)][c], ctx, n) - s.base.show(rid, k, c, ('P', n))) for c in OLD if c in gone)
    def moved(s, X, c, j):  # what turns the true term of a fallen holder into its term in the base game
        g, n = s.ghost(c, X['q'][3]), (X['q'][1], j); o = L(c, OLD) * g['a%d' % j] * g['y%d' % n[0]] - g['term'][n]
        return o + sum(sg(c, l) * s.base.show(X['rid'], c, l, ('P', n)) for l in s.up(OLD))
    def helpers(s, X, j, base=False):
        n = (X['q'][1], j)
        return sum(dict(zip(RIDPADS['bt'], s.base.run[(h, X['rid'])]['sent'][9][1]))[n] + (0 if base else s.delta(X['rid'], h, n))
                   if h not in s.w.fallen else s.ghost(h, X['q'][3])['term'][n] + (s.moved(X, h, j) if base else 0) for h in (4, 5))
    def gv(s, X, c, r, rep): return online(X['task'], c, X['q'], r, s.ghost(c, X['q'][3]), rep)
    def close(s, th):
        X = s.fr[th]; H = s.up(X['W']); rep = list(X['rep'][:1])
        if X['r'] == 3:
            Y = s.fr[X['prev']]; new = dict(X['rep'][1])
            if 'b' not in Y: raise Broken('phase order')
            for j in H:
                new[j] = (sum(Y['b'][k][j] for k in H if k != j) + s.helpers(X, j, True) + sum(s.gv(X, c, 2, rep)[j] + s.moved(X, c, j) + sum(
                    sg(c, k) * s.base.show4(Y['ctx'], c, k, j) for k in H) for c in X['W'] if c not in H)) % p
            rep.append(tuple(sorted(new.items())))
        X['b'] = {k: s.base.phase(k, X['rid'], X['q'], rep) for k in H}; X['ctx'] = (X['rid'], X['q'], tuple(rep))
        if X['r'] == 1: X['total'] = (sum(m[0] for m in X['b'].values()) + sum(s.gv(X, c, 1, rep)[0] for c in X['W'] if c not in H)) % p
        s.stat['closed, round %d' % X['r']] += 1
    def sigma(s, X, H, n): return sum(X['b'][k][n] + (s.delta(X['rid'], k, (X['q'][1], n)) if X['r'] == 2 else 0) - sum(sg(k, c) * s.base.show4(X['ctx'], k, c, n) for c in X['W'] if c not in H) for k in H)
    def four(s, P, ph):
        f, i = P.ph[ph], P.i; th, r, W = f['th'], f['r'], signers(P.task)
        X = s.fr.setdefault(th, dict(rid=P.rid, q=ph + (P.ths[7],), r=r, rep=list(f['rep']), prev=f.get('last'), task=P.task, W=W, m={}, keys={}))
        if i not in X['m']:
            X['keys'][i] = P.keys; H = s.up(W); m = {n: s.rng.randrange(p) for n in (W if r == 2 else (0,))}
            if all(k in X['m'] for k in H if k != i):
                s.close(th); X['was'] = set(s.w.fallen)
                for n in m:
                    if n not in H: m[n] = (s.sigma(X, H, n) + s.known(X, th, H, n) - sum(X['m'][k][n] for k in H if k != i)) % p
            if r == 2: m[i] = 0
            X['m'][i] = m
        return X['m'][i]
    def verdict(s, P, ph, com):
        f, i = P.ph[ph], P.i; X = s.fr[f['th']]
        if 'b' not in X or X['rep'][0][0] != s.fr[X['prev']].get('total'): return False
        t = s.helpers(X, i) + sum(X['m'][k][i] if k in X['m'] else s.gv(X, k, 2, X['rep'])[i] + sum(
            sg(k, l) * s.O('pad4', P.keys[k] if l == i else s.ghost(k, X['q'][3])['keys'][l], f['th'], i) for l in X['W'] if l != k) for k in X['W'] if k != i)
        return dict(com)[i] == t % p
    def replay(s, who, vals=None):
        for P in [P for P in s.procs if P.i in who]:
            cur = [None]
            def hook(what, a, v):
                if what == 'verdict': return cur[0] != 'zeros'
                if what == 'four': vals[a[:2]] = v; return cur[0]
                for n, (c, z) in enumerate(zip(cur[0][0], v)): s.O.set(c - z, *a, n)
            R = Proc(s.w, P.i, P.store0, None, hook if vals is not None else None)
            for inp, out in P.log:
                cur[0] = out
                if inp[0] == 'load': R.store = dict(inp[1]); continue
                if R.step(*inp) != out and vals is None: raise Broken('replay differs')
                s.stat['steps replayed'] += vals is None
    def own(s, who):
        s.program(lambda d, a, b: a in who or b in who, True)
        for (i, rid) in s.dp:
            if i in who: s.dith(i, rid, (0, 1))
        for (i, rid), (sv, th) in s.ip.items():
            if i in who: s.O.set(s.base.bytes(rid, i), 'int', sv, th)
        for (i, rid), D in s.ds.items():
            if i in who: s.stat['shut disclosure explained'] += not D['open']; s.dopen(i, rid, D)
        s.stat['shut message explained'] += sum(i in who and (i, th) not in s.opened for i, th in s.pend)
    def split(s, th, n, ks, j, key, total):  # edges from the parties ks to j, uniform with a given signed sum
        total -= sum(sg(k, j) * s.O('pad4', key(k), th, n) for k in ks[1:]); s.O.set(sg(ks[0], j) * total, 'pad4', key(ks[0]), th, n)
    def fall(s, j):
        was = set(s.w.fallen); s.w.fallen.add(j); s.base.fallen.add(j); s.own({j}); vals = {}; s.replay({j}, vals)
        for th, X in sorted(s.fr.items(), key=lambda z: z[1]['r']):
            H = s.up(X['W']); X['was'] = was
            if j not in X['W'] or not H: continue
            shut = 'b' not in X and all(k in X['m'] for k in H)
            if shut: s.close(th); s.stat['closed by a fall'] += 1
            for n in (X['W'] if X['r'] == 2 else (0,)):
                if 'base edges' in s.ctl and 'b' in X and not shut:
                    for k in H: s.O.set(s.base.show4(X['ctx'], j, k, n), 'pad4', X['keys'][k][j], th, n)
                elif j in X['m'] and n != j:
                    s.split(th, n, H, j, lambda k: X['keys'][j][k], vals[(th, j)][n] + s.known(X, th, [j], n) - X['m'][j][n])
                elif 'b' in X and n not in H:
                    s.split(th, n, H, j, lambda k: X['keys'][k][j], sum(X['m'][k][n] for k in H) - s.sigma(X, H, n) - s.known(X, th, H, n))
        s.replay({j})
        if 'no release' not in s.ctl: a = s.stat['opened'] + s.stat['ended']; s.release(); s.stat['opened by a fall'] += s.stat['opened'] + s.stat['ended'] - a
    def handover(s):
        was = set(s.w.fallen); who = set(s.up(OLD + NEW)); s.base.fallen |= who; s.w.fallen |= who; s.own(who); vals = {}; s.replay(who, vals)
        for th, X in s.fr.items():
            X['was'] = was; H = [k for k in X['W'] if k in who]
            for n in (X['W'] if X['r'] == 2 else (0,)):
                A = [k for k in H if k in X['m'] and k != n]; order = A + [k for k in H if k not in A]
                for a, k in enumerate(A):
                    if a + 1 == len(order): break
                    z = order[a + 1] if len(A) == len(H) else order[-1]; e = lambda l: sg(k, l) * s.O('pad4', X['keys'][k][l], th, n)
                    t = X['m'][k][n] - vals[(th, k)][n] - s.known(X, th, [k], n) - sum(e(l) for l in H if l not in (k, z))
                    s.O.set(sg(k, z) * t, 'pad4', X['keys'][k][z], th, n)
        s.replay(who)

def strict(f):
    def g(*a):
        try: return f(*a)
        except Drop as e: raise Broken('the reduction is stuck: ' + str(e))
    return g
for name in ('round2', 'sealed', 'passed', 'six', 'four', 'verdict', 'disclose', 'fall', 'handover'): setattr(Red, name, strict(getattr(Red, name)))

# ---- the adversary: network, coordinator, sources, copies and falls. It plays fallen parties by their code.
class Skip(Exception): pass
class Adv:
    def __init__(s, seed, good, ctl):
        s.rng = random.Random(seed); s.w = World(s.rng); s.O = s.w.O; s.good, s.ctl = good, ctl
        s.B = Red(s.w, s.ghost_out, ctl); s.node, s.first, s.msg, s.rep, s.stores = {}, {}, {}, {}, {i: [{}] for i in OLD + NEW}
        s.tasks, s.n, s.memo, s.disc, s.idle, s.mark, s.snap, s.fell = [('kg',)], 0, {}, {}, 0, 0, {}, []
    def key(s, th, a, c):  # the key that a holds toward the fallen party c on the path to th
        N = s.node[th]; kind = N['task'][0]; P = parties(kind)
        if not newpair(kind, a, c): return s.key(N['task'][1], a, c)
        got = lambda x, y: dict(N['reps'][0][1][y])[x]
        if a in s.fell and s.fell.index(a) < s.fell.index(c): a, c = c, a  # the key of the end that stood longer
        sent = s.first.get((a, N['reps'][0][0][P.index(a)], N['task']))
        return s.w.pair(a, c, dict(sent)[c] if sent else got(a, c), got(c, a))
    def ghost(s, c, th):
        N = s.node[th]; task = N['task']; ks = {a: s.key(th, a, c) for a in parties(task[0]) if a != c}
        hist = [(com, pr[c] if k == 0 else ()) for k, (com, pr) in enumerate(N['reps'][1:])]
        rec = output(s.node[task[1]]['task'], c, *s.ghost(c, task[1])) if task[0] != 'kg' and c in OLD else None
        sv = s.B.draws.get((c, N['reps'][0][0][parties(task[0]).index(c)]), 7)
        return RealE(s.O, ks, N['rid'], sv, N['ths'], hist, rec, task[0]), hist
    def ghost_out(s, c, th):
        k = (c, th, len(s.w.fallen))
        if k not in s.memo: E, h = s.ghost(c, th); s.memo[k] = dict(output(s.node[th]['task'], c, E, h), keys=E.k)
        return s.memo[k]
    def tags(s, lab, th, ctx, i, T, sent):
        return sum(s.O(lab, s.key(th, i, j), j, i, ctx) if j in s.w.fallen else sent(j)[i] for j in T if j != i) % p
    def read(s, th, r):  # all inner messages of a round, with their echo tags
        N = s.node[th]; kind = N['task'][0]; T = taggers(kind, r); ec = echo(kind, r); out = {}
        if any((j, th) not in s.msg for j in T if j not in s.w.fallen): raise Skip
        for i in T:
            rec = [j for j in ec[1] if j != i] if ec and i in ec[0] else []
            if i in s.w.fallen:
                E, h = s.ghost(i, th); m = inner(N['task'], i, r, E, h); out[i] = m + ({j: s.O('echo', E.k[j], i, j, th, m[0]) for j in rec},); continue
            key = s.tags('view', th, th, i, T, lambda j: s.msg[(j, th)][1])
            c = s.msg[(i, th)][0]
            if (c[0] - s.O('seal', th, i, key, 0)) % p: raise Skip
            v = [(x - s.O('seal', th, i, key, n)) % p for n, x in enumerate(c)][1:]
            a = len(inner(N['task'], i, r, Zero(), [(com, pr[i] if k == 0 else ()) for k, (com, pr) in enumerate(N['reps'][1:])])[0])
            out[i] = (tuple(v[:a]), tuple(v[a:len(v) - len(rec)]), dict(zip(rec, v[len(v) - len(rec):])))
        return out
    def build(s, P, side):
        rng, kind, r, O = s.rng, P.kind, P.r, s.O; A = parties(kind); lie = side and rng.random() < 0.5
        if r == 1:
            pick = {}
            for j in A:
                c = [(n, ct) for (i, n, t), ct in s.first.items() if i == j and t == P.task]
                if j == P.i: pick[j] = (P.nonce, s.first[(j, P.nonce, P.task)])
                elif j in s.w.fallen and (not c or rng.random() < 0.5):
                    pick[j] = (rng.randrange(p), tuple((a, s.w.enc(a, rng.randrange(p))) for a in A if a != j and newpair(kind, a, j)))
                elif c: pick[j] = c[-1] if rng.random() < 0.8 else rng.choice(c)
                else: raise Skip
            com = tuple(pick[j][0] for j in A); pr = {a: {j: dict(pick[j][1])[a] for j in A if j != a and newpair(kind, a, j)} for a in A}
            if kind != 'bt' and rng.random() < 0.4:  # a changed ciphertext, from a party that may fall
                j = rng.choice([j for j in A if j in s.plan] or A); a = rng.choice([a for a in A if a != j])
                if j in pr[a]: pr[a][j] = s.w.enc(a, rng.randrange(p))
            pr = {a: tuple(sorted(v.items())) for a, v in pr.items()}; full = pr; base = dict(task=P.task, rid=O('rid', P.task, com), reps=[], ths=[]); th = base['rid']
        else:
            th = P.ths[-1]; base = s.node[th]
            if r == 2:
                ent = {a: {} for a in A}
                for d in OLD:
                    m = deal(kind, d, s.ghost(d, th)[0]) if d in s.w.fallen else s.msg.get((d, th), s.msg.get((d, base['rid']), (None,)))[0]
                    if m is None: raise Skip
                    for (a, v), y in m: ent[a][(d, v)] = (y + (lie and rng.random() < 0.05)) % p
                com = ((), (rng.randrange(2),) if kind == 'bt' else ()); pr = full = {a: tuple(sorted(e.items())) for a, e in ent.items()}
            else:
                M = s.read(th, r); ec = echo(kind, r); T = taggers(kind, r)
                sums = [sum(M[j][1][n] for j in OLD) % p for n in range(len(M[1][1]))] if (kind, r) != ('bt', 4) and 1 in M else []
                if sums and lie: sums[rng.randrange(len(sums))] += 1
                if (kind, r) == ('bt', 3): sums.append(rng.randrange(2))
                com = tuple(M[j][0] for j in OLD) if listed(kind, r) else (tuple(M[j][0] for j in ec[0]) if ec else (), tuple(sums))
                pr = {a: () for a in A}
                full = {a: (tuple((j, M[j][2][a]) for j in M if a in M[j][2]), s.tags('view', th, th, a, T, lambda j: s.msg[(j, th)][1])) if a in T else () for a in A}
        lst = [O('hp', full[a]) for a in A]
        if side: k = rng.randrange(len(A)); lst[k] = lst[k] if A[k] == P.i else rng.randrange(p)
        new = O('th', th, com, tuple(lst)); s.node[new] = dict(base, reps=base['reps'] + [(com, pr)], ths=base['ths'] + [new])
        return com, full, tuple(lst)
    def pbuild(s, P, ph, side):
        f, rng, O = P.ph[ph], s.rng, s.O; th, r, W, up = f['th'], f['r'], signers(P.task), lambda j: j not in s.w.fallen
        g = lambda c: s.ghost_out(c, P.ths[7])
        if ph[0] == 'six':
            if any((j, th) not in s.msg for j in OLD if up(j)): raise Skip
            com = tuple(s.msg[(j, th)][0] if up(j) else (() if r == 1 else (online(P.task, j, ph, r, g(j), f['rep']),)) for j in OLD)
            return com, {a: tuple((j, s.msg[(j, th)][1][a] if up(j) else O('echo', g(j)['keys'][a], j, a, th, com[j - 1])) for j in OLD if j != a) for a in OLD}
        def m(k, n):
            if (k, th) in s.msg: return s.msg[(k, th)][n]
            if up(k): return rng.randrange(p)
            return 0 if n == k else online(P.task, k, ph, r, g(k), f['rep'])[n] + padsum(k, W, lambda l: O('pad4', g(k)['keys'][l], th, n))
        if r == 1:
            w = sum(m(k, 0) for k in W) % p
            if all((k, th) in s.msg or not up(k) for k in W): s.memo[('w', P.rid, ph[1])] = w
            return ((s.memo.get(('w', P.rid, ph[1]), w) + (side and rng.random() < 0.5)) % p,), None
        T = s.read(P.ths[7], 9); h = lambda n: sum(dict(zip(RIDPADS['bt'], T[a][1]))[(ph[1], n)] for a in (4, 5))
        return tuple((n, (sum(m(k, n) for k in W) + h(n) + (side and rng.random() < 0.3)) % p) for n in W), None
    def wake(s, at, i):  # stored copies of the other parties, taken at the same place
        out = [Q.copy() for (j, a), Q in s.snap.items() if a == at and j != i and j not in s.w.fallen]
        s.B.procs += out; s.B.stat['copies'] += len(out); return out
    def deliver(s, P, rep):
        com, full, lst = rep; i = P.i; out = P.step('reply', com, full[i], lst)
        if out == 'done' or getattr(P, 'leaves', False): P.live = P.ready
        if out and out != 'done': s.msg[(i, P.ths[-1])] = out; s.msg.setdefault((i, P.rid), out)
        if out and i not in s.good(P.task) and P.live: s.snap.setdefault((i, P.ths[-1]), P.copy())
        if out and len(P.store) > len(P.store0) and P.ths[-1] in P.store:
            s.stores[i].append(s.stores[i][-1] | P.store); name = P.ths[-1]
            if P.kind == 'kg' and ('bt', name, 'plain') not in s.tasks: s.tasks += [('rs', name), ('bt', name, 'plain'), ('bt', name, 'helped')]
    def timely(s, j):  # a fall at a moment of the kind that this schedule aims at
        B, up = s.B, lambda G: [k for k in G if k != j and k not in s.w.fallen]
        if s.aim == 'close': return any(j in X['W'] and j not in X['m'] and all(k in X['m'] for k in up(X['W'])) and X['r'] >= s.lvl for X in B.fr.values())
        if s.aim == 'after': return any('b' in X and j in X['m'] and X['r'] == s.lvl for X in B.fr.values())
        if s.aim == 'open': return any((j, th) not in B.pend and R['r'] >= 3 * s.lvl and j in taggers(R['P'].kind, R['r']) and all(
            (k, th) in B.pend for k in up(taggers(R['P'].kind, R['r']))) and (i, th) not in B.opened for (i, th), R in list(B.pend.items())[-12:])
        if s.aim == 'end': return any((j, d) not in B.ds and all((k, d) in B.ds for k in up(OLD)) for _, d in B.ds)
    def act(s):
        rng, B = s.rng, s.B; u = rng.random(); up = lambda j: j not in s.w.fallen
        live = [P for P in B.procs if P.live and up(P.i)]
        if s.plan and (u < s.rate or (u < 0.1 and s.timely(s.plan[0]))): s.fell.append(s.plan.pop(0)); B.fall(s.fell[-1]); B.stat['falls'] += 1; return
        if s.idle > 25 or not live:
            task = rng.choice(s.tasks[-3:] + s.tasks[-1:] * 2 + s.tasks[:1]) if s.aim not in ('close', 'after') else s.tasks[-1]; s.idle = 0; s.mark = len(B.procs)
            for i in filter(up, parties(task[0])):
                st = s.stores[i][-1] if i in s.good(task) or rng.random() < 0.8 else rng.choice(s.stores[i]); s.n += 1
                P = Proc(s.w, i, st, B); B.procs.append(P); out = P.step('start', task, s.n if i in s.good(task) or rng.random() < 0.6 else -rng.randrange(2))
                if out: s.first.pop((i, out[0], task), None); s.first[(i, out[0], task)] = out[1]
            return
        now = [P for P in B.procs[s.mark:] if P.live and up(P.i)]; P = rng.choice(now if now and rng.random() < 0.9 else live); i = P.i
        if u < 0.02:
            if i not in s.good(P.task): B.procs.append(P.copy()); B.stat['copies'] += 1
            return
        if P.ready:
            on = [ph for ph, f in P.ph.items() if f['on']]
            if on and rng.random() < 0.8:
                ph = rng.choice(on); th = P.ph[ph]['th']; old = s.rep.setdefault(th, [])
                hit = i not in s.good(P.task); W = signers(P.task); side = rng.random() < (0.2 if hit else 0.04)
                if not side and any((j, th) not in s.msg for j in W if up(j)): return
                if not old or side: old.insert(0 if hit and side else len(old), s.pbuild(P, ph, side))
                if hit and side: B.procs.append(P.copy()); B.stat['copies'] += 1
                com, tg = old[0] if side and hit else old[-1]; out = P.step('preply', ph, com, tg and tg[i]); B.stat['zeros'] += out == 'zeros'
            else:
                ph = (rng.choice(('four', 'four', 'six')) if P.task[-1] == 'helped' else 'six', rng.randrange(2), rng.randrange(2))
                ph = s.memo.setdefault(('ph', P.rid, ph[1]), ph) if rng.random() < 0.8 else ph
                if ph[1] in P.used or (ph[0] == 'four' and i > 3): return
                for Q in s.wake(P.ths[7], i) if rng.random() < 0.3 else []:
                    if ph[0] == 'six' or Q.i <= 3: s.msg[(Q.i, Q.O('ph', Q.ths[7], ph))] = Q.step('begin', ph)
                out = P.step('begin', ph)
            if out and out != 'zeros': s.msg[(i, P.ph[ph]['th'])] = out
            return
        if P.kind == 'bt' and 2 <= P.r < 7 and rng.random() < s.memo.get(('end', P.rid), 0.004):
            s.memo[('end', P.rid)] = rng.choice((0.01, 0.5)); th = P.ths[-1]
            for Q in [P] + (s.wake(th, i) if rng.random() < 0.5 else []): s.disc.setdefault((Q.i, Q.rid), Q.step('end'))
            if all((j, P.rid) in s.disc for j in OLD if up(j)):  # read a disclosure and all that its keys give
                c = s.disc[(i, P.rid)][0]; key = s.tags('failed', th, P.rid, i, OLD, lambda j: s.disc[(j, P.rid)][1])
                v = [(x - s.O('dseal', P.rid, i, key, n)) % p for n, x in enumerate(c)]
                if v[0]: raise Broken('a disclosure stays shut')
                for j, rk in zip([j for j in OLD if j != i], v[1:]): [s.O('st', rk, lab) for lab in labels('bt', i, j)[0]]
            return
        at = P.ths[-1] if P.r > 1 else P.task; old = s.rep.setdefault(at, []); hit = i not in s.good(P.task)
        fits = [x for x in old if P.r > 1 or x[0][parties(P.kind).index(i)] == P.nonce]
        side = bool(fits) and rng.random() < (0.15 if hit else 0.03)
        if not fits or side:
            fits = [s.build(P, side or rng.random() < 0.03)]
            if side and hit: old.insert(0, fits[0])
            else: old.append(fits[0])
        if hit and rng.random() < (0.9 if side else 0.06): Q = P.copy(); B.procs.append(Q); B.stat['copies'] += 1
        rep = fits[-1] if rng.random() < 0.95 else rng.choice(fits)
        for Q in [P] + (s.wake(at, i) if side and P.r > 1 and rng.random() < 0.4 else []): s.deliver(Q, rep)
def play(seed, ctl=(), steps=2000):
    new_good = seed % 2
    good = lambda task: {6} if task[0] == 'rs' and new_good else {1}
    A = Adv(seed, good, ctl); r = A.rng; A.plan = r.sample((2, 3, 4, 5), 2) + [r.choice((7, 8))]; r.shuffle(A.plan); A.rate = r.choice((0.0002, 0.001)); A.aim, A.lvl = r.choice(('close', 'after', 'open', 'end', None)), r.randint(1, 3)
    if A.aim in ('close', 'after'): A.plan, A.rate = r.choice(([2, 3], [3, 2], [2, 4], [4, 3])), 0.0001
    if 'good falls' in ctl: A.plan = [1, 6]
    if 'all hit' in ctl: A.good = lambda task: set()
    try:
        for _ in range(steps):
            n = len(A.msg)
            try: A.act()
            except (Skip, Drop): pass
            A.idle = A.idle + 1 if len(A.msg) == n else max(0, A.idle - 3)
        A.B.handover()
    except Broken as e: return str(e), A.B.stat
    return None, A.B.stat
def plays(n, ctl=()):
    bad, stat = Counter(), Counter()
    with Pool(min(8, os.cpu_count())) as pool: res = pool.starmap(play, [(seed, ctl) for seed in range(n)], 4)
    for b, st in res:
        stat += st
        if b: bad[b] += 1
    return bad, stat

# ---- 1. three parties, f = 1. A batch opens s - mask. Copies get End, and party 3 is read long after.
def H(*parts, n=64):
    h = hashlib.shake_256()
    for z in parts: z = z if isinstance(z, bytes) else repr(z).encode(); h.update(len(z).to_bytes(4, 'little') + z)
    return h.digest(n)
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b))
def late_read(seed, copied):
    k = {(a, b): H('pair', seed, a, b) for a, b in ((1, 2), (1, 3), (2, 3))}; key = lambda a, b: k[min(a, b), max(a, b)]
    rid, s = H('rid', seed), random.Random(seed).randint(-4, 4); rk = lambda a, b: H('run', key(a, b), rid)
    def mask(rk):  # each dealer's line is fixed by its streams with the two other parties
        pt = lambda d, j: int.from_bytes(H('point', rk(d, j), d, j), 'little') % p
        return sum(lag([(j, pt(d, j)) for j in (1, 2, 3) if j != d], 0) for d in (1, 2, 3)) % p
    opened = (s - mask(rk)) % p  # public once the batch is ready
    failed = lambda a, b: H('failed', key(a, b), a, b, rid, n=48)
    sent = {(a, b): failed(a, b) for a in copied for b in (1, 2, 3) if a != b}
    shut = xor(bytes(48) + rk(1, 2) + rk(1, 3), H('shut', rid, 1, xor(failed(2, 1), failed(3, 1)), n=176))
    # the adversary holds sent, shut, opened and, from the later read, the pairwise keys of party 3
    body = xor(shut, H('shut', rid, 1, xor(sent.get((2, 1), bytes(48)), failed(3, 1)), n=176))
    if body[:48] != bytes(48): return False
    return (opened + mask(lambda a, b: body[48:112] if {a, b} == {1, 2} else rk(a, b)) - s) % p == 0

# ---- 2. dealer 1 at f = 2 over F_7. Parties 2, 3, 4 follow it, and 5 gets a padded entry.
def later_fall(ctl=None, q=7):
    def P(y2, y3, y4, x):
        out = 0
        for a, y in ((2, y2), (3, y3), (4, y4)):
            w = y
            for b in (2, 3, 4):
                if b != a: w = w * (x - b) * pow(a - b, -1, q)
            out += w
        return out % q
    real, sim = Counter(), Counter()
    # 3 is corrupt. 2 stands in round 2 and falls later. Branch a has the true ciphertext from 2, branch b a changed one.
    for x2, x4, x2b, n3, pad in itertools.product(range(q), repeat=5):
        ya = (P(x2, n3, x4, 5) + pad) % q; n3b = (ya + 1) % q; yb = (P(x2b, n3b, x4, 5) + pad) % q
        z2, z3 = (x2b, n3b) if (ya + x2) % 2 else (x2, n3)  # the chain is picked after the fall
        real[(n3, ya, yb, x2, x2b), P(z2, z3, x4, 0), P(z2, z3, x4, 1), x4, pad] += 1
    for x2, x4, u, n3, pad, w in itertools.product(range(q), repeat=6):
        y0 = (P(x2, 0, x4, 5) + pad) % q; ya = (y0 + P(0, n3, 0, 5)) % q; n3b = (ya + 1) % q; yb = (y0 + P(u, n3b, 0, 5)) % q
        d2, z3 = (u, n3b) if (ya + x2) % 2 else (0, n3)
        if ctl == 'no shift': d2 = 0
        sim[(n3, ya, yb, x2, w if ctl == 'fresh stream' else (x2 + u) % q), P(x2 + d2, z3, x4, 0), P(x2 + d2, z3, x4, 1), x4, pad] += 1
    view = Counter(); sec = Counter()
    for k, v in real.items(): view[k[0]] += v; sec[k[:2]] += v
    return all(sim[k] == v * q for k, v in real.items()), all(sec[k, z] * q == v for k, v in view.items() for z in range(q))

# ---- 3. the place of signer 1's verdict: 2 and 3 send, 1 keeps its term. Then 1 falls, and then 2.
def verdict_place(ctl=None, q=3):
    real, sim = Counter(), Counter()
    for v1, v2, v3, r12, r13, r23 in itertools.product(range(q), repeat=6):
        real[(v2 - r12 + r23) % q, (v3 - r13 - r23) % q, v1, r12, r13, v2, r23, v3] += 1
    for v1, v2, v3, e12, e13, e23, m2, m3, r12, w in itertools.product(range(q), repeat=10):
        b2, b3 = v2 - e12 + e23, v3 - e13 - e23; sigma = b2 + b3 + e12 + e13
        r13 = (sigma - m2 - m3 - r12) % q if ctl != 'free edge' else w
        if ctl == 'base edges': r12, r13 = e12, e13
        sim[m2, m3, v1, r12, r13, v2, (m2 - v2 + r12) % q, v3] += 1
    return all(sim[k] == v * q**4 for k, v in real.items())

# ---- 5. log2 of the terms at Q = Q', D = 2^32, 2^73 messages, 2^116 honest calls, 2^64 runs, 2^60 attempts
def terms_of_bound(lq, D=2.0**32, Qm=2.0**73, nh=2.0**116):
    cD = 1 + min(J * sinh(log(D) / 2 / J) / sqrt(cosh(log(D) / 2 / J)) for J in range(1, 60))
    Q = 2.0**lq; Qb = Q + nh; Qs = Q + Qb
    row = [25 * D * Q / 2.0**383, 4 * Qb / 2.0**256 + (2 * Qb**2 + 2**8 * Qm**2) / 2.0**512, (Q + Qb) * Qm / 2.0**384,
           4 * (2 * sqrt(2 * D * Q) + sqrt(Qb))**2 * (Q + Qb) / 2.0**512, (2.0**60 + Qm) * 2**-183.9 + 2.0**(64 - 202)]
    for r in (1, 2.0**20):  # 17 of 25, with Grover's search as the advantage
        kem = 600 * (4 * r * D * Q + 4 * Qs) / 2.0**256
        row.append((cD * sqrt(kem) + 6 * sqrt(D * Qs / 2.0**256))**2 + kem + 9 * D * Qs / 2.0**256)
    return [round(log2(v), 1) for v in row]

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    print('1. key from a later read of party 3, with 1 and 2 copied:', sum(late_read(s, (1, 2)) for s in range(200)), 'of 200')
    print('   control, only 1 copied:                               ', sum(late_read(s, (1,)) for s in range(200)), 'of 200')
    print('2. simulation exact, secret uniform given the view:', later_fall(), '| controls:', later_fall('no shift')[0], later_fall('fresh stream')[0])
    print('3. simulation exact:', verdict_place(), '| controls:', verdict_place('free edge'), verdict_place('base edges'))
    bad, stat = plays(n)
    print('4. broken:', sum(bad.values()), 'of', n, dict(bad))
    for k in sorted(stat): print('     ', k, stat[k])
    for c in ('good falls', 'all hit', 'late run keys', 'no late shift', 'no release', 'base edges', 'fresh dither', 'no deposit shift'):
        bad, _ = plays(n // 5, (c,)); print('   control,', c + ':', sum(bad.values()), 'of', n // 5, dict(sorted(bad.items())))
    for lq in (128, 160, 180): print('5. queries 2^%d:' % lq, terms_of_bound(lq))
