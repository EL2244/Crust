"""Three signers of proofs/ogive.md under cloning: the figures and plays of proofs/ogive-cloning.md.

Run: python3 ogive-cloning-three.py   (about two minutes)
Kits and blocks are ideal, the circle has 5 values, and hashes stand for picks and counts. Three pools serve concurrent lists.
A random coordinator, alone or beside a cheater, clones memories and sends them equal, changed and late requests.
Rows, pads and keys are sums of named bits. A judge cancels the hidden masks in all of them over GF(2) and reads what is left,
which values show under the mask of a kit, which halves open, and how often a nonce is read or released. Controls break the premise or drop one rule.
"""
import copy
import hashlib
import random
from collections import defaultdict
from decimal import Decimal, getcontext

G, LO, RUNS = 5, 0, 250
def H(*x): return hashlib.sha256(repr(x).encode()).hexdigest()[:24]
def num(m, *x): return int(H(*x), 16) % m

class World:
    def __init__(w, seed, cheat, off, both):
        w.seed, w.c, w.off, w.both = seed, cheat, off, both
        w.rnd = random.Random(seed)
        w.hon = [i for i in range(3) if i != cheat]
        w.hid = [g for g in range(3) if cheat is None or g == (cheat + 1) % 3]
        w.mem = [dict(i=i, pools={}, blocks={}, free={}, lists={}) for i in w.hon]
        w.left = {(i, p) for i in w.hon for p in range(3)}
        w.unsound, w.bad = defaultdict(set), set()
        w.commits, w.opens, w.sdshown, w.listed = defaultdict(set), defaultdict(set), set(), defaultdict(set)
        w.rows, w.os, w.keys = [], [], []
        w.scored, w.stageinfo, w.rel = defaultdict(set), {}, defaultdict(set)
        w.read, w.released, w.kituse, w.seen = defaultdict(set), defaultdict(set), defaultdict(set), {}
        w.clones = 0; w.contents = defaultdict(list); w.reqs = []; w.halfsent = set()
    def r(w, p, kit, g): return num(G, w.seed, 'r', p, kit, g)
    def b(w, p, kit, v):
        E = min(num(4, w.seed, 'E', p, kit), 4)
        return int((v - sum(w.r(p, kit, g) for g in range(3))) % G <= E + LO - 1)
    def piece(w, p, kit, g, v):
        x = [num(2, w.seed, 'bp', p, kit, t, v) for t in (0, 1)]
        return (x + [x[0] ^ x[1] ^ w.b(p, kit, v)])[g]
    def count(w, g, att, c): return num(2, w.seed, 'n', g, att, c)
    # ---- steps
    def clone(w, s):
        if len(w.mem) >= 12:
            w.mem.pop(w.rnd.randrange(len(w.hon), len(w.mem))) if s in w.mem[:len(w.hon)] else None
            if len(w.mem) >= 12: return None
        if not w.both and any(w.unsound[p] - {s['i']} for p in s['pools']): return None
        for p in s['pools']: w.unsound[p].add(s['i'])
        t = copy.deepcopy(s); w.mem.append(t); w.clones += 1; return t
    def commit(w, s, p, a, K):
        if p not in s['pools'] or a < s['pools'][p][0] or (p, a) in s['blocks']: return
        s['pools'][p][0] = a + K; s['blocks'][p, a] = [K, None]; w.commits[p, a, K].add(s['i'])
    def open(w, s, p, a, K, sumid):
        bl = s['blocks'].get((p, a))
        if not bl or bl[0] != K or bl[1] is not None: return
        ct = (p, a, K, sumid); bl[1] = ct; w.opens[ct].add(s['i'])
        if w.opens[ct] >= set(w.hon): w.sdshown.add((p, a, K))
    def take(w, s, p, a):
        bl = s['blocks'].get((p, a))
        if not bl or bl[1] is None or (p, a, bl[0]) not in w.sdshown: return
        del s['blocks'][p, a]
        for j in range(a, a + bl[0]): s['free'][p, j] = bl[1]
    def lst(w, s, p, msg, at):
        if p not in s['pools'] or len(set(at)) < len(at) or any(x not in s['free'] for x in at): return None
        cts = [s['free'][x] for x in at]
        d1 = H('list', p, msg, at, None if w.off == 'content' else cts)
        if d1 in s['lists']: return None
        for x in at: del s['free'][x]
        s['lists'][d1] = dict(p=p, at=at, cts=cts, step='L', done=0, d=d1, d1=d1, pb=d1)
        w.listed[d1].add(s['i']); return d1
    def canpiece(w, d1, g): return g not in w.hid or {g, (g + 1) % 3} <= w.listed[d1]
    def claim(w, s, L, told, hit):
        i = s['i']; o = dict(L['o']); o[(i + 1) % 3] = told; pc = {}
        for g in (i, (i - 1) % 3):
            pc[g] = [w.piece(L['p'], kit, g, (sum(o[x][k] for x in range(3)) + LO) % G) for k, (pl, kit, c) in enumerate(L['st'][:len(hit)])]
        pc[(i + 1) % 3] = [x ^ y ^ z for x, y, z in zip(pc[i], pc[(i - 1) % 3], hit)]
        L['d'] = H('claim', L['d'], o[0], o[1], o[2], hit, pc[0], pc[1], pc[2])
    def trueo(w, L, g): return [(w.r(L['p'], kit, g) + w.count(g, L['at'][pl], c)) % G for pl, kit, c in L['st']]
    def score(w, s, d1, n, kit, false, told):
        L = s['lists'].pop(d1); i = s['i']; a, h = i, (i - 1) % 3
        if L['step'] == 'R': return
        if L['step'] == 'L':
            if not all(w.canpiece(d1, g) for g in (a, h)): return
            coin = ['T'] * 3
            if false or not w.canpiece(d1, (i + 1) % 3): coin[(i + 1) % 3] = ('F', false)
            L['coin'] = coin; L['d'] = L['d2'] = H('opened', d1, coin)
        else:
            w.claim(s, L, told, [0] * len(L['st']))
        P = s['pools'][L['p']]
        if n < 1 or L['done'] + n > len(L['at']) or kit < P[1]: return
        L['pb'] = H('asked', L['pb'], n, kit, L['coin'], told)
        pk = [(pl, H('c', d1, L['coin'], pl, L['cts'][pl])) for pl in range(L['done'], L['done'] + n)]
        pk = [x for x in pk if num(6, 'np', x)]
        L['st'] = [(pl, kit + k, c) for k, (pl, c) in enumerate(pk)]; sN = len(pk)
        L['done'] += n; P[1] = kit + sN
        L['d'] = d = H('stage', L['d'], n, kit, [c for _, c in pk]); L['step'] = 'T'
        L['o'] = {g: w.trueo(L, g) for g in (a, h)}
        s['lists'][d1] = L
        key = (i, d)
        sig = repr((L['st'], L['o']))
        if key in w.seen:
            if w.seen[key] != sig: w.bad.add('two replies on one digest')
            else: return
        w.seen[key] = sig
        p = L['p']
        def hb(g, k, e):      # hiding piece as a polynomial (set of monomials)
            if e == k: return {()} if g == 0 else set()
            if w.off == 'hide': return set()
            return {(('h', g, d, k, e),)} if g in w.hid else ({()} if num(2, w.seed, 'h', g, d, k, e) else set())
        def bb(g, kt, v): return {(('b', g, p, kt, v),)} if g in w.hid else ({()} if w.piece(p, kt, g, v) else set())
        def mul(x, y):
            out = set()
            for m in x:
                for t in y: out ^= {tuple(sorted(set(m) | set(t)))}
            return out
        def var(name, g, *x): return {('M', name, g, p, d) + x} if g in w.hid else {('K', name, g, p, d) + x}
        for k, (pl, kt, c) in enumerate(L['st']):
            name = lambda g: (g, p, L['d2'], pl, kt)
            if a in w.hid: w.os.append(('o', name(a), (a, p, kt), (a, L['at'][pl], c)))
            if h in w.hid: w.os.append(('v', name(h)))
            for e in range(k, sN):
                chi = set()
                if w.off != 'cancel':
                    if e > k: chi = var('chi', a, k, e)
                    else:
                        for k2 in range(k): chi ^= var('chi', a, k2, k)
                for x in range(G):
                    v = (L['o'][a][k] + L['o'][h][k] + x + LO) % G
                    poly = mul(bb(a, kt, v), hb(a, k, e) ^ hb(h, k, e)) ^ mul(bb(h, kt, v), hb(a, k, e))
                    w.rows.append((d, var('eta', a, k, v, e) ^ var('eta', h, k, v, e) ^ chi ^ var('psi', a, k, x, e) ^ {('P', m) for m in poly if m}))
                spare = set() if w.off == 'spare' else var('eta', a, k, '*', e) ^ var('eta', h, k, '*', e)
                w.rows.append((d, var('psi', h, k, L['o'][a][k], e) ^ spare))
        w.scored[d].add(i); w.stageinfo[d] = (p, d1, list(L['st']), list(L['at']), L['coin'])
        if w.scored[d] >= set(w.hon):
            bits = w.bits(L)
            if L['coin'] != ['T'] * 3: w.bad.add('a stage closes on a false coin')
            for (pl, kt, c), bit in zip(L['st'], bits):
                w.kituse[p, kt].add(('closed', d))
            for (pl, kt, c), bit in zip(L['st'], bits):
                w.read[L['at'][pl]].add((d1, pl, c, kt))
                if bit: break
    def bits(w, L): return [w.b(L['p'], kt, (sum(w.trueo(L, g)[k] for g in range(3)) + LO) % G) for k, (pl, kt, c) in enumerate(L['st'])]
    def release(w, s, d1, k, told):
        L = s['lists'].pop(d1); i = s['i']
        if L['step'] != 'T' or not 1 <= k <= len(L['st']): return
        bits = w.bits(L)
        w.claim(s, L, told, [0] * (k - 1) + [1]); lb = H('call', L['d'], k)
        L.update(step='R', lb=lb, called=L['st'][k - 1][0]); s['lists'][d1] = L
        if i in w.rel[lb]: return
        w.rel[lb].add(i)
        for l in range(3):
            if l != i:
                kv = w.kv(l, i, lb)
                cg = (l + 1) % 3
                if w.off != 'cover': kv = kv ^ {('M' if cg in w.hid else 'K', 'cover', cg, lb)}
                w.keys.append((lb, kv))
        w.halfsent.add((i, lb, L['at'][L['called']], L['st'][k - 1][2]))
        if w.rel[lb] >= set(w.hon):
            w.released[L['at'][L['called']]].add(lb)
            if bits[:k] != [0] * (k - 1) + [1]: w.bad.add('release off the first pass')
    def kv(w, owner, other, lb): return {('M' if w.c not in (owner, other) else 'K', 'key', owner, other, lb)}
    def seal(w, i, lb): return w.kv(i, (i + 1) % 3, lb) ^ w.kv(i, (i + 2) % 3, lb)
    def derivable(w, target, lb):
        piv = {}
        def red(x):
            x = {t for t in x if t[0] == 'M'}
            while x:
                m = max(x)
                if m not in piv: return x
                x = x ^ piv[m]
            return x
        for l2, kv in w.keys:
            if l2 == lb:
                y = red(kv)
                if y: piv[max(y)] = y
        return not red(target)
    def reclaim(w, s, d1):
        L = s['lists'].pop(d1)
        if L['step'] == 'R' and w.derivable(w.seal(s['i'], L['lb']), L['lb']):
            for x, ct in list(zip(L['at'], L['cts']))[L['called'] + 1:]: s['free'][x] = ct
    # ---- judge on messages
    def judge(w):
        piv = {}
        for d, row in w.rows:      # cancel hidden masks, keep the set of digests that enter
            x, ds = set(row), {d}
            while True:
                ms = [t for t in x if t[0] == 'M']
                if not ms: break
                m = max(ms, key=repr)
                if m not in piv: piv[m] = (x, ds); x = None; break
                x, ds = x ^ piv[m][0], ds | piv[m][1]
            if x:
                closed = all(w.scored[t] >= set(w.hon) for t in ds)
                if not closed: w.bad.add('rows: masks cancel off a closing'); continue
                if len(ds) > 1: w.bad.add('rows: masks cancel across digests'); continue
                # the residue must be one entry of the word, or a sum of entries, in hidden variables
                res = frozenset(t[1] for t in x if t[0] == 'P')
                if res and not w.inwords(d, res): w.bad.add('rows: more than the word')
        veils = {m[1] for m in w.os if m[0] == 'v'}
        byname = defaultdict(set)
        for m in w.os:
            if m[0] == 'o':
                byname[m[1]].add((m[2], m[3]))
                if m[1] in veils or w.off == 'veil': w.kituse[m[2][1:]].add(('o', m[2][0], m[3][1:]))
        if any(len(v) > 1 for v in byname.values()): w.bad.add('two values under one veil')
        for kit, u in w.kituse.items():
            if len([x for x in u if x[0] == 'closed']) > 1: w.bad.add('a kit in two closed stages')
            for g in range(3):
                sh = {x[2] for x in u if x[0] == 'o' and x[1] == g}
                if len(sh) > 1: w.bad.add('two counts under one mask')
                for x in u:
                    if x[0] == 'closed':
                        p, d1, st, at, coin = w.stageinfo[x[1]]
                        use = {(at[pl], c) for pl, kt, c in st if kt == kit[1]}
                        if sh - use: w.bad.add('a shown o off the closed use of its kit')
        piv = {}
        for lb, kv in w.keys:
            x, ls = set(kv), {lb}
            while True:
                ms = [t for t in x if t[0] == 'M']
                if not ms: break
                m = max(ms, key=repr)
                if m not in piv: piv[m] = (x, ls); x = None; break
                x, ls = x ^ piv[m][0], ls | piv[m][1]
            if x and not all(w.rel[t] >= set(w.hon) for t in ls): w.bad.add('keys: a value under known keys on an unreleased label')
        for i, lb, att, c in w.halfsent:
            if w.derivable(w.seal(i, lb), lb) and not w.rel[lb] >= set(w.hon): w.bad.add('a half opens with no release')
        if any(len(v) > 1 for v in w.read.values()): w.bad.add('one nonce read twice')
        if any(len(v) > 1 for v in w.released.values()): w.bad.add('one nonce released twice')
    def inwords(w, d, res):
        p, d1, st, at, coin = w.stageinfo[d]; sN = len(st)
        L = dict(p=p, at=at, st=st); o = {g: w.trueo(L, g) for g in range(3)}
        def mul(x, y):
            out = set()
            for m in x:
                for t in y: out ^= {tuple(sorted(set(m) | set(t)))}
            return out
        words = []
        for e in range(sN):
            tot = set()
            for k in range(e + 1):
                kt = st[k][1]; v = (sum(o[g][k] for g in range(3)) + LO) % G
                B, E = set(), set()
                for g in range(3):
                    B ^= {(('b', g, p, kt, v),)} if g in w.hid else ({()} if w.piece(p, kt, g, v) else set())
                    if e == k: E ^= {()} if g == 0 else set()
                    else: E ^= {(('h', g, d, k, e),)} if g in w.hid else ({()} if num(2, w.seed, 'h', g, d, k, e) else set())
                tot ^= mul(B, E)
            words.append({m for m in tot if m})
        for mask in range(1 << sN):
            t = set()
            for e in range(sN):
                if mask >> e & 1: t ^= words[e]
            if t == set(res): return True
        return False
    # ---- adversary
    def some(w, ms, q=0.85):
        R = w.rnd
        if ms and R.random() < 0.10:
            t = w.clone(R.choice(ms))
            if t: ms = ms + [t]
        return [s for s in ms if R.random() < q]
    def told(w, s, L):
        g = (s['i'] + 1) % 3; t = w.trueo(L, g)
        if t and w.rnd.random() < 0.12:
            k = w.rnd.randrange(len(t)); t[k] = (t[k] + w.rnd.randrange(1, G)) % G
        return t
    def play(w, steps):
        R = w.rnd
        if R.random() < 0.5:      # each honest party is cloned while it holds a pool of its own
            for n, s in enumerate(list(w.mem)):
                s['pools'][n % 3] = [0, 0]; w.left.discard((s['i'], n % 3)); w.clone(s)
        for _ in range(steps):
            m = R.random()
            if w.left and m < 0.2:
                i, p = R.choice(sorted(w.left)); w.left.discard((i, p))
                c = [s for s in w.mem if s['i'] == i]; (max(c, key=lambda s: len(s['pools'])) if R.random() < 0.8 else R.choice(c))['pools'][p] = [0, 0]
            elif m < 0.38:
                p = R.randrange(3); ms = w.some([s for s in w.mem if p in s['pools']], 0.95)
                if not ms: continue
                a = max(s['pools'][p][0] for s in ms) if R.random() < 0.8 else R.choice(ms)['pools'][p][0]; K = R.choice((3, 4))
                for s in ms: w.commit(s, p, a, K if R.random() < 0.9 else 7 - K)
                for s in w.some(ms, 0.95): w.open(s, p, a, K, 0 if R.random() < 0.8 else 1)
                for s in w.some(list(w.mem), 0.95):
                    for (q, a2) in list(s['blocks']):
                        if s['blocks'][q, a2][1] is None and R.random() < 0.3: w.open(s, q, a2, s['blocks'][q, a2][0], R.randrange(3))
                        w.take(s, q, a2)
            elif m < 0.55:
                pick = [R.choice([s for s in w.mem if s['i'] == i]) for i in w.hon]
                free = set.intersection(*[set(s['free']) for s in pick]); pools = set.intersection(*[set(s['pools']) for s in pick])
                if not free or not pools: continue
                at = R.sample(sorted(free), min(len(free), R.choice((2, 3, 5)))); p = R.choice(sorted(pools)); msg = R.randrange(2)
                for s in w.some(list(w.mem), 0.92): w.lst(s, p, msg, at)
            else:
                d1s = sorted({d for s in w.mem for d in s['lists']})
                if not d1s: continue
                d1 = R.choice(d1s); ms = w.some([s for s in w.mem if d1 in s['lists']], 0.9)
                if not ms: continue
                lead = R.choice(ms); L = lead['lists'][d1]
                if L['step'] == 'R':
                    for s in ms:
                        if s['lists'][d1]['step'] == 'R' and (w.derivable(w.seal(s['i'], s['lists'][d1]['lb']), s['lists'][d1]['lb']) or R.random() < 0.1): w.reclaim(s, d1)
                    continue
                bits = w.bits(L) if L['step'] == 'T' else []
                if bits and (1 in bits and R.random() < 0.8 or R.random() < 0.1):
                    for s in ms:
                        M = s['lists'][d1]
                        if M['step'] == 'T' and M['st']:
                            bs = w.bits(M); k = bs.index(1) + 1 if 1 in bs and R.random() < 0.85 else R.randrange(1, len(bs) + 1)
                            w.release(s, d1, k, w.told(s, M))
                    continue
                if L['step'] == 'L' and not w.listed[d1] >= set(w.hon) and R.random() < 0.8: continue
                n = R.choice((1, 2, 3)); kit = max(s['pools'][L['p']][1] for s in ms) if R.random() < 0.7 else R.choice(ms)['pools'][L['p']][1]
                for s in ms:
                    M = s['lists'][d1]
                    if M['step'] == 'R': continue
                    w.score(s, d1, n + (R.random() < 0.08), kit + (R.random() < 0.08), R.randrange(1, 3) if R.random() < 0.1 else 0, w.told(s, M) if M['step'] == 'T' else None)
        w.judge(); return w

def plays(what, cheat, runs, off=None, both=False, steps=260):
    out = [World(repr((what, cheat, s)), cheat, off, both).play(steps) for s in range(runs)]
    seen = sorted(set().union(*[w.bad for w in out]))
    print(f"{what}, cheater {'outside the set' if cheat is None else f'at place {cheat}'}: {runs} runs, {sum(w.clones for w in out)} clones, "
          f"{sum(sum(v >= set(w.hon) for v in w.scored.values()) for w in out)} closed stages, {sum(len(w.released) for w in out)} releases; "
          f"{sum(bool(w.bad) for w in out)} runs show more{': ' * bool(seen)}{'; '.join(seen)}", flush=True)
    return seen


if __name__ == "__main__":
    getcontext().prec = 80
    for p, name in ((2**20 - 3, "2^20 - 3"),):
        a, (q, r) = 2**14, divmod(2**80, p)
        power = lambda n: ((Decimal(n * p) / 2**80).ln() * a).exp()
        value = ((r * power(q + 1) + (p - r) * power(q)) / p).ln() / (a - 1)
        print(f"ten bytes modulo {name} at the order 2^14: 2^{float(value.ln() / Decimal(2).ln()):.2f} a value")
        assert value < 2**-120.6
    more = 1280 * 2**-120.6 * 2**98
    print(f"two masks for each of 2^98 further Releases add {more:.5f}")
    assert 0.0016 + more < 0.002
    for c in (0, 1, 2, None):
        assert not plays("all rules, one cloned party for each pool", c, RUNS, steps=500)
    assert plays("control, two parties cloned on one pool", 2, 30, both=True)
    for off, name in (("veil", "veils"), ("spare", "spare rows"), ("cover", "covers"), ("content", "ct in d1"), ("cancel", "cancelling masks"), ("hide", "hiding bits")):
        assert plays("control, no " + name, 2, 30, off=off)
