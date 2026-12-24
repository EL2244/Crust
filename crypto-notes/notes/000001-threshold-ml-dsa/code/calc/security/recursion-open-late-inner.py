#!/usr/bin/env python3
"""A model of the opening of the inner proof, and stored collisions against it on a toy oracle.

Command: python3 recursion-open-late-inner.py        (about seven minutes)
The field GF(2^256), the row lengths, the depths and the query counts are those of the system with 1,024 slots.
The model starts at the opening (specs/aggregate-inner-proof.md, section 9), on claims with random values. Of the three
tests before the last one in Proposition 8.1 of proofs/aggregate-precomputation.md it has the test on the 64 bit sums alone.
The hash is a toy oracle whose tree digests have 32 bits. Grinding is left out, and positions are drawn with no
families. No property of any real hash is used. An honest prover on a small schedule checks the model's verifier.
The last line plays Proposition 8.5 on that schedule, with 2^8 rows in place of 2^16."""
import hashlib, random
from collections import Counter
from _recursion_fields import *
mul = mul4
pk = lambda ws: b''.join(w.to_bytes(8, 'little') for w in ws)
limbs = lambda es: [e >> 64 * i & M64 for e in es for i in range(4)]
class Hash:
    def __init__(self, salt=b'', fixed=None): self.salt, self.fixed = salt, fixed      # fixed: points set before the game
    def _h(self, dom, b): return int.from_bytes(hashlib.blake2b(self.salt + dom + len(b).to_bytes(4, 'little') + b, digest_size=4).digest(), 'little')
    def row(self, ws): return 0 if self.fixed and self.fixed(ws) else self._h(b'row', pk(ws))
    def node(self, l, r): return self._h(b'node', pk([l, r]))
class Refused(Exception): pass
class Tr:
    """The transcript. Messages are absorbed, and hints (rows and paths) are not."""
    def __init__(self, statement, msgs=None, hints=None): self.s, self.n, self.m, self.h = hashlib.sha3_256(statement).digest(), 0, msgs, hints
    def absorb(self, es): self.s = hashlib.sha3_256(self.s + b''.join(e.to_bytes(32, 'little') for e in es)).digest(); self.n = 0
    def chal(self): self.n += 1; return int.from_bytes(hashlib.sha3_256(self.s + bytes([self.n])).digest(), 'little')
    def read(self, n, what): v = self.m.pop(0); assert len(v) == n; self.absorb(v); return v
    def hint(self, what): return self.h.pop(0)
def eq(a, b):
    r = 1
    for x, y in zip(a, b): r = mul(r, 1 ^ x ^ y)
    return r
def dot(a, b):
    r = 0
    for x, y in zip(a, b): r ^= mul(x, y)
    return r
def xis(ch):
    xi, c = [1], list(ch)
    for i in range(63): xi.append(mul(xi[-1], c[i // 32])); c = [mul(x, x) for x in c]
    return xi
def t_rs(xi, s):
    r = 0
    for x in xi: r ^= mul(x, dot([1 << z for z in range(64)], s)); s = [mul(v, v) for v in s]
    return r
def om_rs(xi, rp, p):
    r = 0
    for x in xi: r ^= mul(x, eq(rp, p)); rp = [mul(v, v) for v in rp]
    return r
def verify(tr, H, P, caps, claims, absorb_rows=False, log=None):
    """P: groups (log rows, log columns, log inverse rate, queries, column ids of each tree) and levels (fold, rate, queries).
    claims[j]: (row point, column point, bit point, value) on the bits of group j. Returns the gap of the last test."""
    groups, levels = P; st = {'h': 0}; drawn = []
    tr.absorb([d for group in caps for cap in group for d in cap] + [e for cl in claims for c in cl for e in (*c[0], *c[1], *c[2], c[3])])
    def rounds(k, tag):
        out = []
        for i in range(k):
            c0, c2 = tr.read(2, ('round', tag, i == k - 1, st['h'])); y = tr.chal()
            st['h'] = c0 ^ mul(y, st['h'] ^ c2 ^ mul(y, c2)); out.append(y); tr.bound(tag, y)
        return out[::-1]
    red = []
    for j, (m, kap, *_) in enumerate(groups):
        u = tr.chal(); st['h'] = 0; g = 1; cl = claims[j]; us = []
        for c in cl: st['h'] ^= mul(g, c[3]); us.append(g); g = mul(g, u)
        if j == 0: pr, pc, ps, w = *cl[0][:3], 1
        else:
            tr.note(('batch', us)); pr, pc, ps = rounds(m, 'a'), rounds(kap, 'a'), rounds(6, 'a')
            w = dot(us, [mul(eq(c[0], pr), mul(eq(c[1], pc), eq(c[2], ps))) for c in cl])
        e = eq_table(mul, ps); sl = tr.read(64, ('slices', j, pr, pc, e, w, st['h']))
        if mul(w, dot(e, sl)) != st['h']: raise Refused('slices')
        xi = xis((tr.chal(), tr.chal())); st['h'] = t_rs(xi, sl); tr.note(('ring', j, xi, pr + pc, st['h']))
        cp = rounds(kap, ('col', j)); red.append((st['h'], xi, pr + pc, cp))
    st['h'] = red[0][0]; terms = [[('ring', 0), groups[0][0], None, 1, {}]]; size, prev, joined = groups[0][0], None, False
    for l in range(len(levels) + 1):
        join = not joined and groups[1][0] == size; last = l == len(levels); tot = size + join
        if join:
            z = tr.chal(); st['h'] ^= mul(z, red[1][0]); terms.append([('ring', 1), size, size, z, {}]); joined = True; tr.note(('join', z))
        if last: fin = tr.read(1 << tot, ('fin',))
        else:
            d = tot - levels[l][0] + levels[l][1]; cb = min(d, levels[l][2].bit_length())
            nxt = (tr.read(1 << cb, ('cap', l, cb)), d, cb, levels[l][2]); zd = tr.chal(); vd = tr.read(1, ('ood', zd))[0]
        sets = [(0, None) if l == 0 else (None, prev)] + ([(1, None)] if join else [])
        iw = tr.chal(); rnd = random.Random(iw); gq = None if absorb_rows else tr.chal(); ys, xs, who = [], [], []
        for j, lv in sets:
            if j is None: trees, t, wt = [(('L', l - 1), lv[0], lv[1], lv[2], None)], lv[3], eq_table(mul, pt)
            else:
                m, kap, rate, t, ids = groups[j]; wt = eq_table(mul, red[j][3])
                trees = [((j, o), caps[j][o], m + rate, min(m + rate, t.bit_length()), c) for o, c in enumerate(ids)]
            x = [rnd.getrandbits(trees[0][2]) for _ in range(t)]; y = [0] * t
            for name, cap, d, cb, ids in trees:
                for q in range(t):
                    row, path = tr.hint((name, x[q], d - cb)); cur, pos = H.row(row), x[q]
                    for s in path: cur = H.node(s, cur) if pos & 1 else H.node(cur, s); pos >>= 1
                    if len(path) != d - cb or cur != cap[pos]: raise Refused('merkle')
                    if absorb_rows: tr.absorb(row)
                    y[q] ^= dot(wt, [sum(row[4 * i + k] << 64 * k for k in range(4)) for i in range(len(row) // 4)]) if ids is None else dot([wt[c] for c in ids], row)
                who.append((name, len(ys), t, wt, ids))
            ys += y; xs.append(x)
        if absorb_rows: gq = tr.chal()
        pw = [1]
        for _ in range(len(ys) + 1): pw.append(mul(pw[-1], gq))
        co = pw[2:][::-1]; st['h'] ^= dot(co, ys); at = 0
        if not last: st['h'] ^= mul(gq, vd); terms.append([('ood', zd), tot, None, gq, {}])
        for k, x in enumerate(xs): terms.append([('rows', x, co[at:at + len(x)]), size, size if k else None, 1, {}]); at += len(x)
        tr.note(('terms', None if last else (zd, gq), [(k, x, terms[k - len(xs)][0][2]) for k, x in enumerate(xs)], size, tot))
        if log is not None: log += [(w, co, len(drawn)) for w in who]
        k = tot if last else levels[l][0]; pt = rounds(k, 'run'); drawn += pt[::-1]
        for i in range(k - 1, -1, -1):
            pos = tot - k + i
            for t in terms:
                if pos < t[1]: t[1] = pos; t[4][pos] = pt[i]
                else: t[3] = mul(t[3], pt[i] if t[2] == pos else 1 ^ pt[i]); t[2] = None
        size, prev = tot - k, None if last else nxt
    w = 0
    for kind, _, _, sc, own in terms:
        r = [own[b] for b in range(len(own))]
        if kind[0] == 'ring': v = om_rs(red[kind[1]][1], red[kind[1]][2], r + red[kind[1]][3])
        elif kind[0] == 'ood':
            v, z = 1, kind[1]
            for b in range(len(r) - 1, -1, -1): v = mul(v, 1 ^ r[b] ^ mul(r[b], z)); z = mul(z, z)
        else:
            v = 0
            for x, c in zip(kind[1], kind[2]):
                for b, rb in enumerate(r): c = mul(c, 1 ^ rb ^ mul(rb, cm(x >> b)))
                v ^= c
        w ^= mul(sc, v)
    f = dot(eq_table(mul, pt), fin)
    if f == 0 or 0 in drawn: raise Refused('pole')
    if log is not None: log.append(drawn)
    return mul(w, f) ^ st['h']
Tr.bound = Tr.note = lambda self, *a: None
def check(P, H, stmt, caps, claims, msgs, hints, absorb_rows=False):
    try: return 'accept' if verify(Tr(stmt, list(msgs), list(hints)), H, P, caps, claims, absorb_rows) == 0 else 'final'
    except Refused as e: return str(e)

# ---- provers: each is a transcript that writes what the verifier reads ----
def enc(a, x):
    a = list(a)
    while len(a) > 1:
        h = len(a) // 2; z = cm(x >> h.bit_length() - 1); a = [a[j] ^ mul(z, a[j + h]) for j in range(h)]
    return a[0]
def tree(H, rows, cb):
    lv = [[H.row(r) for r in rows]]
    while len(lv[-1]) > 1 << cb: lv.append([H.node(a, b) for a, b in zip(lv[-1][::2], lv[-1][1::2])])
    return rows, lv
def tensor(fs):
    t = [1]
    for z in fs: t += [mul(v, z) for v in t]
    return t
class Writer(Tr):
    def __init__(self, stmt): super().__init__(stmt); self.msgs, self.hints = [], []
    def read(self, n, what): v = self.say(n, what); self.msgs.append(v); self.absorb(v); return v
    def hint(self, what): v = self.show(*what); self.hints.append(v); return v
class Honest(Writer):
    def __init__(self, stmt, H, P, tables, claims, late=None):
        super().__init__(stmt); self.H, self.P, self.T, self.cl, self.late, self.wf, self.trees = H, P, tables, claims, late, {}, {}
        for j in (0, 1): self.commit(j)
    def commit(self, j):
        m, kap, rate, t, ids = self.P[0][j]
        for o, cs in enumerate(ids): self.trees[(j, o)] = tree(self.H, [[enc(self.T[j][c], x) for c in cs] for x in range(1 << m + rate)], min(m + rate, t.bit_length()))
    def caps(self): return [[self.trees[(j, o)][1][-1] for o in range(len(g[4]))] for j, g in enumerate(self.P[0])]
    def note(self, w):
        if w[0] == 'batch':
            m, kap = self.P[0][1][:2]; W = [0] * (64 << m + kap)
            for u, c in zip(w[1], self.cl[1]): W = [a ^ mul(u, b) for a, b in zip(W, eq_table(mul, c[2] + c[1] + c[0]))]
            self.wf['a'] = [W, [self.T[1][c][r] >> b & 1 for r in range(1 << m) for c in range(1 << kap) for b in range(64)]]
        elif w[0] == 'ring':
            e = eq_table(mul, w[3]); W = [0] * len(e)
            for x in w[2]: W = [a ^ mul(x, b) for a, b in zip(W, e)]; e = [mul(v, v) for v in e]
            if w[1] == 0 and self.late: self.late(self, W, w[4])
            self.wf[('col', w[1])] = [W, [v for col in self.T[w[1]] for v in col]]
        elif w[0] == 'join':
            a, b = self.wf['run'], self.wf[('col', 1)]; self.wf['run'] = [a[0] + [mul(w[1], v) for v in b[0]], a[1] + b[1]]
        elif w[0] == 'terms':
            W, (_, ood, rows, size, tot) = self.wf['run'][0], w
            if ood:
                for y, v in enumerate(self.zt): W[y] ^= mul(ood[1], v)
            for k, xs, co in rows:
                for x, c in zip(xs, co):
                    for y, v in enumerate(tensor([cm(x >> b) for b in range(size)])): W[y + (k << size)] ^= mul(c, v)
    def bound(self, tag, y):
        self.wf[tag] = [[a ^ mul(y, a ^ b) for a, b in zip(t[:len(t) // 2], t[len(t) // 2:])] for t in self.wf[tag]]
    def say(self, n, what):
        if what[0] != 'round' and 'run' not in self.wf and what[0] in ('cap', 'fin'): self.wf['run'] = self.wf[('col', 0)]
        if what[0] == 'round':
            W, F = self.wf[what[1]]; h = len(W) // 2
            return [dot(W[:h], F[:h]), dot([a ^ b for a, b in zip(W[:h], W[h:])], [a ^ b for a, b in zip(F[:h], F[h:])])]
        if what[0] == 'slices':
            if what[1] == 0 and self.late: return solved(random.Random(5), *what[4:])
            e, s = eq_table(mul, what[2] + what[3]), [0] * 64
            for v, word in zip(e, (v for col in self.T[what[1]] for v in col)):
                for b in range(64):
                    if word >> b & 1: s[b] ^= v
            return s
        F = self.wf['run'][1]
        if what[0] == 'fin': return list(F)
        if what[0] == 'cap':
            f, rate, _ = self.P[1][what[1]]; h = len(F) >> f
            self.trees[('L', what[1])] = tree(self.H, [limbs([enc(F[j * h:(j + 1) * h], x) for j in range(1 << f)]) for x in range(h << rate)], what[2])
            return self.trees[('L', what[1])][1][-1]
        zs, z = [], what[1]
        for _ in range(len(F).bit_length() - 1): zs.append(z); z = mul(z, z)
        self.zt = tensor(zs[::-1]); return [dot(self.zt, F)]
    def show(self, name, x, ht): rows, lv = self.trees[name]; return rows[x], [lv[i][x >> i ^ 1] for i in range(ht)]
def solved(rnd, e, w, h):
    """Random slices, the first one set so that the test on them passes."""
    s = [0] + [rnd.getrandbits(256) for _ in range(63)]; s[0] = mul(mul(h, inv4(w)) ^ dot(e, s), inv4(e[0])); return s
def collide(H, words, rnd):
    seen = {}
    while True:
        r = [0] * (words - 1) + [rnd.getrandbits(64)]; d = H.row(r)
        if seen.setdefault(d, r) != r: return seen[d], r
def chain(H, row, ht):
    out = [H.row(row)]
    for _ in range(ht): out.append(H.node(out[-1], out[-1]))
    return out
class Forger(Writer):
    """Every leaf of a tree holds one digest. No table is used, and every message but the slices is random."""
    def __init__(self, stmt, H, P, pairs, seed, last=None, force=None):
        super().__init__(stmt); self.H, self.P, self.pairs, self.r, self.last, self.force, self.names = H, P, pairs, random.Random(seed), last, force, []
        self.left = sum(l[0] for l in P[1]) + self.fin_vars()
    def fin_vars(self): return self.P[0][0][0] + 1 - sum(l[0] for l in self.P[1])
    def words(self, name): return 4 << self.P[1][name[1]][0] if name[0] == 'L' else len(self.P[0][name[0]][4][name[1]])
    def base(self, name): w = self.words(name); return self.pairs.get(w, ([0] * w,))[0]
    def caps(self): return [[[chain(self.H, self.base((j, o)), m + r - t.bit_length())[-1]] * (1 << t.bit_length()) for o in range(len(ids))] for j, (m, k, r, t, ids) in enumerate(self.P[0])]
    def say(self, n, what):
        if what[0] == 'slices': return solved(self.r, *what[4:])
        if what[0] == 'cap':
            l = what[1]; tot = self.left - sum(0 for _ in ()) - (1 if l == 0 else 0); d = tot - self.P[1][l][0] + self.P[1][l][1]
            return [chain(self.H, self.base(('L', l)), d - what[2])[-1]] * n
        if what[0] == 'round' and what[1] == 'run':
            self.left -= 1
            if self.left == 0 and self.last is not None: self.before = (self.s, self.n); return list(self.last)
        return [self.r.getrandbits(256) for _ in range(n)]
    def chal(self):
        y = super().chal(); return self.force if self.left == 0 and self.force is not None else y
    def show(self, name, x, ht): self.names.append(name); return self.base(name), chain(self.H, self.base(name), ht)[:ht]
REAL = ([(20, 7, 4, 104, [list(range(119))]), (15, 7, 6, 72, [list(range(14)), list(range(64, 98))])], [(5, 7, 64), (5, 10, 44)])
def forge(H, pairs, rnd, trials=1, absorb_rows=False, P=REAL):
    stmt, seed = rnd.randbytes(32), rnd.random(); g = lambda k: [rnd.getrandbits(256) for _ in range(k)]
    claims = [[(g(m), g(k), g(6), g(1)[0]) for _ in range(1 if j == 0 else 7)] for j, (m, k, *_) in enumerate(P[0])]
    def run(last=None, force=None):
        F, log = Forger(stmt, H, P, pairs, seed, last, force), []; caps = F.caps()
        return F, log, caps, verify(F, H, P, caps, claims, absorb_rows, log)
    F, log, caps, gap = run((0, 0)); drawn = log.pop(); span, at = Span(), 0
    for (name, off, t, wt, ids), co, upto in log:
        pair = pairs.get(F.words(name))
        if pair:
            dl = [a ^ b for a, b in zip(*pair)]; lam = 1
            beta = dot([wt[c] for c in ids], dl) if ids else dot(wt, [sum(dl[4 * i + k] << 64 * k for k in range(4)) for i in range(len(dl) // 4)])
            for y in drawn[upto:-1]: lam = mul(lam, y)
            for q in range(t): span.add(mul(mul(lam, beta), co[off + q]), 1 << at + q)
        at += t
    y, used, last = drawn[-1], 1, [0, 0]; tag = span.solve(mul(gap, inv4(y)))
    if tag is None and trials > 1:      # the gap is quadratic in the last challenge: three values fix it
        pts = [(y, gap)] + [(z, run((0, 0), z)[3]) for z in (2, 3)]
        def at_y(v):
            s = 0
            for a, ga in pts:
                for b, _ in pts:
                    if b != a: ga = mul(ga, mul(v ^ b, inv4(a ^ b)))
                s ^= ga
            return s
        g0, g1, g2 = at_y(0), at_y(1), at_y(2); A = mul(g2 ^ g0 ^ mul(2, g1 ^ g0), inv4(6)); B = g1 ^ g0 ^ A
        while tag is None and used < trials:
            used += 1; last = [g0, rnd.getrandbits(256)]; t = Tr(b''); t.s = F.before[0]; t.absorb(last); y = t.chal()
            tag = span.solve(B ^ last[1] ^ mul(y, A ^ last[1]))
    hints = [(pairs[F.words(n)][1] if (tag or 0) >> i & 1 else h[0], h[1]) for i, (n, h) in enumerate(zip(F.names, F.hints))]
    return check(P, H, stmt, caps, claims, F.msgs[:-1] + [last], hints, absorb_rows), span.rank(), used
def small(rnd, m0, bend=0, fixed=None, late=None, absorb_rows=False, false=0):
    P = ([(m0, 3, 2, 8, [list(range(7))]), (3, 3, 2, 6, [[0, 1], [4, 5, 6]])], [(m0 - 3, 2, 6), (1, 2, 5)]); H = Hash(fixed=fixed)
    T = [[[rnd.getrandbits(64) if any(c in o for o in ids) and not (late and j == 0) else 0 for _ in range(1 << m)] for c in range(1 << k)] for j, (m, k, _, _, ids) in enumerate(P[0])]
    g = lambda k: [rnd.getrandbits(256) for _ in range(k)]; claims = []
    for j, (m, k, *_) in enumerate(P[0]):
        claims.append([])
        for _ in range(1 + j):
            pr, pc, ps = g(m), g(k), g(6); eb = eq_table(mul, ps); v = 0
            for e, word in zip(eq_table(mul, pr + pc), (w for col in T[j] for w in col)):
                s = 0
                for b in range(64):
                    if word >> b & 1: s ^= eb[b]
                v ^= mul(e, s)
            claims[j].append((pr, pc, ps, g(1)[0] if late and j == 0 else v ^ false))
    pr = Honest(b'st', H, P, T, claims, late); caps = pr.caps()
    try: verify(pr, H, P, caps, claims, absorb_rows)
    except Refused as e: return str(e)
    if bend: pr.msgs[-2] = [pr.msgs[-2][0] ^ 1, pr.msgs[-2][1]]
    return check(P, H, b'st', caps, claims, pr.msgs, pr.hints, absorb_rows)
def line_attack(rnd, dim, fix=True):
    """Rows are absorbed before the batch challenge. The oracle is fixed on the rows g * delta, g in span(cb_0 .. cb_(dim-1))."""
    delta = [rnd.getrandbits(64) for _ in range(7)]; gs = [cm(x) for x in range(1 << dim)]
    rows = {tuple(kmul(g, d) for d in delta) for g in gs}
    def late(pr, W, target):      # choose the committed codeword after the claim is known
        span, names = Span(), []
        for j in (range(0, 256, 4) if dim == 8 else [0]):
            for i in range(dim):
                span.add(dot([W[j + 256 * c] for c in range(7)], [kmul(CB[i], d) for d in delta]), 1 << len(names)); names.append((j, i))
        tag = span.solve(target) or 0
        for n, (j, i) in enumerate(names):
            if tag >> n & 1:
                for c in range(7): pr.T[0][c][j] ^= kmul(CB[i], delta[c])
        pr.commit(0)
    return small(rnd, 8, fixed=lambda ws: fix and tuple(ws) in rows, late=late, absorb_rows=True)
if __name__ == '__main__':
    rnd = random.Random(3)
    got = small(rnd, 5), small(rnd, 5, bend=1), small(rnd, 5, false=1)
    assert got == ('accept', 'final', 'slices')
    print('honest prover, small schedule: %s ; controls, one message bent: %s , a false claim: %s' % got)
    H = Hash(b'constant'); pairs = {w: collide(H, w, rnd) for w in (128, 119, 14, 34)}; pick = lambda *ws: {w: pairs[w] for w in ws}
    def show(name, r):
        print(name, dict(Counter(v for v, _, _ in r)), 'ranks', sorted({k for _, k, _ in r}), 'trials', sorted(u for _, _, u in r))
        assert all((v == 'accept') != name.startswith('control') for v, _, _ in r)
    show('three collisions (128, 119, 14), random false claims:', [forge(H, pick(128, 119, 14), rnd) for _ in range(20)])
    show('three collisions (119, 14, 34), 248 bits, up to 4,096 trials:', [forge(H, pick(119, 14, 34), rnd, 4096) for _ in range(5)])
    show('three collisions (128, 14, 34), 252 bits, up to 4,096 trials:', [forge(H, pick(128, 14, 34), rnd, 4096) for _ in range(5)])
    show('control, two collisions (128, 119), one trial:', [forge(H, pick(128, 119), rnd) for _ in range(5)])
    show('control, trees salted after the collisions were stored:', [forge(Hash(rnd.randbytes(40)), pick(128, 119, 14), rnd) for _ in range(5)])
    show('control, rows absorbed before the batch challenge:', [forge(H, pick(128, 119, 14), rnd, absorb_rows=True) for _ in range(3)])
    assert all(power(kmul, cm(x >> 16), 256) == cm(x >> 16) for x in range(0, 1 << 24, 1 << 16)) and power(kmul, cm(256), 256) != cm(256)
    got = line_attack(rnd, 8), line_attack(rnd, 1), line_attack(rnd, 8, False)
    assert got == ('accept', 'final', 'merkle')
    print('rows absorbed, oracle fixed on 256 rows of one line over GF(2^8): %s ; controls, fixed on two rows: %s , on none: %s' % got)
