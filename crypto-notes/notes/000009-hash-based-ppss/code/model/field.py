"""Models over a field: the linear variant (two rounds; interacting servers) and the one-round protocol for T > 2 f0.

Worlds q = 0..m run side by side on separate symbols; the password of world q is word q, and word 0 is never guessed.
A value is a tuple over the worlds.  Word q counts as tested once the view can test it or an honest branch differs from world 0.
"""
import itertools
from search import *

def vadd(*xs): return tuple(sum(t[1:], t[0]) for t in zip(*xs))
def vsub(a, b): return tuple(x - y for x, y in zip(a, b))
def vmul(a, b): return tuple(x * y for x, y in zip(a, b))
def vk(a, c): return tuple(x * c for x in a)

class Base(Model):
    depth = 60; budget = 6; know = 0; over = 0; typo = 0; U = 1; B = 9; L = 1; m = 2; at = 1; kinds = 'gmc'
    def base(self):
        w = World(); self.nf = self.T if self.on('beyond-T-corrupt') else self.f + self.on('one-more-corrupt')
        if self.know or self.over: self.m = 0
        self.W = range(self.m + 1); self.srv = tuple(range(1, self.N + 1)); self.Cr = self.srv[self.at - 1:self.at - 1 + self.nf]; self.Hn = tuple(k for k in self.srv if k not in self.Cr)
        self.sets = list(itertools.combinations(self.srv, self.T)); self.memo = {}
        self.P, self.s = self.vs('pw'), self.vs('s'); self.ty = (sym('typo'),) + tuple(self.P[q] + q for q in self.W if q)
        self.C, self.K = self.H2(self.s, self.P)
        w.learn(self.C, () if self.over else self.K)
        if self.know: w.learn(self.P, self.s)
        else: w.secret('the difference of two typed passwords', self.P[0] - self.ty[0])
        for n in range(self.U): w.add(('c', n), v={'ph': 0})
        return w
    def vs(self, *name): return tuple(sym(name + (q,)) for q in self.W)
    def vc(self, n): return tuple(const(n) for q in self.W)
    def word(self, g):
        return tuple(self.P[q] if q == g or (self.on('encoding-collides') and q and g) else const(10**9 + g) for q in self.W)
    def guesses(self, w):
        if self.know or self.over: return [0]
        u = w.marks('guessed'); return sorted(u) + ([len(u) + 1] if len(u) < self.m else [])
    def H2(self, s, p):
        if self.on('h2-no-password'): p = self.vc(0)
        return tuple(oracle('H2C', a, b) for a, b in zip(s, p)), tuple(oracle('H2K', a, b) for a, b in zip(s, p))
    def teq(self, w, a, b):
        r = [x == y for x, y in zip(a, b)]
        for q in self.W:
            if r[q] != r[0]: w.mark('tested', q)
        return r[0]
    def output(self, w, p, sp, C):
        C2, K2 = self.H2(sp, p.v['pw'])
        if self.on('no-test-of-C') or self.teq(w, C2, C):
            w.never(K2[0] != self.K[0], 'an honest client returns a false key'); p.v['ph'] = 'K'; return True
        p.v['ph'] = 'bot'; return False
    def forged(self, w):
        x = self.H2(vadd(self.s, self.vc(1)), self.P)[0]
        return [(1, x)] if w.can(x[0]) else []
    def counted(self, w, p, sess):
        if p.d['cnt'] >= self.B and not self.on('no-count'): raise Refuse
        p.d['cnt'] += 1; w.count('answers of server %d' % p.i, self.B)
        if sess[0] == 'a': w.count('qS')
    def tests(self, w):
        key = (w.hp, len(w.K.rows)); t = self.memo.get(key)
        if t is None:
            K = w.K.recomputing(); K.track = []; t = []
            for q in self.W:
                n = len(K.track); K.add(self.P[q])
                if len(K.track) > n: t.append(q)
            self.memo[key] = t
        return t
    def check(self, w):
        if self.nf == self.T: return w.never(w.can(self.P[0]), 'the password without a search')
        if self.over: return w.never(w.can(self.K[0]) and w.ghost.get('qS', 0) < self.T - self.nf, 'K with fewer than T - f answers')
        Model.check(self, w)
        if self.know: return
        t = self.tests(w); w.never(0 in t, 'the view tests a password that was never tried')
        for q in t: w.mark('tested', q)
        n, qs = len(w.marks('tested')), w.ghost.get('qS', 0)
        w.never(n > qs // (self.T - self.nf), '%d passwords tested with %d answers' % (n, qs))
    def at_rest(self, w):
        if not w.ghost.get('dev'):
            for n in range(self.U):
                v = w.procs[('c', n)].v
                w.never(v['ph'] != ('bot' if v.get('pw') == self.ty else 'K'), 'an undisturbed recovery does not end as it should')
    def done(self, w): return bool(w.marks('tested')) if not self.U else all(w.procs[('c', n)].v['ph'] in ('K', 'bot') for n in range(self.U))
    def moves(self, w, budget, rng):
        for mv in self.moves2(w, budget, rng):
            if mv[0] > budget: continue
            yield mv if mv[0] == 0 or w.ghost.get('dev') else (mv[0], mv[1], self.dev, mv[2]) + mv[3:]
    def dev(self, w, fn, *a): fn(w, *a); w.ghost['dev'] = 1
    def all(self, w, fn, ks, *a):
        if not [k for k in ks if w.attempt(fn, k, *a)]: raise Refuse
    def parts(self, ks):
        yield 0, tuple(ks)
        if len(ks) > 1:
            for k in ks: yield 1, (k,)
    def resets(self, w):
        k = self.Hn[0]
        if self.on('rollback'):
            if k not in w.snaps: yield 1, ('snapshot', k), World.snapshot, k, True
            else: yield 1, ('rollback', k), World.rollback, k
        if w.procs[k].v: yield 1, ('restart', k), World.restart, k
    def features(self, w):
        return (tuple((k, p.v.get('ph'), len(p.v), p.d.get('cnt'), len(p.d.get('marks', ()))) for k, p in w.procs.items()), frozenset(w.ghost.items()), len(w.snaps))

class Linear(Base):
    def dealt(self, name, k, z):
        if not 0 < z[1] <= self.L: return self.vc(0)
        key = None if self.on(name + '-not-fresh') or (name != 'u' and self.on('line-dealt-once')) else z[1] if self.on('dealt-by-index') else z
        return self.vs('u' if self.on('one-value-for-u-a-w') else name, k, key)
    def us(self, z): return vadd(*[self.dealt('u', k, z) for k in z[0]])
    def r(self, k, z, d): return vadd(vmul(self.dealt('a', k, z), d), self.dealt('w', k, z))
    def cz(self, z):
        if not 0 < z[1] <= self.L: return self.vc(0)
        x = self.memo.get(z)
        if x is None:
            d = vsub(self.P, self.us(z)); x = self.memo[z] = vsub(self.s, vadd(*[self.r(k, z, d) for k in z[0]]))
        return x
    def start(self):
        w = self.base(); self.tk = [(S, j) for S in self.sets for j in range(1, self.L + 1)]
        for k in self.Hn: w.add(k, d={'marks': frozenset(), 'cnt': 0, 'ans': frozenset()})
        for k in self.Cr:
            for z in self.tk:
                if k in z[0]: w.learn([self.dealt(x, k, z) for x in 'uaw'], self.cz(z))
        return w
    def first(self, w, k, S):
        return next((j for j in range(1, self.L + 1) if (S, j) not in w.procs[k].d['marks']), None)
    def ds(self, w, z):
        if w.can(self.us(z)[0]):
            for g in self.guesses(w): yield ('guess', g), vsub(self.word(g), self.us(z))
        for n, (d,) in enumerate(w.seen('d')): yield ('seen', n), d; yield ('seen-1', n), vsub(d, self.vc(1))
        yield ('const', 7), self.vc(7)
    def begin(self, w, n, S):
        p = w.proc(('c', n)); p.v = {'ph': 1, 'S': S, 'pw': self.ty if self.typo and n == 0 else self.P, 'rep': {}, 'r': {}, 'asked': ()}
        return p

class Lin2(Linear):
    """The two-round protocol with the values of the linear variant; the adversary picks j* of line 2."""
    def line1(self, w, k, sess, S, j):
        p = w.proc(k)
        if j is None: j = self.first(w, k, S)
        elif (S, j) in p.d['marks'] and not self.on('no-test-of-mark'): raise Refuse
        if j is None or j > self.L and not self.on('absent-as-zero'): raise Refuse
        z = (S, j)
        if not self.on('no-mark'): p.d['marks'] |= {z}
        p.v[sess] = p.v.get(sess, frozenset()) | {z}
        rep = (j, self.dealt('u', k, z), self.cz(z), self.C)
        if sess[0] == 'a': w.send('rep', k, sess, S, rep)
        else: w.proc(sess).v['rep'][k] = rep
    def line4(self, w, k, sess, z, d, lab=None):
        p = w.proc(k)
        if z not in p.v.get(sess, ()) and not self.on('no-session-test'): raise Refuse
        a = (z, d[0]) if self.on('one-answer-for-each-d') else z
        st, f = (p.v, ('ans', sess)) if self.on('answers-kept-in-session') else (p.d, 'ans')
        if a in st.get(f, ()) and not self.on('second-answer'): raise Refuse
        self.counted(w, p, sess); st[f] = st.get(f, frozenset()) | {a}
        if sess[0] == 'a':
            w.send('ans', k, z, self.r(k, z, d))
            if lab[0] == 'guess': w.mark('guessed', lab[1])
        else: w.proc(sess).v['r'][k] = self.r(k, z, d)
    def ask(self, w, n, k, j):
        p = w.proc(('c', n)); p.v['asked'] += (k,); w.attempt(self.line1, k, ('c', n), p.v['S'], j)
    def line3(self, w, n, cr):
        p = w.proc(('c', n)); S = p.v['S']; rep = {**p.v['rep'], **cr}; j, _, c, C = rep[S[0]]
        ok = all(rep[k][0] == j for k in S) or self.on('no-agree-j')
        ok = ok and (self.on('no-agree-c') or all(self.teq(w, rep[k][2], c) for k in S))
        ok = ok and (self.on('no-agree-C') or all(self.teq(w, rep[k][3], C) for k in S))
        if not ok: p.v['ph'] = 'bot'; return
        d = vsub(p.v['pw'], vadd(*[rep[k][1] for k in S])); p.v.update(ph=3, z=(S, j), c=c, C=C, d=d, r={})
        if cr: w.send('d', d)
    def line5(self, w, n, cr):
        p = w.proc(('c', n)); r = {**p.v['r'], **cr}
        if not self.output(w, p, vadd(p.v['c'], *r.values()), p.v['C']) and self.on('second-d') and p.v['pw'] == self.ty: p.v.update(ph=1, pw=self.P)
    def moves2(self, w, budget, rng):
        for n in range(self.U):
            v = w.procs[('c', n)].v; me = ('c', n)
            if n and w.procs[('c', n - 1)].v['ph'] == 0: break
            if v['ph'] == 0:
                for i, S in enumerate(self.sets): yield min(i, 1), ('begin', n, S), self.begin, n, S
                continue
            if v['ph'] not in (1, 3): continue
            S = v['S']; hn = [k for k in S if k in self.Hn]; cr = [k for k in S if k in self.Cr]
            if v['ph'] == 1:
                miss = [k for k in hn if k not in v['rep']]
                for k in miss[:1] if not budget else miss: yield int(k != miss[0]), ('line1', n, k), self.line1, k, me, S, None
                if miss: continue
                for k in hn:
                    if k not in v['asked']:
                        for j in range(1, self.L + 2):
                            if j != v['rep'][k][0]: yield 1, ('line2', n, k, j), self.ask, n, k, j
                j = v['rep'][hn[0]][0]; z = (S, j); slots = []
                for k in cr:
                    h = (j, self.dealt('u', k, z), self.cz(z), self.C); one = self.vc(1)
                    s = [(0, h), (1, (j, vadd(h[1], one), h[2], h[3])), (1, (j, h[1], vadd(h[2], one), h[3]))]
                    s += [(c, (j, h[1], h[2], x)) for c, x in self.forged(w)]
                    s += [(1, (i, self.dealt('u', k, (S, i)), self.cz((S, x)), self.C)) for i in range(1, self.L + 1) if i != j for x in (i, j)]
                    slots.append(s)
                for c, ch in pick(slots, budget, rng): yield c, ('line3', n, ch and [repr(x[0]) + repr([y[0] for y in x[1:]]) for x in ch]), self.line3, n, dict(zip(cr, ch))
            else:
                miss = [k for k in hn if k not in v['r']]
                for k in miss: yield int(k != miss[0]), ('line4', n, k), self.line4, k, me, v['z'], v['d']
                if miss: continue
                slots = [[(0, self.r(k, v['z'], v['d'])), (1, vadd(self.r(k, v['z'], v['d']), self.vc(1)))] for k in cr]
                for c, ch in pick(slots, budget, rng): yield c, ('line5', n, c), self.line5, n, dict(zip(cr, ch))
        if budget < 1 or self.know: return
        a = ('a', 0)
        for S in self.sets:
            hn = [k for k in S if k in self.Hn]
            for c, ks in self.parts(hn):
                for j in [None] + list(range(1, self.L + 1)): yield 1 + c, ('a-line1', S, j, ks), self.all, self.line1, ks, a, S, j
        for z in self.tk:
            hn = [k for k in z[0] if k in self.Hn]
            for lab, d in self.ds(w, z):
                for c, ks in self.parts(hn): yield 1 + c, ('a-line4', z, lab, ks), self.all, self.line4, ks, a, z, d, lab
        yield from self.resets(w)

class Lin1(Linear):
    """The linear variant with interacting servers.  The adversary controls the links among them and chooses j at each server (0: a ticket for its own name)."""
    def shares(self, n, S, pw):
        if self.on('shares-not-random'): return {k: pw if k == S[0] else self.vc(0) for k in S}
        r = {k: self.vs('p', 'kept', i) if self.on('shares-kept') else self.vs('p', n, k) for i, k in enumerate(S[:-1])}; r[S[-1]] = vsub(pw, vadd(*r.values())); return r
    def begin1(self, w, n, S):
        p = self.begin(w, n, S); sh = p.v['sh'] = self.shares(n, S, p.v['pw'])
        w.learn([sh[k] for k in S if k in self.Cr or self.on('shares-to-all') and set(S) & set(self.Cr)])
    def agree(self, w, k, sess, S, x, j):
        p = w.proc(k); old = p.v.get(sess)
        if old and not self.on('agree-again'): raise Refuse
        if j is None: j = self.first(w, k, S)
        elif (S, j) in p.d['marks'] and not self.on('no-test-of-mark'): raise Refuse
        if j is None or j > self.L and not self.on('absent-as-zero') or j == 0 and not self.on('id-from-servers'): raise Refuse
        late = self.on('open-before-mark')
        if not late and not self.on('no-mark'): p.d['marks'] |= {(S, j)}
        p.v[sess] = (S, j, x, 'mark' if late else 'open'); w.send('open', k, sess, (S, j), vsub(x, self.dealt('u', k, (S, j))))
    def late(self, w, k, sess):
        p = w.proc(k); S, j, x, _ = p.v[sess]; p.d['marks'] |= {(S, j)}; p.v[sess] = (S, j, x, 'open')
    def answer(self, w, k, sess, d, lab=None, to=None):
        p = w.proc(k); st = p.v.get(sess)
        if not st or st[3] == 'mark' or (st[3] == 'done' and not self.on('second-answer')): raise Refuse
        if to and not self.on('answer-to-any-client'): raise Refuse
        S, j, x, _ = st; z = (S, j); to = to or sess
        self.counted(w, p, to); p.v[sess] = (S, j, x, 'done'); r = self.r(k, z, d)
        if k == self.adder(S): r = vadd(r, self.cz(z))
        if to[0] == 'a':
            w.send('ans', k, z, r, self.C)
            if lab[0] == 'guess': w.mark('guessed', lab[1])
        else: w.proc(sess).v['r'].setdefault(k, (r, self.C))
    def adder(self, S): return S[-1] if self.on('adder-last') else S[0]
    def finish(self, w, n, cr):
        p = w.proc(('c', n)); S = p.v['S']; r = {**p.v['r'], **cr}; C = r[S[0]][1]
        if not self.on('C-from-one') and not all(self.teq(w, r[k][1], C) for k in S): p.v['ph'] = 'bot'; return
        self.output(w, p, vadd(*[r[k][0] for k in S]), C)
    def honest_d(self, w, v, k):
        S = v['S']; j = w.procs[k].v[self.me][1]; o = {e[0]: e[3] for e in w.seen('open') if e[1] == self.me and e[2] == (S, j)}
        if any(i not in o for i in S if i in self.Hn): return None
        return vadd(*[o[i] if i in o else vsub(v['sh'][i], self.dealt('u', i, (S, j))) for i in S])
    def moves2(self, w, budget, rng):
        a = ('a', 0)
        for k in self.Hn:
            for sess, st in w.procs[k].v.items():
                if st[3] == 'mark': yield 0, ('mark', k, sess), self.late, k, sess
        for n in range(self.U):
            v = w.procs[('c', n)].v; me = self.me = ('c', n)
            if n and w.procs[('c', n - 1)].v['ph'] == 0: break
            if v['ph'] == 0:
                for i, S in enumerate(self.sets): yield min(i, 1), ('begin', n, S), self.begin1, n, S
            if v['ph'] != 1: continue
            S = v['S']; hn = [k for k in S if k in self.Hn]; cr = [k for k in S if k in self.Cr]
            new = [k for k in hn if me not in w.procs[k].v and k not in v['r']]
            for k in hn:
                for j in [None] + list(range(self.L + 2)): yield int(j is not None or new[:1] != [k]), ('agree', n, k, j), self.agree, k, me, S, v['sh'][k], j
                if me not in w.procs[k].v: continue
                d = self.honest_d(w, v, k); z = w.procs[k].v[me][:2]
                if d:
                    if cr: yield 1, ('show', n, k), World.send, 'd', d
                    yield int(k in v['r']), ('answer', n, k), self.answer, k, me, d
                    yield 1, ('answer-a', n, k), self.answer, k, me, d, ('seen', 0), a
                if budget:
                    for lab, x in self.ds(w, z): yield 1, ('answer', n, k, lab), self.answer, k, me, x
            if all(k in v['r'] for k in hn):
                z = (S, (w.procs[hn[0]].v.get(me) or (S, 1))[1]); d = me in w.procs[hn[0]].v and self.honest_d(w, v, hn[0]) or self.vc(7); slots = []
                for k in cr:
                    r = self.r(k, z, d)
                    if k == self.adder(S): r = vadd(r, self.cz(z))
                    r1 = vadd(r, self.vc(1))
                    slots.append([(0, (r, self.C)), (1, (r1, self.C)), (1, (vsub(r, self.dealt('a', k, z)), self.C))] + [(c + 1, (r1, x)) for c, x in self.forged(w)])
                for c, ch in pick(slots, budget, rng): yield c, ('finish', n, c), self.finish, n, dict(zip(cr, ch))
        if budget < 1 or self.know: return
        for sess in (a, ('a', 1)):
            if sess != a and not any(a in w.procs[k].v for k in self.Hn): break
            for S in self.sets:
                hn = [k for k in S if k in self.Hn]
                for c, ks in self.parts(hn):
                    for j in [None] + list(range(1, self.L + 1)): yield 1 + c, ('a-agree', sess, S, j, ks), self.all, self.agree, ks, sess, S, self.vc(5), j
            zs = {w.procs[k].v[sess][:2] for k in self.Hn if sess in w.procs[k].v}
            for z in sorted(zs):
                hn = [k for k in z[0] if k in self.Hn]
                for lab, d in self.ds(w, z):
                    for c, ks in self.parts(hn): yield 1 + c, ('a-answer', sess, z, lab, ks), self.all, self.answer, ks, sess, d, lab
        yield from self.resets(w)

class One(Base):
    """One round for T > 2 f0, with f corrupt servers from the point 'at' on.  t: the context of a commitment (0 or 1 in requests of the adversary)."""
    def poly(self, name, x, deg, k):
        return tuple(share((name, q), x[q], deg, k) for q in self.W)
    def key(self, kind, A): return self.vs('key', 'p' if self.on('one-key-for-both') else kind, A)
    def start(self):
        w = self.base(); self.g = self.f0 + self.on('degree-too-high'); self.subs = list(itertools.combinations(self.srv, self.N - self.g))
        self.sdeg = self.g if self.on('s-degree-low') else self.T - 1
        for k in self.Hn: w.add(k, d={'cnt': 0})
        if self.U == 0: w.ghost['dev'] = 1
        for k in self.Cr:
            w.learn(self.poly('s', self.s, self.sdeg, k), self.poly('pw', self.P, self.g, k))
            w.learn([self.key('a', A) for A in self.subs if k in A], [self.key('z', tuple(sorted((k, i)))) for i in self.srv if i != k])
        return w
    def com(self, x, r, t=0):
        if self.on('com-binds-in-one-context'): x, t = vadd(x, self.vc(t)), 0
        return tuple(commit((t, a if not self.on('com-not-binding') else 0), b if not self.on('com-not-hiding') else 0) for a, b in zip(x, r))
    def on_(self, kind, S, lst, q):
        return (None if self.on(kind + '-not-on-S') else tuple(sorted(S)), None if self.on(kind + '-not-on-com') else tuple(c[q] for c in lst))
    def y(self, k, S, lst, x, own=False):
        a = self.vc(0); z = self.vc(0)
        for A in self.subs:
            if k in A:
                fa = interp({0: const(1), **{i: const(0) for i in self.srv if i not in A}}, k) if self.g else const(1)
                a = vadd(a, tuple(prf(self.key('a', A)[q], *self.on_('a', S, lst, q)) * fa for q in self.W))
                if self.on('zero-degree-low'): z = vadd(z, tuple(prf(self.key('a', A)[q], 'z', *self.on_('z', S, lst, q)) * fa * (k * lag(tuple(sorted(S)))[k]) for q in self.W))
        for i in S:
            if i != k and i in self.srv and not self.on('no-zero') and not self.on('zero-degree-low'):
                t = tuple(prf(self.key('z', tuple(sorted((k, i))))[q], *self.on_('z', S, lst, q)) for q in self.W); z = vadd(z, t) if (S.index(k) < S.index(i) if self.on('signs-by-position') else k < i) else vsub(z, t)
        if self.on('a-known-to-each'): a = tuple(prf(self.key('a', self.subs[0])[q], *self.on_('a', S, lst, q)) for q in self.W)
        t = vmul(a, vsub(self.vc(4), x)) if own else vadd(self.poly('s', self.s, self.sdeg, k), vmul(a, vsub(self.poly('pw', self.P, self.g, k), x)))
        return vadd(vk(t, lag(tuple(sorted(S)))[k]), z)
    def accepts(self, k, S, lst, x, r, t=0):
        if k not in S or (len(S) != self.T and not self.on('no-test-of-size')): return False
        if not set(S) <= set(self.srv) and not self.on('outsiders'): return False
        if tuple(sorted(S)) != tuple(S) and not (self.on('place-as-sent') or self.on('signs-by-position')): return False
        if len(lst) != len(S): return not lst and len(set(S)) == len(S) and self.on('own-absent')
        if len(set(S)) != len(S) and not self.on('size-with-repeats'): return False
        c = self.com(x, r, t)[0]; place = (S if self.on('place-as-sent') else sorted(S)).index(k)
        return self.on('no-own-check') or (any(c == e[0] for e in lst) if self.on('own-anywhere') else c == lst[place][0])
    def serve(self, w, k, sess, S, lst, opn, gs=(), own=False, t=0):
        x, r = opn[k]
        if not self.accepts(k, S, lst, x, r, t) or (own and not self.on('keys-not-for-id')): raise Refuse
        if own: w.send('own', k, S, self.y(k, S, lst, x, True)); return
        self.counted(w, w.proc(k), sess); y = self.y(k, S, lst, x)
        if sess[0] == 'a':
            for k2, S2, y2, _ in w.seen('ans'):
                if k2 != k: continue
                a, b = vk(y, lag(tuple(sorted(S2)))[k]), vk(y2, lag(tuple(sorted(S)))[k])
                for q in self.W:
                    if (a[q] == b[q]) != (a[0] == b[0]): w.mark('tested', q)
            w.send('ans', k, S, y, self.C)
            for g in gs: w.mark('guessed', g)
        else: w.proc(sess).v['r'][k] = (y, self.C)
    def begin(self, w, n, S):
        pw = self.ty if self.typo and n == 0 else self.P; name = ('x', 0 if self.on('coins-kept') else n)
        if self.on('coins-from-password'): x = {k: tuple(peval([pw[q]] + [H('coin', pw[q], i) for i in range(self.g)], k) for q in self.W) for k in S}
        else: x = {k: self.poly(name, pw, self.g - self.on('client-degree-low'), k) for k in S}
        opn = {k: (x[k], self.vs('rho', n, k)) for k in S}; lst = tuple(self.com(*opn[k]) for k in S)
        w.proc(('c', n)).v = {'ph': 1, 'S': S, 'pw': pw, 'r': {}, 'opn': opn, 'lst': lst}
        if set(S) & set(self.Cr): w.send('list', S, lst); w.learn([opn[k] for k in S if k in self.Cr], [opn[k][1] for k in S if self.on('openings-to-all')])
    def finish(self, w, n, cr):
        p = w.proc(('c', n)); S = p.v['S']; r = {**p.v['r'], **cr}
        if len(r) < len(S) and not self.on('sum-over-kept-replies'): raise Refuse
        S = [k for k in S if k in r]; C = r[S[0]][1]
        if not self.on('C-from-one') and not all(self.teq(w, r[k][1], C) for k in S): p.v['ph'] = 'bot'; return
        self.output(w, p, vadd(*[r[k][0] for k in S]), C)
    def opts(self, w):
        o = {}
        for g in self.guesses(w):
            o['g', g] = lambda k, g=g: self.word(g)
            if self.nf == self.g and self.nf:
                o['m', g] = lambda k, g=g: tuple(interp({0: self.word(g)[q], **{i: self.poly('pw', self.P, self.g, i)[q] for i in self.Cr}}, k) for q in self.W)
        o['c', 7] = lambda k: self.vc(7); o['c', 8] = lambda k: self.vc(8)
        return {x: y for x, y in o.items() if x[0] in self.kinds}
    def ask(self, w, ks, S, names, lst, opn, own=False, t=0):
        self.all(w, self.serve, ks, ('a', 0), S, lst, opn, [x[1] for x in names if x[0] in 'gm'], own, t)
        if all(lst != e[0] for e in w.seen('mine')): w.send('mine', lst, tuple(opn.values()), hidden=True)
    def moves2(self, w, budget, rng):
        for n in range(self.U):
            v = w.procs[('c', n)].v; me = ('c', n)
            if n and w.procs[('c', n - 1)].v['ph'] == 0: break
            if v['ph'] == 0:
                for i, S in enumerate(self.sets): yield min(i, 1), ('begin', n, S), self.begin, n, S
            for k in v.get('r', ()) if self.on('request-replayed') else (): yield 1, ('replay', n, k), self.serve, k, me, v['S'], v['lst'], v['opn']
            if v['ph'] != 1: continue
            S = v['S']; hn = [k for k in S if k in self.Hn]; cr = [k for k in S if k in self.Cr]; miss = [k for k in hn if k not in v['r']]
            for k in miss: yield int(k != miss[0]), ('serve', n, k), self.serve, k, me, S, v['lst'], v['opn']
            for c, x in self.forged(w) if miss and cr else (): yield c, ('finish-early', n), self.finish, n, {cr[0]: (vadd(self.s, self.vc(1)), x)}
            if not miss:
                slots = []
                for k in cr:
                    y = self.y(k, S, v['lst'], v['opn'][k][0]); y1 = vadd(y, self.vc(1))
                    slots.append([(0, (y, self.C)), (1, (y1, self.C))] + [(c + 1, (y1, x)) for c, x in self.forged(w)])
                for c, ch in pick(slots, budget, rng): yield c, ('finish', n, c), self.finish, n, dict(zip(cr, ch))
        if budget < 1 or self.know: return
        o = self.opts(w); rho = self.vc(10**8); sets = [(min(i, 1), S) for i, S in enumerate(self.sets)]
        sets += [(0, S) for n in range(1, self.N + 1) if n != self.T for S in itertools.combinations(self.srv, n)]
        sets += [(0, S) for S in itertools.combinations_with_replacement(self.srv, self.T) if len(set(S)) < self.T]
        sets += [(0, (self.Hn[0],) + tuple(range(self.N + i, self.N + self.T + i - 1))) for i in (1, 2)]
        for c0, S in sets:
            hn = [k for k in dict.fromkeys(S) if k in self.Hn]
            if not hn or not self.accepts(hn[0], S, [self.com(rho, rho)] * len(S), rho, rho): continue
            for names in itertools.product(o, repeat=len(hn)):
                c1 = 1 + c0 + (len(set(names)) > 1)
                if c1 > budget or (rng and rng.random() < 0.7): continue
                opn = {k: (o[names[hn.index(k)]](k) if k in hn else self.vc(8), rho) for k in S}; lst = tuple(self.com(*opn[k]) for k in S)
                for c, ks in self.parts(hn): yield c1 + c, ('a-ask', S, names, ks), self.ask, ks, S, names, lst, opn
                if self.accepts(hn[0], S, (), rho, rho): yield c1, ('a-empty', S, names), self.ask, hn, S, names, (), opn
        old = list(w.seen('mine')) + [(l, ()) for S, l in w.seen('list')]
        for n, (lst, opn) in enumerate(old):
            for S0 in self.sets:
                for S in itertools.permutations(S0):
                    hn = [k for k in S if k in self.Hn]
                    sl = [[(0, (x, e)) for x, e in [(('old', i), e) for i, e in enumerate(opn)] + [(x, (o[x](k), rho)) for x in o if x[0] != 'm'] if self.accepts(k, S, lst, *e)] for k in hn]
                    if S != S0 and not (self.on('place-as-sent') or self.on('signs-by-position')): continue
                    seen = set()
                    for c, ch in pick(sl, 0, rng):
                        key = tuple(e[0][0] for x, e in ch)
                        if key in seen: continue
                        seen.add(key); names = [x for x, e in ch]; op = {k: e for k, (x, e) in zip(hn, ch)}
                        yield 1, ('a-again', n, S, names), self.ask, hn, S, names, lst, op
                        yield 1, ('a-own-id', n, S, names), self.ask, hn, S, (), lst, op, True
                        for d in (0, 1): yield 1, ('a-context', n, S, names, d), self.ask, hn, S, names, lst, {k: (vsub(x, self.vc(d)), r) for k, (x, r) in op.items()}, False, 1

LIN = ['no-mark', 'no-test-of-mark', 'second-answer', 'u-not-fresh', 'a-not-fresh', 'w-not-fresh', 'line-dealt-once', 'one-value-for-u-a-w', 'dealt-by-index', 'no-test-of-C',
       'h2-no-password', 'rollback', 'encoding-collides', 'absent-as-zero', 'beyond-T-corrupt', 'no-count']
SUITES = [
 ('linear variant, two rounds', Lin2,
  [dict(N=2, T=2, f=1, L=2), dict(N=2, T=2, f=1, L=1, typo=1), dict(N=2, T=2, f=1, L=2, know=1), dict(N=3, T=3, f=1, L=2), dict(N=3, T=2, f=1, L=1), dict(N=2, T=2, f=1, L=2, B=1)],
  LIN + ['answers-kept-in-session', 'one-answer-for-each-d', 'no-session-test', 'second-d', 'no-agree-j', 'no-agree-c', 'no-agree-C']),
 ('linear variant, interacting servers', Lin1,
  [dict(N=2, T=2, f=1, L=2), dict(N=2, T=2, f=1, L=1, typo=1), dict(N=2, T=2, f=1, L=2, know=1), dict(N=3, T=3, f=1, L=2), dict(N=3, T=2, f=0, L=1), dict(N=2, T=2, f=1, L=2, B=1),
   dict(N=3, T=2, f=1, L=2, at=2, U=2)],
  LIN + ['agree-again', 'adder-last', 'open-before-mark', 'answer-to-any-client', 'shares-not-random', 'C-from-one', 'shares-kept', 'id-from-servers', 'shares-to-all']),
 ('one round', One,
  [dict(N=3, T=3, f0=1, f=1), dict(N=3, T=3, f0=1, f=1, typo=1, kinds='g'), dict(N=3, T=3, f0=1, f=1, know=1), dict(N=4, T=3, f0=1, f=1, at=2, kinds='m', U=0),
   dict(N=4, T=3, f0=1, f=1, kinds='gc', U=0), dict(N=3, T=3, f0=1, f=0), dict(N=4, T=4, f0=1, f=1, kinds='m', U=0), dict(N=3, T=3, f0=1, f=1, typo=1, U=2, kinds='g'),
   dict(N=3, T=3, f0=1, f=1, B=1), dict(N=3, T=3, f0=1, f=1, B=2, kinds='g'), dict(N=3, T=3, f0=1, f=2, over=1)],
  ['request-replayed', 'no-own-check', 'no-zero', 'a-not-on-S', 'a-not-on-com', 'z-not-on-S', 'z-not-on-com', 'com-not-hiding', 'com-not-binding', 'a-known-to-each', 'coins-from-password',
   'client-degree-low', 's-degree-low', 'zero-degree-low', 'keys-not-for-id', 'no-test-of-C', 'h2-no-password', 'one-more-corrupt', 'degree-too-high',
   'no-test-of-size', 'size-with-repeats', 'own-anywhere', 'place-as-sent', 'one-key-for-both', 'C-from-one', 'encoding-collides', 'coins-kept',
   'outsiders', 'own-absent', 'signs-by-position', 'openings-to-all', 'com-binds-in-one-context', 'sum-over-kept-replies', 'no-count'])]
