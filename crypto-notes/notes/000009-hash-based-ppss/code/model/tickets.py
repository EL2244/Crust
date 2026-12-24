"""Model of the two-round protocol (set-up and recovery) and of the refill variant.
A value that depends on the password is a tuple with one entry for each world q = 0..m; in world q the password is W[q].
The adversary may guess W[1..m] and never W[0].  A guess is tested if the view of world q can check it, or if a branch of an
honest party in world q differs from that in world 0; the run follows world 0."""
from search import *

ID = 'id'
ONE = const(1, 2)

class PPSS(Model):
    N = 2; T = 2; f = 1; L = 2; B = 2; U = 1; m = 2; E = 0; L2 = 1; typo = 0; mode = 'secret'; depth = 60; budget = 7
    def start(self):
        w = World(); self.cache = {}
        if self.mode != 'secret': self.m = 0
        self.Q = range(self.m + 1); self.all = tuple(range(1, self.N + 1)); self.Cs = self.all[:self.f]; self.Hn = self.all[self.f:]
        self.sets = list(subsets(self.all, self.T, self.T))
        self.IDX = [(0, j) for j in range(1, self.L + 1)] + [(e, j) for e in range(1, self.E + 1) for j in range(1, self.L2 + 1)]
        self.W = tuple(sym(('pw', q), m=2) for q in self.Q); self.s = tuple(sym(('s', q), m=2) for q in self.Q)
        self.sig = {k: sym(('sigma', k), m=2) for k in self.all}
        self.C, self.K, self.rho = (tuple(self.H2(b, self.s[q], self.W[q]) for q in self.Q) for b in 'CKR')
        self.c0 = {(S, i): self.cz(S, i, self.sig, self.s, self.W) for S in self.sets for i in self.IDX if i[0] == 0}
        self.first = (self.s, self.sig, self.C, self.K, self.c0); s2 = tuple(sym(('s2', q), m=2) for q in self.Q); g2 = {k: sym(('sigma2', k), m=2) for k in self.all}
        self.second = (s2, g2) + tuple(tuple(self.H2(b, s2[q], self.W[q]) for q in self.Q) for b in 'CK') + ({x: self.cz(*x, g2, s2, self.W) for x in self.c0},)
        for k in self.Hn: w.add(k, d=self.record(k))
        for k in self.Cs: w.learn(self.sig[k], self.C, [c for (S, i), c in self.c0.items() if k in S], self.rk(k) if self.E else ())
        if self.mode == 'secret': w.learn(self.K)
        if self.mode == 'output': w.learn(self.W, self.s, [self.typed(n, t) for n in range(self.U + 1) for t in range(2)])
        w.env.update(qS=0, ans={k: 0 for k in self.Hn}, wins={k: 0 for k in self.Hn}, cnt={k: 0 for k in self.Hn}, res={k: 0 for k in self.Hn}, cc={}, stray=0, calm=0)
        return w
    def record(self, k):
        return dict(marks=frozenset(), count={}, seed={0: self.sig[k]}, c={}, C=self.C, em=frozenset({0} if not self.on('first-range-unmarked') else ()), inst=frozenset({0}), own=True)
    # functions of the protocol
    def H2(self, b, s, pw): return oracle('H2' + ('K' if b == 'R' and self.on('mac-key-from-K') else b), ID, None if self.on('h2-no-s') and b == 'C' else s, None if self.on('h2-no-pw') else pw, m=2)
    def z(self, S, i, part):
        return (ID, None if self.on(part + '-no-S') else tuple(sorted(S)), None if self.on(part + '-no-range') else i[0], None if self.on(part + '-no-j') else self.alias(i[1]))
    def alias(self, j): return (j - 1) % 16 + 1
    def salt(self, sg, S, i): return sg if i[0] and self.on('seed-as-salt') else prf(sg, None if self.on('no-domain-bit') else 0, self.z(S, i, 'salt'), *(('',) if self.on('no-domain-bit') else ()), m=2)
    def D(self, S, i, us, pw):
        return oracle('H1', None if self.on('h1-no-ticket') else self.z(S, i, 'h1'), None if self.on('h1-no-salts') else tuple(us), None if self.on('h1-no-pw') else pw, m=2)
    def ans(self, sg, S, i, d):
        if type(d) is tuple and self.on('inputs-concatenated'): i, d = (i[0], i[1] + d[0]), d[1]
        return prf(sg, None if self.on('no-domain-bit') else 1, self.z(S, i, 'answer'), None if self.on('answer-no-d') else d, m=2)
    def cz(self, S, i, seeds, s, pw):
        ks = [k for k in S if k in seeds]; us = [self.salt(seeds[k], S, i) for k in ks]
        return tuple(sum((self.ans(seeds[k], S, i, self.D(S, i, us, pw[q])) for k in ks), s[q]) for q in self.Q)
    def rk(self, k, rho=None): return tuple(r if self.on('one-mac-key') else prf(r, 'rho', k, m=2) for r in rho or self.rho)
    def mac(self, key, sess, S, e, data=None):
        x = (None if self.on('mac-no-session') else sess, None if self.on('mac-no-S') else S, None if self.on('mac-no-range') else e)
        return tuple(tag(key[q], x, None if data is None or self.on('mac-no-values') else tuple((i, c[q]) for i, c in data), m=2) for q in self.Q)
    def typed(self, n, t):
        if self.typo and t == 0 and self.on('chosen-passwords'): return self.vec(self.W[min(1, self.m)])
        if self.typo and t == 0: return tuple(sym(('typo', n, q), m=2) for q in self.Q)
        return self.W if t <= self.typo or self.on('retry-same-password') else tuple(sym(('typo2', n, q), m=2) for q in self.Q)
    def eq(self, w, a, b):
        if a is None or b is None: return a is b
        r = [x == y for x, y in zip(a, b)]
        for q in self.Q:
            if r[q] != r[0]: w.mark('tested', q)
        return r[0]
    # honest server
    def skey(self, S, e): return (S, e) if e and self.on('seed-by-set') else e
    def ekey(self, S, e): return (S, e) if e and self.on('range-mark-by-set') else e
    def stored(self, p, S, i):
        S = tuple(sorted(S)); i = (i[0], self.alias(i[1]))
        if not p.d['own']: return p.d['c'].get((S, i))
        return p.d['c'].get((S, i), (self.second[4] if p.d.get('two') else self.c0).get((S, i)) if p.i in S else None)
    def mkey(self, S, i, sess=None):
        if self.on('replicas') and type(sess) is str: return ('second', tuple(sorted(S)), (i[0], self.alias(i[1])))
        return (S if self.on('mark-by-list') else tuple(sorted(S)), i if self.on('mark-by-number') else (i[0], self.alias(i[1])))
    def marked(self, p, S, i, sess=None):
        if self.mkey(S, i, sess) in p.d['marks'] or self.mkey(S, i) in p.v.get('marks', ()): return not self.on('no-marks')
        if self.stored(p, S, i) is None:
            if i[0] and self.on('serve-before-install') or not i[0] and self.on('serve-any-ticket'): return self.skey(tuple(sorted(S)), i[0]) not in p.d['seed']
            return True
        return False
    def give(self, w, p, sess, S, i):
        if self.skey(tuple(sorted(S)), i[0]) not in p.d['seed']: raise Refuse
        shown = [x for x in self.IDX if self.marked(p, S, x, sess) and (self.stored(p, S, x) is not None or not self.on('missing-not-shown'))]
        if self.on('marks-include-new'): shown.append(i)
        old = p.v.get(sess, (None, frozenset()))[1]; w.mark('sent', (p.i, tuple(sorted(S)), (i[0], self.alias(i[1]))))
        if self.on('mark-at-answer'): pass
        elif self.on('marks-volatile'): p.v['marks'] = p.v.get('marks', frozenset()) | {self.mkey(S, i)}
        else: p.d['marks'] |= {self.mkey(S, x, sess) for x in [i] + (self.IDX if self.on('counter') else []) if x <= i}
        p.v[sess] = (S, old | {i if self.on('session-keeps-index') else (tuple(sorted(S)), i)})
        u = self.salt(p.d['seed'][self.skey(tuple(sorted(S)), i[0])], S, i)
        es = frozenset(e if type(e) is int else e[1] for e in p.d['em'] | p.v.get('em', frozenset()) if type(e) is int or e[0] == S)
        return (i, u, self.stored(p, S, i), p.d['C'], frozenset(shown), es)
    def line1(self, w, k, sess, S):
        p = w.proc(k)
        for i in self.IDX + [(0, self.L + 1)]:
            if not self.marked(p, S, i, sess): return self.give(w, p, sess, S, i)
        raise Refuse
    def line2(self, w, k, sess, i):
        p = w.proc(k)
        if sess not in p.v: raise Refuse
        S = p.v[sess][0]
        if S is None or self.marked(p, S, i, sess) and not (self.on('line2-no-mark-test') and self.stored(p, S, i) is not None): raise Refuse
        return self.give(w, p, sess, S, i)
    def line4(self, w, k, sess, i, d, S0=None):
        p = w.proc(k)
        if sess not in p.v and not (self.on('no-session-test') or self.on('test-mark-not-session')): raise Refuse
        S, sent = p.v.get(sess, (S0, frozenset()))
        if S0 and (self.on('no-session-test') or self.on('test-mark-not-session')): S = S0
        if S is None: raise Refuse
        if self.on('round2-no-index'): i = min(x[1] for x in sent)
        if self.on('test-mark-not-session'):
            if self.mkey(S, i) not in p.d['marks']: raise Refuse
        elif (i if self.on('session-keeps-index') else (tuple(sorted(S)), i)) not in sent and not self.on('no-session-test'): raise Refuse
        sk = self.skey(tuple(sorted(S)), i[0])
        if sk not in p.d['seed']: raise Refuse
        ck = sess if self.on('count-by-session') else tuple(sorted(S)) if self.on('count-by-set') else (S, i) if self.on('count-by-ticket') else 0
        cnt = p.v.setdefault('count', {}) if self.on('count-volatile') else p.d['count']
        if cnt.get(ck, 0) >= self.B + self.on('count-inclusive') and not self.on('no-count'): raise Refuse
        if self.on('count-after-answer'): p.v['owed'] = p.v.get('owed', 0) + 1
        else: cnt[ck] = cnt.get(ck, 0) + 1
        if self.on('mark-at-answer'): p.d['marks'] |= {self.mkey(S, i)}
        w.env['ans'][k] += 1; w.env['cnt'][k] += 1
        w.never(w.env['ans'][k] > self.B * (1 + w.env['wins'][k]), 'more answers at one server than the cap allows')
        return tuple(self.ans(p.d['seed'][sk], S, i, x) for x in d)
    def settle(self, w, k):
        p = w.proc(k); p.d['count'][0] = p.d['count'].get(0, 0) + p.v.pop('owed')
    def refill1(self, w, k, sess, S, e, t):
        p = w.proc(k)
        if not self.on('refill-no-mac') and not self.eq(w, t, self.mac(self.rk(k), sess, S, e)): raise Refuse
        if self.ekey(S, e) in p.d['em'] | p.v.get('em', frozenset()) and not self.on('range-no-mark-test'): raise Refuse
        if self.on('range-marks-volatile'): p.v['em'] = p.v.get('em', frozenset()) | {self.ekey(S, e)}
        else: p.d['em'] |= {self.ekey(S, e)}
        if not self.on('no-count-reset'): p.d['count'] = {}
        if self.on('reset-clears-marks'): p.d['marks'] = frozenset()
        self.reset(w, k)
        sk = self.skey(S, e)
        p.d['seed'][sk] = prf(self.sig[k], 2, e, m=2) if self.on('seed-from-key') else self.sig[k] if self.on('seed-kept') else w.draw('seed', k, m=2)
        if self.on('seed-replaces-old'): p.d['seed'] = {x: p.d['seed'][sk] for x in p.d['seed']}
        return p.d['seed'][sk]
    def reset(self, w, k):
        w.env['cnt'][k] = 0; w.env['res'][k] += 1
        w.never(w.env['res'][k] > w.env['wins'][k], 'more resets of a count than successes')
    def refill2(self, w, k, sess, S, e, data, t):
        p = w.proc(k)
        if not self.on('install-no-mac') and not self.eq(w, t, self.mac(self.rk(k), sess, S, e, data)): raise Refuse
        if self.skey(S, e) not in p.d['seed']: raise Refuse
        if self.ekey(S, e) in p.d['inst'] and not self.on('install-again'): raise Refuse
        w.never(type(sess) is str, 'a range installed without a success')
        p.d['inst'] |= {self.ekey(S, e)}
        for i, c in data: p.d['c'][(S, i)] = c
        if self.on('install-clears-marks'): p.d['marks'] = frozenset(x for x in p.d['marks'] if x[1][0] != e or x[0] != S)
        if self.on('install-drops-old'):
            p.d['own'] = False; p.d['c'] = {x: c for x, c in p.d['c'].items() if x[1][0] == e}
    # honest client
    def out(self, w, p, msg):
        p.v['want'] = frozenset(msg); p.v['pend'] = {k: x for k, x in msg.items() if k in self.Hn}
        for k, x in msg.items():
            if k in self.Cs: w.learn(x); w.send('to-corrupt', p.i, k, x)
    def begin(self, w, n, S):
        p = w.add(('c', n), v=dict(ph='one', S=S, rep={}, t=0, rounds=1, r={}, seeds={}, rej=False))
        self.out(w, p, {k: ('one',) for k in S})
    def serve(self, w, k, sess, S, x):
        try:
            if x[0] == 'one': return self.line1(w, k, sess, S)
            if x[0] == 'two': return self.line2(w, k, sess, x[1])
            if x[0] == 'ans': return self.line4(w, k, sess, x[1], x[2], S)
            if x[0] == 'seed': return self.refill1(w, k, sess, S, x[1], x[2])
            self.refill2(w, k, sess, S, x[1], x[2], x[3]); return ()
        except Refuse: return None
    def deliver(self, w, n, k, again=False):
        p = w.proc(('c', n)); x = p.v['last'].pop(k) if again else p.v['pend'].pop(k); y = self.serve(w, k, p.i, p.v['S'], x)
        if self.on('duplicates-on-links') and not again: p.v.setdefault('last', {})[k] = x
        if x[0] == 'inst':
            if y is not None: w.mark('inst', (k, p.v['S'], x[1]))
        elif y is not None: self.recv(w, n, k, x[0], y)
    def recv(self, w, n, k, kind, y):
        p = w.proc(('c', n)); v = p.v; first = kind in ('one', 'two')
        if (kind == v['ph'] or first and v['ph'] in ('one', 'two')) and k in v['want']:
            v['rep' if first else 'r' if kind == 'ans' else 'seeds'][k] = y; v['want'] -= {k}
        elif first and self.on('newest-reply') and v['ph'] != 'end': v['rep'][k] = y; return
        elif self.on('count-messages') and kind == v['ph'] and v['want']:
            k2 = min(v['want']); v['rep' if first else 'r' if kind == 'ans' else 'seeds'][k2] = y; v['want'] -= {k2}
        else: return
        if not v['want']: self.act(w, p)
    def end(self, w, p, res): p.v.update(ph='end', res=res, want=frozenset())
    def act(self, w, p):
        v = p.v; ph = v['ph']; S = v['S']; rep = v['rep']
        if ph in ('one', 'two'):
            js = {y[0] for y in rep.values()}
            if len({i[1] for i in js} if self.on('index-no-range') else js) > 1 and len(rep) == len(S) and (ph == 'one' or self.on('line2-again')) and not self.on('no-line2'):
                old = frozenset().union(*(y[4] for y in rep.values())); big = max(js)
                if big not in old or self.on('always-largest'): js_ = big
                else: js_ = next((i for i in self.IDX if i not in old and (i not in js or self.on('least-unmarked'))), None)
                if self.on('never-largest'): js_ = next((i for i in self.IDX if i not in old and i not in js), None)
                if js_ is None: return self.end(w, p, None)
                v['ph'] = 'two'; v['rounds'] += 1
                w.never(v['rounds'] > 2, 'more than three rounds')
                return self.out(w, p, {k: ('two', js_) for k in S if rep[k][0] != js_ or self.on('ask-all')})
            return self.line3(w, p)
        if ph == 'ans': return self.line5(w, p)
        if ph == 'seed': return self.install(w, p)
    def line3(self, w, p):
        v = p.v; S = v['S']; rep = {k: y for k, y in v['rep'].items() if k not in v['want']}      # after line 2, the reply to the second request counts
        if len(rep) < len(S) and not (rep and self.on('not-all-replies')): return self.end(w, p, None)
        ks = [k for k in S if k in rep]; a = rep[ks[0]]
        for k in ks[1:]:
            b = rep[k]
            if a[0] != b[0] and not self.on('agree-no-j'): return self.end(w, p, None)
            if not self.on('agree-no-c') and not self.eq(w, a[2], b[2]): return self.end(w, p, None)
            if not self.on('agree-no-C') and not self.eq(w, a[3], b[3]): return self.end(w, p, None)
        if a[2] is None and self.on('empty-value-taken'): a = a[:2] + (self.vec(const(0, 2)),) + a[3:]
        if a[2] is None: return self.end(w, p, None)
        pw = self.typed(p.i[1], v['t']); d = tuple(self.D(S, a[0], [rep[k][1] for k in ks], pw[q]) for q in self.Q)
        if self.typo: w.never(d in w.marks('d'), 'a corrupt server sees one d twice') if set(S) & set(self.Cs) else None; w.mark('d', d)
        v.update(ph='ans', r={}, c=a[2], C=a[3], rounds=v['rounds'] + (v['t'] == 0))
        self.out(w, p, {k: ('ans', a[0], d) for k in S})
    def line5(self, w, p):
        v = p.v; S = v['S']; pw = self.typed(p.i[1], v['t'])
        if len(v['r']) < len(S) and not self.on('not-all-answers'): return self.end(w, p, None)
        c, C = (v['rep'][min(v['rep'])][2:4]) if self.on('newest-reply') else (v['c'], v['C'])
        if c is None: return self.end(w, p, None)
        s = tuple(sum((r[q] for r in v['r'].values()), c[q]) for q in self.Q)
        if not self.on('no-test-of-C') and not self.eq(w, tuple(self.H2('C', s[q], pw[q]) for q in self.Q), C):
            v.update(ph='rej', rej=True, want=frozenset()); return
        w.never(self.H2('K', s[0], pw[0]) not in (self.K[0], self.gen(w)[3][0]), 'an honest client returns a key other than K')
        if not self.E: return self.end(w, p, 'K')
        for k in S:
            if k in self.Hn: w.env['wins'][k] += 1
        v.update(s=s, res='K'); self.ask_seed(w, p)
    def ask_seed(self, w, p):
        v = p.v; shown = frozenset().union(*(y[5] for y in v['rep'].values())) | set(v.get('es', ())); pw = self.typed(p.i[1], v['t'])
        e = next((e for e in range(self.E + 1) if (e > max(shown) if self.on('range-above-all') else e not in shown or e and self.on('range-any'))), None)
        if e is None: return self.end(w, p, 'K')
        rho = tuple(self.H2('R', v['s'][q], pw[q]) for q in self.Q)
        v.update(ph='seed', e=e, es=v.get('es', ()) + (e,), seeds={}, rho=rho)
        self.out(w, p, {k: ('seed', e, self.mac(self.rk(k, rho), p.i, v['S'], e)) for k in v['S']})
    def install(self, w, p):
        v = p.v; S, e = v['S'], v['e']; pw = self.typed(p.i[1], v['t'])
        if len(v['seeds']) < len(S) and not (self.on('not-all-seeds') and v['seeds']): return self.end(w, p, 'K')
        data = tuple((i, self.cz(S, i, v['seeds'], v['s'], pw)) for i in self.IDX if i[0] == e)
        if self.on('mac-covers-seeds') and set(S) & set(self.Cs): w.learn(list(v['seeds'].values()))
        self.out(w, p, {k: ('inst', e, data, self.mac(self.rk(k, v['rho']), p.i, S, e, data)) for k in S}); self.end(w, p, 'K')
    def timeout(self, w, n):
        p = w.proc(('c', n)); v = p.v
        if v['ph'] == 'seed' and self.on('refill-again'): return self.ask_seed(w, p)
        if v['ph'] in ('one', 'two'): self.line3(w, p)
        else: self.act(w, p)
    def retry(self, w, n):
        p = w.proc(('c', n)); p.v['t'] += 1; self.line3(w, p)
    def calm(self, w, n, S):
        """A recovery on pw with honest servers and no other message in between."""
        sent, inst = w.marks('sent'), w.marks('inst')
        free = [i for i in self.IDX if all((k, S, i) not in sent and (not i[0] or (k, S, i[0]) in inst) for k in S)]
        same = len({frozenset(i for i in self.IDX if (k, S, i) in sent or i[0] and (k, S, i[0]) not in inst) for k in S}) == 1
        can = bool(free) and all(w.env['cnt'][k] < self.B for k in S)
        es = [e for e in range(1, self.E + 1) if all(self.ekey(S, e) not in w.procs[k].d['em'] | w.procs[k].v.get('em', frozenset()) for k in S)]; had = len(inst)
        self.begin(w, n, S); w.proc(('c', n)).v['t'] = self.typo; w.proc(('c', n)).v['rounds'] += self.typo
        while w.procs[('c', n)].v['pend']: self.deliver(w, n, min(w.procs[('c', n)].v['pend']))
        v = w.procs[('c', n)].v; w.env['calm'] += 1
        w.never(can and v.get('res') != 'K', 'an undisturbed recovery fails although a ticket and an answer are left')
        w.never(can and same and v['rounds'] > 2, 'three rounds on equal states')
        w.never(can and es and len(w.marks('inst')) < had + len(S), 'an undisturbed refill fails although a range is free')
        if v['rounds'] > 2 and self.mode == 'stray': w.count('recoveries of three rounds after one stray request', 1)
        if v.get('res') == 'K': w.mark('calm-K')
        del w.procs[('c', n)]
        for k in S: w.proc(k).v.pop(('c', n), None)
    # the adversary
    def hit(self, w, ks, sess, S, x):
        for k in ks:
            y = self.serve(w, k, sess, S, x)
            if y: w.learn(y)
            if y and x[0] == 'ans': w.env['qS'] += 1
            if y and x[0] in ('one', 'two'): w.send('got', k, S, y[0], y[1])
        if self.mode == 'stray': w.env['stray'] = 1
        if x[0] == 'ans': w.env['g'] = max(w.env.get('g', 0), x[3])
    def vec(self, x): return (x,) * (self.m + 1)
    def words(self, w): return range(1, min(self.m, w.env.get('g', 0) + 1) + 1) if self.m else (0,) if self.mode == 'output' else ()
    def gen(self, w): return self.second if w.env.get('two') else self.first
    def cseed(self, w, k, S, e): return w.env['cc'].get((k, S, e), self.gen(w)[1][k])
    def salts(self, w, S, i):
        us = []
        for k in S:
            if k in self.Cs: us.append(self.salt(self.cseed(w, k, S, i[0]), S, i)); continue
            sd = w.procs[k].d['seed'].get(self.skey(S, i[0]))
            if sd is None: return None
            us.append(self.salt(sd, S, i))
        return us
    def ds(self, w):
        """Digests that the adversary can form: on a guess with known salts, seen from an honest client, constant."""
        out = []
        for S in self.sets:
            for i in self.IDX:
                us = self.salts(w, S, i)
                if us and w.can(us):
                    for q in self.words(w): out.append(((S, i), q, self.vec(self.D(S, i, us, self.W[q]))))
        for _, _, x in w.seen('to-corrupt'):
            if x[0] == 'ans': out.append((None, 0, x[2])); out.append((None, 0, tuple((1, y) for y in x[2])))
        out.append((None, 0, self.vec(ONE)))
        if self.on('no-domain-bit'): out.append((None, 0, self.vec('')))      # an empty digest gives the input of the salt
        return list(dict.fromkeys(out))
    def creply(self, w, n, k, kind, y):
        if not w.can(y) and not w.given(self.W[1:], y): raise ModelError('the adversary uses a value that it does not know')
        if kind == 'seed': w.env['cc'][(k, w.procs[('c', n)].v['S'], w.procs[('c', n)].v['e'])] = y
        self.recv(w, n, k, kind, y)
    def replies(self, w, p, k, budget, rng):
        v = p.v; S = v['S']; ph = v['ph']; mine = [x for c, j, x in w.seen('to-corrupt') if c == p.i and j == k]
        late = k not in v['want']; wait = any(j in self.Hn and j != k for j in v['want']); base = int(late) + int(wait and ph in ('one', 'two')) + int(k in self.Hn)
        if base > budget: return
        own = lambda e: self.cseed(w, k, S, e) if k in self.Cs else ONE
        if ph in ('one', 'two') or late and ph in ('ans', 'rej') and self.on('newest-reply'):
            hon = [y for j, y in v['rep'].items() if j in self.Hn and j != k]
            i0 = mine[-1][1] if mine and mine[-1][0] == 'two' and not late else max((y[0] for y in hon), default=self.IDX[0])
            cs = [y[2] for y in hon if y[2] and w.can(y[2])] + [c for (S2, _), c in self.gen(w)[4].items() if S2 == S and w.can(c)] + [c for _, _, x in w.seen('to-corrupt') if x[0] == 'inst' for _, c in x[2]]
            Cs = [y[3] for y in hon if w.can(y[3])] + [self.C] * w.can(self.C)
            words = self.words(w)
            pts = [ONE] + ([self.s[0] + ONE] if w.can(self.s[0]) else [])
            pws = [self.vec(self.W[q]) for q in words] + ([self.typed(p.i[1], t) for t in (0, 1)] if self.mode == 'output' else [])
            forged = [tuple(self.H2('C', x, y) for y in pw) for x in pts for pw in dict.fromkeys(pws)]
            for ci, i in [(0, i0)] + [(1, i) for i in self.IDX + [(0, self.L + 1)] if i != i0]:
                if base + ci > budget: continue
                right = [y[2] for y in hon if y[0] == i and y[2] and w.can(y[2])] + [c for (S2, i2), c in self.gen(w)[4].items() if (S2, i2) == (S, i) and w.can(c)] + [self.vec(ONE)]
                if any(y[0] == i and y[2] is None for y in hon): right = [None]
                slots = [[(0, self.salt(own(i[0]), S, i)), (1, ONE)] + [(1, g[3]) for g in w.seen('got')],
                         [(0, right[0])] + [(1, c) for c in dict.fromkeys(cs + [self.vec(ONE), tuple(x + ONE for x in right[0] or self.vec(ONE))]) if c != right[0]],
                         [(0, Cs[0] if Cs else self.vec(ONE))] + [(1, x) for x in forged],
                         [(0, frozenset())] + [(1, frozenset(self.IDX) - {x}) for x in self.IDX] + [(1, frozenset({i0}))],
                         [(0, frozenset({0}))] + ([(1, frozenset()), (1, frozenset({0, 1}))] if self.E else [])]
                for c, ch in pick(slots, budget - base - ci, rng, 3): yield base + ci + c, 'one', (i,) + ch
        elif ph == 'ans':
            x = mine[-1] if mine else None
            if k in self.Cs:
                r = tuple(self.ans(own(x[1][0]), S, x[1], d) for d in x[2]); yield base, 'ans', r; yield base + 1, 'ans', tuple(y + ONE for y in r)
            yield base + 1, 'ans', self.vec(const(0, 2))
            if w.can(v['c']): yield base + 1, 'ans', tuple(y + ONE for y in v['c'])
        elif ph == 'seed':
            yield base, 'seed', self.sig[k] if k in self.Cs else ONE
            yield base + 1, 'seed', const(2, 2)
            for j in self.Hn:
                for sd in w.procs[j].d['seed'].values():
                    if w.can(sd): yield base + 1, 'seed', sd
    def moves(self, w, budget, rng):
        cl = [p for k, p in w.procs.items() if type(k) is tuple]; n = len(cl); live = self.mode in ('live', 'stray')
        if live and w.env['calm'] < self.runs:
            for a, S in enumerate(S for S in self.sets if not set(S) & set(self.Cs)): yield min(a, 1), ('calm', S), self.calm, 9, S
        if n < self.U and all(p.v['ph'] != 'one' or p.v['rep'] for p in cl):
            for a, S in enumerate(self.sets): yield (1 if live or a or any(p.v['ph'] != 'end' for p in cl) else 0), ('begin', n, S), self.begin, n, S
        for p in cl:
            v = p.v; c = p.i[1]
            for a, k in enumerate(sorted(v['pend'])): yield (1 if live and v['ph'] == 'end' else min(a, 1)), ('deliver', c, k, v['pend'][k][0]), self.deliver, c, k
            for k in v.get('last', ()): yield 1, ('duplicate', c, k), self.deliver, c, k, True
            if v['ph'] == 'rej' and v['t'] < 1 + self.typo: yield (0 if self.typo and not v['t'] else 1), ('retry', c), self.retry, c
            if v['ph'] == 'end': continue
            if v['want']: yield 1, ('timeout', c), self.timeout, c
            for k in v['S']:
                if k in self.Cs or self.on('beyond-no-server-key'):
                    for cost, kind, y in self.replies(w, p, k, budget, rng): yield cost, ('reply', c, k, kind, y), self.creply, c, k, kind, y
        for k in self.Hn:
            if 'held' in w.procs[k].v: yield 0, ('write', k), self.write, k
        if budget < 1 or self.mode == 'stray' and w.env['stray']: return
        names = [(1, 'a0')] + ([(2, 'a1')] if self.mode != 'stray' else []) + ([(1, p.i) for p in cl] if self.on('session-by-name') else [])
        ds = None
        for S in self.sets:
            hs = [k for k in S if k in self.Hn]; groups = list(subsets(hs, 1)) if live else [(k,) for k in hs] + ([tuple(hs)] if len(hs) > 1 else [])
            for cs, sess in names:
                if cs > budget: continue
                for g in groups:
                    yield cs, ('open', g, sess, S), self.hit, g, sess, S, ('one',)
                    if self.mode == 'stray': continue
                    if cs < budget or self.on('mark-by-list'): yield cs, ('open', g, sess, S[::-1]), self.hit, g, sess, S[::-1], ('one',)
                    here = [w.procs[k].v.get(sess) for k in g]
                    free = self.on('no-session-test') or self.on('test-mark-not-session')
                    if not free and not all(h and h[0] and tuple(sorted(h[0])) == S for h in here): continue
                    if all(here):
                        for i in self.IDX + [(0, self.L + 1), (0, 17)]: yield cs, ('index', g, sess, S, i), self.hit, g, sess, S, ('two', i)
                    if ds is None: ds = self.ds(w)
                    for i in self.IDX + [(0, self.L + 1), (0, 17)]:
                        if not free and not all(any(i in (x, x[1]) or x[1] == (0, i[1] - 16) for x in h[1]) for h in here): continue
                        for at, q, d in ds:
                            if live and (at or d[0] != ONE): continue
                            yield cs + (at is not None and at != (S, i)), ('ask', g, sess, S, i, q, d[0]), self.hit, g, sess, S, ('ans', i, d, q)
                    if self.E:
                        for e in range(self.E + 1):
                            for k in g if len(g) == 1 else ():
                                ts = [self.vec(ONE)] + [x[2] for _, _, x in w.seen('to-corrupt') if x[0] == 'seed'] + ([self.mac(self.rk(k), sess, S, e)] if w.can(self.rk(k)) else [])
                                for t in dict.fromkeys(ts): yield cs, ('refill', k, sess, S, e), self.hit, g, sess, S, ('seed', e, t)
                                junk = tuple((i, self.vec(ONE)) for i in self.IDX if i[0] == e)
                                its = [(junk, self.vec(ONE))] + [(dt, x[3]) for _, _, x in w.seen('to-corrupt') if x[0] == 'inst' for dt in (x[2], junk)] + ([(junk, self.mac(self.rk(k), sess, S, e, junk))] if w.can(self.rk(k)) else [])
                                for dt, t in dict.fromkeys(its): yield cs, ('install', k, sess, S, e), self.hit, g, sess, S, ('inst', e, dt, t)
        if self.on('second-set-up') and not w.env.get('two') and not live: yield 1, ('set-up',), self.setup2
        for k in self.Hn:
            for S in [(k,), tuple(j for j in self.all if j != k)[:self.T]]:
                if S and not live: yield 1, ('open', (k,), 'a0', S), self.hit, (k,), 'a0', S, ('one',)
            if w.procs[k].v and self.mode != 'stray': yield 1, ('restart', k), World.restart, k
            if not live:
                for i in self.IDX: yield 1, ('other-id', k, i), self.other, k, i
                if self.E: yield 1, ('other-id', k), self.other, k, None
            if w.procs[k].v.get('owed'): yield 1, ('settle', k), self.settle, k
            if self.on('seed-volatile') and len(w.procs[k].d['seed']) > 1 and k not in w.marks('lost'): yield 1, ('restart', k, 'seed'), self.lose, k
            if self.on('test-then-mark') and 'held' not in w.procs[k].v:
                for S in self.sets:
                    if k in S: yield 1, ('read', k, S), self.read, k, S
            if self.on('beyond-rollback') and not live:
                if k not in w.snaps: yield 1, ('snapshot', k), World.snapshot, k
                else: yield 1, ('rollback', k), World.rollback, k
            if self.on('set-up-again-clears') and not live: yield 1, ('again', k), self.again, k
            if self.on('beyond-stranger-set-up') and w.procs[k].d['own']: yield 1, ('stranger', k), self.stranger, k
    def lose(self, w, k):
        w.restart(k); p = w.proc(k); w.mark('lost', k)
        p.d['seed'] = {e: x if e == 0 else const(0, 2) for e, x in p.d['seed'].items() if e == 0 or self.on('absent-as-zero')}
    def read(self, w, k, S):
        p = w.proc(k); i = next((i for i in self.IDX if not self.marked(p, S, i, 'a0')), None)
        if i is None: raise Refuse
        p.v['held'] = (S, i)
    def write(self, w, k):
        p = w.proc(k); S, i = p.v.pop('held'); y = self.give(w, p, 'a0', S, i); w.learn(y); w.send('got', k, S, y[0], y[1])
    def other(self, w, k, i):
        """A run on an id that the adversary owns: a ticket in its session, or a refill."""
        p = w.proc(k)
        if i: S, old = p.v.get('a0', (None, frozenset())); p.v['a0'] = (S, old | {i} if self.on('session-keeps-index') else old)
        elif self.on('count-over-all-ids'): p.d['count'] = {}; self.reset(w, k)
    def setup2(self, w):
        s, g, C, K, c = self.second; w.env['two'] = 1
        for k in self.Hn:
            p = w.proc(k); p.d.update(seed={0: g[k]}, C=C, two=True)
            if not self.on('old-marks-kept'): p.d['marks'] = frozenset()
        for k in self.Cs: w.learn(g[k], C, [x for (S, i), x in c.items() if k in S])
    def again(self, w, k): w.proc(k).d.update(self.record(k))
    def stranger(self, w, k):
        w.proc(k).d.update(own=False, marks=frozenset(), seed={0: const(3, 2)}, c={(S, i): self.vec(ONE) for S, i in self.c0}, C=self.vec(ONE))
    # goals
    def offline(self, w):
        r = self.cache.get(w.hp)
        if r is None:
            K = w.K.recomputing(); r = set()
            for q in self.Q:
                K2 = K.copy(); K2.add([self.W[j] for j in self.Q if j and j != q]); K2.track = []; K2.add(self.W[q])
                if K2.track or K.knows(self.W[q]): r.add(q)
            r = self.cache[w.hp] = frozenset(r)
        return r
    def check(self, w):
        if self.mode == 'all': w.never(w.can(self.K[0]), 'K without a search')
        if self.mode != 'secret': return
        t = self.offline(w); w.never(0 in t, 'offline test of the password')
        for q in t: w.mark('tested', q)
        n = len(w.marks('tested'))
        w.never(n > w.env['qS'] // (self.T - self.f), '%d guesses tested with %d answers' % (n, w.env['qS']))
    def done(self, w):
        if self.mode in ('live', 'stray'): return bool(w.marks('calm-K'))
        return any(type(k) is tuple and p.v.get('res') == 'K' and p.v['ph'] == 'end' and not p.v['pend'] and p.v['rej'] == bool(self.typo) for k, p in w.procs.items())
    def features(self, w):
        return (frozenset((k, p.v['ph'], len(p.v['pend']), p.v['t'], p.v.get('res')) if type(k) is tuple else (k, p.d['marks'], p.d['em'], p.d['inst'], w.env['cnt'][k], len(p.v)) for k, p in w.procs.items()),
                w.env['qS'], w.env['calm'], len(w.marks('tested')), len(w.snaps), self.mode == 'secret' and self.offline(w))

A = [dict(N=2, T=2, f=1), dict(N=2, T=2, f=1, B=1, m=1), dict(N=2, T=2, f=1, mode='output'), dict(N=2, T=2, f=1, typo=1, B=3, m=1),
     dict(N=2, T=2, f=0, L=4, B=3, mode='live', runs=1, U=0), dict(N=3, T=3, f=0, L=6, B=4, mode='stray', runs=3, U=0), dict(N=2, T=2, f=2, mode='all'),
     dict(N=3, T=2, f=1, B=1, m=1), dict(N=3, T=3, f=1, m=1), dict(N=3, T=3, f=2, m=1, U=2)]
R = [dict(N=2, T=2, f=1, B=1, E=2, m=1), dict(N=2, T=2, f=1, L=1, E=1, m=1, U=2), dict(N=2, T=2, f=0, B=3, E=2, mode='live', runs=2),
     dict(N=3, T=2, f=0, L=1, E=2, mode='live', runs=3, U=0), dict(N=3, T=2, f=1, E=2, mode='live', runs=1), dict(N=2, T=2, f=0, L2=2, B=3, E=2, mode='live', runs=2),
     dict(N=3, T=2, f=1, L=1, E=1, m=1, U=2, cost=3)]
SUITES = [
 ('two rounds', PPSS, A,
  ['serve-any-ticket', 'serve-any-ticket+empty-value-taken', 'duplicates-on-links', 'second-set-up+old-marks-kept', 'second-set-up', 'inputs-concatenated', 'test-then-mark', 'newest-reply',
   'replicas', 'session-by-name', 'mark-by-list', 'line2-no-mark-test', 'line2-again', 'no-marks', 'marks-volatile', 'mark-at-answer', 'mark-by-number',
   'no-session-test', 'test-mark-not-session', 'session-keeps-index', 'no-count', 'count-volatile', 'count-by-session', 'count-by-ticket', 'count-by-set', 'count-after-answer', 'count-inclusive',
   'salt-no-j', 'salt-no-S', 'answer-no-j', 'answer-no-S', 'answer-no-d', 'h1-no-salts', 'h1-no-pw', 'h2-no-s', 'h2-no-pw', 'no-domain-bit+h1-no-ticket',
   'agree-no-j+agree-no-c', 'agree-no-C', 'not-all-replies', 'count-messages', 'not-all-answers', 'agree-no-C@1', 'agree-no-C+not-all-answers@1', 'no-test-of-C',
   'never-largest', 'always-largest', 'least-unmarked', 'counter', 'round2-no-index', 'marks-include-new', 'ask-all', 'no-line2', 'chosen-passwords', 'retry-same-password',
   'set-up-again-clears', 'beyond-rollback', 'beyond-stranger-set-up', 'beyond-no-server-key']),
 ('two rounds with refill', PPSS, R,
  ['seed-by-set', 'range-mark-by-set', 'range-mark-by-set+seed-by-set', 'seed-from-key', 'duplicates-on-links', 'refill-again', 'count-over-all-ids', 'not-all-seeds', 'mac-covers-seeds',
   'seed-as-salt', 'seed-volatile', 'seed-volatile+absent-as-zero', 'range-marks-volatile', 'missing-not-shown', 'index-no-range',
   'reset-clears-marks', 'refill-no-mac', 'one-mac-key', 'mac-key-from-K', 'install-no-mac', 'mac-no-session+mac-no-S+mac-no-range+mac-no-values',
   'duplicates-on-links+install-again', 'install-clears-marks', 'duplicates-on-links+install-again+install-clears-marks', 'salt-no-range+answer-no-range',
   'seed-kept@2', 'seed-kept+salt-no-range+answer-no-range@2',
   'range-above-all', 'range-no-mark-test', 'first-range-unmarked', 'range-any', 'no-count-reset', 'install-drops-old', 'seed-replaces-old',
   'serve-before-install', 'serve-before-install+install-clears-marks'])]
