#!/usr/bin/env python3
"""Runs the models of tickets.py and field.py side by side with the servers and clients of ../ppss.py and ../oneround.py.

The hidden number of each oracle output is the value that the program's own hash function gives, and the program draws the
hidden numbers of the model as its coins.  So world 0 of the model and the program must agree on every request, reply,
refusal and result, bit for bit, and two points that the model keeps apart must get different values.
After each move, further requests are tried on copies of the servers.  The output is replay.out.
Usage: replay.py [-v] [-k WORD].  -v prints the first difference, and -k runs only the jobs with WORD in their name."""
import collections, copy, itertools, multiprocessing, os, re, sys, types
HERE = os.path.dirname(os.path.abspath(__file__))

def load(name, edits=(), end=None, more=''):
    src = open(os.path.join(HERE, name)).read(); src = src[:src.index(end) if end else None] + more
    for a, b in edits:
        assert a in src, a
        src = src.replace(a, b)
    m = types.ModuleType(name); exec(compile(src, name, 'exec'), m.__dict__); return m
sys.modules['fast'] = None      # the C code has one fixed field
search = sys.modules['search'] = load('search.py', [('P = 2**61 - 1', 'P = 2**127 - 1')])      # the field of oneround.py
import field, tickets
from search import V, Bad, Refuse, const, explore, fuzz

class Differ(Exception):
    """The program and the model disagree."""
def same(what, model, program):
    if model != program: raise Differ('%s: model %r, program %r' % (what, model, program))
def num(x): return int.from_bytes(x, 'big')
def freeze(x): return frozenset((k, freeze(v)) for k, v in x.items()) if isinstance(x, dict) else frozenset(x) if type(x) is set else x
def dup(s):
    s = copy.copy(s)
    for a, v in vars(s).items():
        if isinstance(v, dict): setattr(s, a, type(v)({k: set(x) if type(x) is set else x for k, x in v.items()}))
    return s

class Twin:
    """The state of the program is kept in w.draws, which worlds copy and do not hash.  only: the kinds of moves allowed, for a deeper search."""
    only = ''
    def attach(self):
        for d in (search._SYM, search._NAME, search._SH, search._NEEDS, search._MOD): d.clear()
        search._rng.seed(1); self.n = collections.Counter(); self.names = {}; self.probed = set(); self.touched = set()
        def fresh(key, name, m):
            s, x = FRESH(key, name, m); v = self.value(*name) if len(key) == 3 else None
            if v is not None: x.v = v; self.apart(v, name)
            return s, x
        search._fresh = fresh
    def apart(self, v, name):
        if self.names.setdefault(v, name) != name: raise Differ('one value at two points: %r, %r' % (self.names[v], name))
    def coins(self, xs):
        it = iter(xs); f = lambda n: next(it)
        self.prog.os = self.prog.rng = types.SimpleNamespace(urandom=f, randrange=f, getrandbits=f); return it
    def split(self, w):
        st = w.draws['prog']; w.draws = dict(w.draws)
        w.draws['prog'] = {a: {k: dup(x) for k, x in d.items()} for a, d in st.items()}
    def moves(self, w, budget, rng):
        for mv in super().moves(w, budget, rng):
            if not self.only or mv[1][0] in self.only.split('/'): yield mv[:2] + (self.both, mv[1]) + mv[2:]
    def tried(self, w, fn, *a):
        w = w.copy(); self.split(w)
        try: fn(w, *a)
        except (Bad, Refuse): pass
FRESH = search._fresh


def b(x): return x.v.to_bytes(16, 'big') if type(x) is V else tuple(map(b, x)) if type(x) is tuple else x
def down(S): return S and tuple(k - 1 for k in S)      # ppss.py numbers the servers from 0

class Tickets(Twin, tickets.PPSS):
    def value(self, fn, *x):
        z = lambda z: z and ('id', down(z[1]), z[3])
        if fn in ('H2C', 'H2K'): return num(self.prog.H2('id', b(x[1]), b(x[2]))[fn == 'H2K'])
        if fn == 'H1': return num(self.prog.H1(z(x[0]), b(x[1]) or (), b(x[2])))
        if fn == 'prf': return num(self.prog.F(b(x[0]), x[1], z(x[2]), *b(x[3:])))
    def deal(self, s, sig, C, K, c):
        it = self.coins([b(s[0])] + [b(sig[k]) for k in self.all])
        srv, key = self.prog.setup('id', b(self.W[0]), self.N, self.T, self.L, self.B); same('coins left', [], list(it)); same('K', b(K[0]), key)
        for k in self.all: same('set-up', (b(sig[k]), b(C[0]), {('id', down(S), i[1]): b(x[0]) for (S, i), x in c.items() if k in S}), (srv[k - 1].seed, srv[k - 1].C, srv[k - 1].c))
        return srv
    def start(self):
        self.attach(); w = super().start(); srv = self.deal(*self.first)
        w.draws['prog'] = dict(srv={k: srv[k - 1] for k in self.Hn}, snap={}, cl={})
        for k in self.Hn: self.probe(w, k)
        return w
    def both(self, w, label, fn, *a):
        self.split(w); st = w.draws['prog']; kind = label[0]; self.touched = set()
        if kind in ('index', 'ask') and label[4] == (0, 17):      # a second encoding of index 1, which only the model accepts
            for k in label[1]: same('index 17', None, self.ask(w, k, *a[1:]))
            raise Refuse
        fn(w, *a)
        if kind == 'set-up':
            new = self.deal(*self.second)
            for k, s in st['srv'].items():
                s.seed, s.c, s.C = new[k - 1].seed, new[k - 1].c, new[k - 1].C; self.touched.add(k)
                if not self.on('old-marks-kept'): s.marks = {}
        elif kind in ('restart', 'snapshot', 'rollback', 'again', 'stranger'):
            k = label[1]; s = st['srv'][k]; self.touched.add(k)
            if kind == 'restart': self.prog.restart(s)
            if kind == 'snapshot': st['snap'][k] = dup(s)
            if kind == 'rollback': st['srv'][k] = dup(st['snap'][k])
            if kind == 'again': s.marks, s.count = {}, 0
            if kind == 'stranger': s.marks, s.seed, s.c, s.C = {}, b(const(3, 2)), {('id', down(S), i[1]): b(tickets.ONE) for S, i in self.c0}, b(tickets.ONE)
        for k in sorted(self.touched): self.probe(w, k)
    # servers
    def ses(self, w, k, sess): return sess if type(sess) is str else b'%d.%d.%d' % (sess[1], w.env['calm'] * (sess[1] == 9), k)
    def ask(self, w, k, sess, S, x):
        s = w.draws['prog']['srv'][k]; ses = self.ses(w, k, sess)
        if x[0] == 'two': return s.index(ses, x[1][1])
        if x[0] == 'one':
            if S != tuple(sorted(S)) and not self.on('mark-by-list'):      # a second encoding of the set, which only the model accepts
                same('a list out of order', None, dup(s).round1(ses, 'id', down(S))); S = tuple(sorted(S))
            return s.round1(ses, 'id', down(S))
        if not self.on('no-session-test') and not self.on('test-mark-not-session'): return s.round2(ses, x[1][1], b(x[2][0]))
        t = dup(s); t.at[ses] = ('id', down(S)); t.held.setdefault(ses, set())      # here the request names its set
        r = t.round2(ses, x[1][1], b(x[2][0])); s.count = t.count; return r
    def reply(self, kind, y): return y and (b(y[0]) if kind == 'ans' else (y[0][1], b(y[1]), b(y[2][0]), b(y[3][0]), frozenset(i[1] for i in y[4])))
    def serve(self, w, k, sess, S, x):
        self.touched.add(k); s = vars(w.draws['prog']['srv'][k]); old = freeze(s)
        try: y = super().serve(w, k, sess, S, x)
        except Bad: same('an answer beyond the cap', True, self.ask(w, k, sess, S, x) is not None); raise
        same('reply to %r' % (x[:2],), self.reply(x[0], y), self.ask(w, k, sess, S, x)); self.n['served' if y else 'refused'] += 1
        if not y: same('state after a refusal', old, freeze(s))
        return y
    def probe(self, w, k):
        mine = [S for S in self.sets if k in S]; state = (w.procs[k].key(), w.env['calm'], freeze(vars(w.draws['prog']['srv'][k])))
        if state in self.probed: return
        self.probed.add(state)
        def drain(w, *a):
            while self.serve(w, *a): pass
        for sess in [s for s in w.procs[k].v if type(s) is tuple or s in ('a0', 'a1')] + ['new']:
            for S in self.sets + [S[::-1] for S in mine] + [(k,), self.all + (self.N + 1,)]: self.tried(w, self.serve, k, sess, S, ('one',))
            for i in self.IDX + [(0, self.L + 1)] + [(0, 0)] * (not self.sw):
                self.tried(w, self.serve, k, sess, mine[0], ('two', i)); self.tried(w, drain, k, sess, mine[0], ('ans', i, self.vec(tickets.ONE)))
    # clients: recover runs again from its start on the replies received so far
    def client(self, w, n, more=()):
        c = w.draws['prog']['cl'][n]; v = w.procs[('c', n)].v; sent = {k: () for k in v['S']}; log = []; L = self.L; wait = {}
        class Link:
            def __init__(s, k): s.k, s.L = k, L
            def __getattr__(s, name):
                def call(*a):
                    if s.k in wait or set(wait.values()) - {name}: raise Refuse      # the next round waits for the open replies
                    i = len(sent[s.k]); sent[s.k] += ((name,) + a,)
                    if i < len(c.got[s.k]): return c.got[s.k][i]
                    wait[s.k] = name
                return call
        self.coins(itertools.chain((self.ses(w, k, ('c', n)) for k in v['S']), (b'other %d' % i for i in itertools.count())))
        try: key = self.prog.recover('id', [b(self.typed(n, t)[0]) for t in range(v['t'] + 1)] + list(more), {k - 1: Link(k) for k in v['S']}, down(v['S']), log)
        except Refuse: key = None
        return key, sent, [x[2] for x in log]
    def out(self, w, p, msg):
        c = w.draws['prog']['cl'][p.i[1]]
        for k, x in msg.items():
            ses = self.ses(w, k, p.i)
            c.sent[k] += (('round1', ses, 'id', down(p.v['S'])) if x[0] == 'one' else ('index', ses, x[1][1]) if x[0] == 'two' else ('round2', ses, x[1][1], b(x[2][0])),)
        super().out(w, p, msg)
    def open(self, w, n): c = w.draws['prog']['cl'][n]; return {k for k in c.sent if len(c.got[k]) < len(c.sent[k])}
    def step(self, w, n, fn, *a):
        c = w.draws['prog']['cl'][n]; acts = not self.open(w, n); keys = (b(self.K[0]), b(self.gen(w)[3][0]))
        try: fn(w, n, *a)
        except Bad as e:
            key, sent, ds = self.client(w, n); e = str(e)
            same(e, True, key not in (None,) + keys if 'key' in e else len(set(ds)) < len(ds) if 'twice' in e else any(len(sent[k]) > len(c.sent[k]) and sent[k][-1][0] == 'index' for k in sent))
            raise
        v = w.procs[('c', n)].v; same('replies awaited', v['want'], self.open(w, n))
        if not acts: return
        key, sent, _ = self.client(w, n); same('requests', c.sent, sent)
        if v['want']: return
        same('result', keys[1] if v.get('res') == 'K' else None, keys[1] if key in keys else key); self.n['keys' if key else 'failures'] += 1
        same('retry on a new password', v['ph'] == 'rej', self.client(w, n, [b'new'])[1] != sent)
        if not self.on('retry-same-password'): same('retry on the same password', sent, self.client(w, n, [b(self.typed(n, v['t'])[0])])[1])
    def begin(self, w, n, S):
        w.draws['prog']['cl'][n] = types.SimpleNamespace(sent={k: () for k in S}, got={k: () for k in S}); self.step(w, n, super().begin, S)
    def recv(self, w, n, k, kind, y):
        c = w.draws['prog']['cl'][n]
        if k not in self.open(w, n) or (c.sent[k][-1][0] == 'round2') != (kind == 'ans'):      # the first reply to a request counts
            want = self.open(w, n); super().recv(w, n, k, kind, y); return same('replies awaited', w.procs[('c', n)].v['want'], want)
        c.got[k] += (self.reply(kind, y),); self.step(w, n, super().recv, k, kind, y)
    def timeout(self, w, n):
        for k in self.open(w, n): w.draws['prog']['cl'][n].got[k] += (None,)
        self.step(w, n, super().timeout)
    def retry(self, w, n): self.step(w, n, super().retry)


class One(Twin, field.One):
    def value(self, fn, *x):
        if fn in ('H2C', 'H2K'):
            y = self.prog.H2('id', x[0].v, x[1].v)[fn == 'H2K']; self.raw[num(y) % search.P] = y; return num(y) % search.P
        if fn == 'prf': *z, S, lst = x[1:]; return self.prog.F(x[0].v, (*z, S, lst if lst is None else self.gam(S, lst)))
    def gam(self, S, lst):
        """The commitments of the model have no server in their context.  The one at place i gets the context S[i]."""
        out = []
        for k, c in zip(S + (0,) * len(lst) if S else itertools.repeat(0), lst):
            name = search._NAME[min(c.g)] if c.g else None
            if name is None: out.append(c.v.to_bytes(32, 'big')); continue
            _, (t, x), r = name; assert t == 0
            out.append(self.prog.com(k, getattr(x, 'v', x), getattr(r, 'v', r), 32)); self.apart((k, out[-1]), name)
        return tuple(out)
    def coefs(self, name, deg): return [search.sym(('co', (name, 0), i)).v for i in range(1, deg + 1)]
    def start(self):
        self.attach(); self.raw = {}; w = super().start(); self.par = (self.N, self.T, self.g, self.B, 32)
        it = self.coins([self.s[0].v] + self.coefs('s', self.sdeg) + self.coefs('pw', self.g)
                        + [self.key('a', tuple(k for k in self.srv if k not in A))[0].v for A in itertools.combinations(self.srv, self.g)]
                        + [self.key('z', e)[0].v for e in itertools.combinations(self.srv, 2)])
        K, sv = self.prog.setup(self.par, self.P[0].v); same('coins left', [], list(it)); same('K', self.raw[self.K[0].v], K)
        for k in self.srv: same('set-up', (self.poly('s', self.s, self.sdeg, k)[0].v, self.poly('pw', self.P, self.g, k)[0].v, self.raw[self.C[0].v]), sv[k].st[:3])
        w.draws['prog'] = dict(srv={k: sv[k] for k in self.Hn}); self.H2(self.s, self.ty)
        for k in self.Hn: self.probe(w, k)
        return w
    def both(self, w, label, fn, *a): self.split(w); fn(w, *a)
    def serve(self, w, k, sess, S, lst, opn, gs=(), own=False, t=0):
        if own: return super().serve(w, k, sess, S, lst, opn, gs, own, t)      # the program has one name
        x, r = opn[k]; s = w.draws['prog']['srv'][k]; cnt = s.cnt; com = self.prog.com; gam = self.gam(S, [c[0] for c in lst])
        if t: self.prog.com = lambda c, *a: com((c, t), *a)      # a context that also names the session
        try: got = s.serve(S, gam, x[0].v, r[0].v)
        finally: self.prog.com = com
        try: super().serve(w, k, sess, S, lst, opn, gs, own, t)
        except Refuse: same('reply and count', (None, cnt), (got, s.cnt)); self.n['refused'] += 1; raise
        except Bad: same('an answer beyond the cap', True, got is not None); raise
        same('reply', (self.y(k, S, lst, x)[0].v, self.raw[self.C[0].v]), got); self.n['served'] += 1
    def probe(self, w, k):
        x, r, junk = self.vc(7), self.vc(10**8), self.vc(3); own = self.com(x, r); a = ('a', 0)
        def drain(w, *a):
            while True: self.serve(w, *a)
        for n in range(1, self.T + 2):
            for S in itertools.product(range(self.N + 2), repeat=n) if self.T < 5 else itertools.combinations(range(self.N + 2), n):
                if n != self.T and list(S) != sorted(set(S)): continue
                for lst in [(own,) * n, (), (own,) * (n - 1), (own,) * (n + 1)] + [(junk,) * i + (own,) + (junk,) * (n - 1 - i) for i in range(n)]:
                    self.tried(w, self.serve, k, a, S, lst, {k: (x, r)})
        S = next(S for S in self.sets if k in S); lst = (own,) * self.T
        for opn, t in [((self.vc(8), r), 0), ((x, junk), 0), ((x, r), 1), ((self.vc(6), r), 1)]: self.tried(w, self.serve, k, a, S, lst, {k: opn}, (), False, t)
        self.tried(w, drain, k, a, S, lst, {k: (x, r)})
        if not self.sw:      # requests that the model cannot express
            s = w.draws['prog']['srv'][k]; big = 7 + search.P; gam = [self.prog.com(i, 7, 1, 32) for i in S]
            same('a share outside the field', None, dup(s).serve(S, tuple(self.prog.com(i, big, 1, 32) for i in S), big, 1))
            same('the commitment for this server at another place', None, dup(s).serve(S, tuple(gam[1:] + gam[:1]), 7, 1))
    def client(self, w, n, rep):
        v = w.procs[('c', n)].v; S = v['S']; sent = {}
        class Link:
            def __init__(s, k): s.k = k
            def serve(s, *a): sent[s.k] = a; return rep.get(s.k)
        cf = [search.H('coin', v['pw'][0], i).v for i in range(self.g)] if self.on('coins-from-password') else self.coefs(('x', 0 if self.on('coins-kept') else n), self.g - self.on('client-degree-low'))
        it = self.coins(cf + [v['opn'][k][1][0].v for k in S])
        key = self.prog.recover(self.par, {k: Link(k) for k in S}, S, v['pw'][0].v); same('coins left', [], list(it))
        same('requests', {k: (S, self.gam(S, [c[0] for c in v['lst']]), v['opn'][k][0][0].v, v['opn'][k][1][0].v) for k in S}, sent)
        return key
    def begin(self, w, n, S): super().begin(w, n, S); self.client(w, n, {})
    def finish(self, w, n, cr):
        key = self.client(w, n, {k: (y[0].v, self.raw[C[0].v]) for k, (y, C) in {**w.procs[('c', n)].v['r'], **cr}.items()}); K = self.raw[self.K[0].v]
        try: super().finish(w, n, cr)
        except Refuse: same('result', None, key); raise
        except Bad as e: same(str(e), True, key not in (None, K)); raise
        same('result', K if w.procs[('c', n)].v['ph'] == 'K' else None, key); self.n['keys' if key else 'failures'] += 1


# For each switch with a counterpart, the edits that make the same change in the program.  A switch without edits changes
# the adversary, the channels, the parameters or the coins, and this file follows it.
def prf(bit, z): return [("H('prf', key, *a)", "(lambda i, S, j: H('prf', key, a[0], %s if a[0] == %d else (i, S, j), *a[2:]))(*a[1])" % (z, bit))]
def count(by): return [('self.marks, self.count = {}, 0', 'self.marks, self.count, self.n = {}, 0, Counter()'), ('self.count >= self.B', 'self.n[%s] >= self.B' % by), ('self.count += 1', 'self.n[%s] += 1' % by)]
MARK, AGREE = 'self.marks[i, S] = old | {j}; ', '{(x[0], x[2], x[3]) for x in m.values()}'
T_EDITS = {
 'second-set-up': [], 'second-set-up+old-marks-kept': [], 'duplicates-on-links': [], 'session-by-name': [], 'chosen-passwords': [], 'set-up-again-clears': [],
 'beyond-rollback': [], 'beyond-stranger-set-up': [], 'beyond-no-server-key': [],
 'inputs-concatenated': [('return F(self.seed, 1, z, d)', 'return F(self.seed, 1, z[:2] + (j + d[0],), d[1]) if type(d) is tuple else F(self.seed, 1, z, d)')],
 'replicas': [('self.marks.get((i, S), ())', 'self.marks.get((i, S, type(ses)), ())'), ('self.marks[i, S]', 'self.marks[i, S, type(ses)]')],
 'mark-by-list': [('z = (i, S, j)\n        if', 'z = (i, tuple(sorted(S)), j)\n        if'), ('z = (*self.at[ses], j)', 'z = (self.at[ses][0], tuple(sorted(self.at[ses][1])), j)')],
 'line2-no-mark-test': [('def index(self, ses, j, skip_mark_test=False)', 'def index(self, ses, j, skip_mark_test=True)')],
 'line2-again': [('if len({x[0] for x in m.values()}) > 1:', 'while None not in m.values() and len({x[0] for x in m.values()}) > 1:')],
 'no-marks': [(MARK, '')],
 'marks-volatile': [('s.at, s.held = {}, {}', 's.at, s.held, s.marks = {}, {}, {}')],
 'mark-at-answer': [(MARK, ''), ('self.count += 1', 'self.count += 1; self.marks[z[:2]] = frozenset(self.marks.get(z[:2], ())) | {j}')],
 'no-session-test': [('skip_session_test=False', 'skip_session_test=True')],
 'test-mark-not-session': [('z not in self.held[ses]', 'j not in self.marks.get(z[:2], ())')],
 'no-count': [('self.count >= self.B or ', '')],
 'count-volatile': [('s.at, s.held = {}, {}', 's.at, s.held, s.count = {}, {}, 0')],
 'count-by-session': count('ses'), 'count-by-ticket': count('z'), 'count-by-set': count('z[1]'),
 'count-inclusive': [('self.count >= self.B', 'self.count > self.B')],
 'salt-no-j': prf(0, '(i, S, None)'), 'salt-no-S': prf(0, '(i, None, j)'), 'answer-no-j': prf(1, '(i, S, None)'), 'answer-no-S': prf(1, '(i, None, j)'),
 'answer-no-d': [("H('prf', key, *a)", "H('prf', key, *a[:2])")],
 'h1-no-salts': [("z, tuple(u), pw)", "z, pw)")], 'h1-no-pw': [("z, tuple(u), pw)", "z, tuple(u))")],
 'h2-no-s': [('(x[:16], x[16:])', "(H('c', i, pw), x[16:])")], 'h2-no-pw': [("H('h2', i, s, pw, n=32)", "H('h2', i, s, n=32)")],
 'agree-no-j': [(AGREE, '{(x[2], x[3]) for x in m.values()}')], 'agree-no-c': [(AGREE, '{(x[0], x[3]) for x in m.values()}')],
 'agree-no-j+agree-no-c': [(AGREE, '{x[3] for x in m.values()}')], 'agree-no-C': [(AGREE, '{(x[0], x[2]) for x in m.values()}')],
 'not-all-replies': [('    if None in m.values(): return None\n    if len', '    if None not in m.values() and len'), ('    if None in m.values() or len', '    m = {k: x for k, x in m.items() if x}\n    if len'),
                     ('m[S[0]]; z', 'm[min(m)]; z'), ('for k in S], pw); r', 'for k in m], pw); r')],
 'not-all-answers': [('if None in r: return None', 'r = [x for x in r if x]')],
 'agree-no-C@1': [(AGREE, '{(x[0], x[2]) for x in m.values()}')],
 'agree-no-C+not-all-answers@1': [(AGREE, '{(x[0], x[2]) for x in m.values()}'), ('if None in r: return None', 'r = [x for x in r if x]')],
 'no-test-of-C': [('if C1 == C: return K1', 'return K1')],
 'never-largest': [('if any(j in x[4] for x in m.values()):', 'if True:')], 'always-largest': [('if any(j in x[4] for x in m.values()):', 'if False:')],
 'least-unmarked': [('x[4] | {x[0]}', 'x[4]')],
 'counter': [('old | {j}', 'old | set(range(1, j + 1))')],
 'round2-no-index': [('z = (*self.at[ses], j)', 'z = (*self.at[ses], min(x[2] for x in self.held[ses]))')],
 'marks-include-new': [('self.C, old', 'self.C, old | {j}')],
 'ask-all': [('m[k] if m[k][0] == j else ', '')], 'no-line2': [('m.values()}) > 1:', 'm.values()}) > 99:')],
 'retry-same-password': [('dict.fromkeys(pws)', 'pws')]}
T_PLANTS = {      # further edits, without a switch
 'index without a session': [('if ses in self.at else None', "if self.at.setdefault(ses, ('id', min(self.c)[1])) else None")],
 'answer on an earlier set of the session': [('z = (*self.at[ses], j)', 'z = max((x for x in self.held[ses] if x[2] == j), key=lambda x: x[:2] == self.at[ses], default=None)')],
 'index above L requested': [('srv[S[0]].L + 1', 'srv[S[0]].L + 2')],
 'first reply kept after line 2': [('srv[k].index(ses[k], j)', 'srv[k].index(ses[k], j) or m[k]')],
 'new session for the digest': [('round2(ses[k], j, d)', 'round2(os.urandom(8), j, d)')],
 'refusals counted': [('        if self.count >= self.B or', '        self.count += z not in self.held[ses]\n        if self.count >= self.B or')],
 'last free index first': [('min((x for x in range(1, self.L + 1) if x not in self.marks', 'max((x for x in range(1, self.L + 1) if x not in self.marks')],
 'one ticket more': [('for j in range(1, L + 1):', 'for j in range(1, L + 2):')],
 'C returned for K': [('return K1', 'return C1')],
 'last reply not compared': [(AGREE, '{(x[0], x[2], x[3]) for x in list(m.values())[:-1]}')],
 'K overlaps C': [('x[16:]))', 'x[1:17]))')],
 'H2 without the name': [("H('h2', i, s, pw", "H('h2', s, pw")],
 'PRF without the domain bit': [("H('prf', key, *a)", "H('prf', key, *a[1:])")],
 'salts sorted in H1': [('z, tuple(u), pw)', 'z, tuple(sorted(u)), pw)')]}
CTX = ("'H1', 1, c, x, w", "'H1', 1, c[1] if type(c) is tuple else 0, x, w")      # attacks of the model that move a commitment to another place need a context without the server
ORDER, ZERO, OWN = 'any(a >= b for a, b in zip(S, S[1:]))', 'F(mu[i], lab) if i > k else -F(mu[i], lab)', 'gam[S.index(s.k)] != com(s.k, x, w, n)'
O_EDITS = {
 'request-replayed': [], 'coins-from-password': [], 'one-more-corrupt': [], 'degree-too-high': [], 'one-key-for-both': [], 'coins-kept': [], 'openings-to-all': [],
 'no-own-check': [(' or ' + OWN, '')],
 'no-zero': [(ZERO, '0')],
 'a-not-on-S': [('F(key, lab) for', 'F(key, (None, gam)) for'), CTX], 'a-not-on-com': [('F(key, lab) for', 'F(key, (S, None)) for')],
 'z-not-on-S': [('F(mu[i], lab)', 'F(mu[i], (None, gam))'), CTX], 'z-not-on-com': [('F(mu[i], lab)', 'F(mu[i], (S, None))')],
 'com-not-hiding': [("'H1', 1, c, x, w", "'H1', 1, c, x")], 'com-not-binding': [("'H1', 1, c, x, w", "'H1', 1, c, w")],
 'client-degree-low': [('share(pw, par[2], S)', 'share(pw, par[2] - 1, S)')], 's-degree-low': [('share(s, T - 1, srv)', 'share(s, f0, srv)')],
 'zero-degree-low': [('sum(' + ZERO + ' for i in S if i != k)', "beta(S, k) * k * sum(phi(A, k) * F(key, ('z',) + lab) for A, key in ka.items())")],
 'no-test-of-C': [('return K if C == rep[0][1] else None', 'return K')],
 'h2-no-password': [("'H2', i, s, pw", "'H2', i, s")],
 'no-test-of-size': [('len(S) != T or ', ''), ('len(gam) != T', 'len(gam) != len(S)')],
 'size-with-repeats': [('a >= b', 'a > b')],
 'own-anywhere': [(OWN, 'com(s.k, x, w, n) not in gam'), CTX],
 'place-as-sent': [(ORDER, 'len(set(S)) != T'), ('lab = (S, gam)', 'lab = (tuple(sorted(S)), gam)'), CTX],
 'C-from-one': [(' or len({c for _, c in rep}) != 1', '')],
 'outsiders': [(' or not set(S) <= set(range(1, N + 1))', ''), ('if i != k)\n        return', 'if i in mu)\n        return')],
 'own-absent': [('len(gam) != T or not 0 <= x < Q or ' + OWN, 'gam and (len(gam) != T or ' + OWN + ')')],
 'signs-by-position': [(ORDER, 'len(set(S)) != T'), ('lab = (S, gam)', 'lab = (tuple(sorted(S)), gam)'), ('gam[S.index', 'gam[sorted(S).index'), ('if i > k', 'if S.index(i) > S.index(k)'), CTX],
 'com-binds-in-one-context': [("'H1', 1, c, x, w", "'H1', 1, (x + (c[1] if type(c) is tuple else 0)) % Q, w")],
 'sum-over-kept-replies': [('    if None in rep or len', '    rep = [r for r in rep if r]\n    if len')],
 'no-count': [(' or s.cnt >= B', '')]}
O_PLANTS = {
 'signs reversed': [('if i > k', 'if i < k')],
 'cap one higher': [('s.cnt >= B', 's.cnt > B')],
 'refusals counted': [('        if len(gam) != T', '        s.cnt += gam[:1] == ()\n        if len(gam) != T')],
 'server 0 admitted': [('set(range(1, N + 1))', 'set(range(N + 1))')],
 'share outside the field admitted': [(' or not 0 <= x < Q', '')],
 'weights of all servers': [('beta(S, k) * (sk', 'beta(range(1, s.par[0] + 1), k) * (sk')],
 'difference reversed': [('(pk - x)', '(x - pk)')],
 'key of the server itself missing': [('if k not in A}', 'if k not in A and k + 1 not in A}')],
 'C returned for K': [('return K if C', 'return C if C')],
 'last C not compared': [('for _, c in rep}', 'for _, c in rep[:-1]}')],
 'K overlaps C': [('y[16:]', 'y[1:17]')],
 'H2 without the name': [("'H2', i, s, pw", "'H2', s, pw")],
 'commitment without context': [("'H1', 1, c, x, w", "'H1', 1, x, w")],
 'short opening': [("'H1', 1, c, x, w", "'H1', 1, c, x, w % 256")]}
SUITES = [      # title, model, program, added source, edits, plants, sets of verdicts.txt, further sets, cost for each set
 ('two rounds', Tickets, '../ppss.py', '\ndef restart(s): s.at, s.held = {}, {}\n', T_EDITS, T_PLANTS, tickets.A,
  [dict(N=2, T=2, f=1, L=4, B=3, m=1), dict(N=3, T=3, f=1, L=4, B=3, m=1, typo=1), dict(N=3, T=2, f=1, L=3, B=2, m=1, U=2), dict(N=4, T=3, f=2, L=3, mode='output'),
   dict(N=2, T=2, f=1, L=3, m=0, only='begin/deliver/reply/timeout')],
  [4] * 7 + [3, 3, 2, 3, 2, 2, 2, 5]),
 ('one round', One, '../oneround.py', '', O_EDITS, O_PLANTS, field.SUITES[2][2],
  [dict(N=4, T=3, f0=1, f=1, typo=1, U=2, B=2, kinds='g'), dict(N=5, T=5, f0=2, f=2, kinds='m'), dict(N=5, T=5, f0=2, f=2, know=1)],
  [4] * 11 + [3] * 3)]
WALKS = 200

def twin(suite, sw, edits, size):
    m = suite[1](sw, **size); m.prog = load(suite[2], edits, "\nprint('1.", suite[3]); return m
def direct(suite, edits):
    """The inputs and outputs of the program's hash functions, and one false value at each place of a recovery."""
    p = load(suite[2], edits, "\nprint('1.", suite[3]); H = p.H; log = []
    def spy(*a, **k): log.append((a, H(*a, **k))); return log[-1][1]
    def form(what, inputs, f, *a):
        p.H = spy; out = f(*a); p.H = H; got, y = log[-1]
        same(what + ' input', inputs, tuple(x for x in got if x in inputs)); return out, y
    (C, K), y = form('H2', ('id', 5, 6), p.H2, 'id', 5, 6); same('H2 output', (16, 16, y), (len(C), len(K), C + K))
    class False1:      # a server whose reply has one false field
        def __init__(s, srv, name, i): s.srv, s.name, s.i, s.L = srv, name, i, getattr(srv, 'L', 0)
        def __getattr__(s, name):
            def f(*a):
                r = getattr(s.srv, name)(*a); flip = lambda x: x + 1 if type(x) is int else bytes([x[0] ^ 1]) + x[1:]
                return r if name != s.name else flip(r) if s.i is None else r[:s.i] + (flip(r[s.i]),) + r[s.i + 1:]
            return f
    if suite[1] is Tickets:
        form('F', (b'k', 1, 'z', 'd'), p.F, b'k', 1, 'z', 'd'); form('H1', ('z', (b'b', b'a'), 'pw'), p.H1, 'z', [b'b', b'a'], 'pw')
        fields = [('round1', 1), ('round1', 2), ('round1', 3), ('round2', None)]; S = (0, 1, 2)
        def run(k, f): srv, K = p.setup('id', '1', 3, 3, 2, 2); srv[k] = False1(srv[k], *f); return p.recover('id', ['1'], srv, S)
    else:
        form('F', (0, 77, 'l'), p.F, 77, 'l'); g, y = form('commitment', (1, 'c', 500, 600), p.com, 'c', 500, 600, 32); same('commitment', (32, y), (len(g), g))
        fields = [('serve', 0), ('serve', 1)]; S = (1, 2, 3)
        def run(k, f): par = (3, 3, 1, 2, 32); K, sv = p.setup(par, 5); sv[k] = False1(sv[k], *f); return p.recover(par, sv, S, 5)
    for k in S:
        for f in fields: same('result after a false %s[%s] from server %d' % (*f, k), None, run(k, f))
def differs(fn):
    """The first difference, or None.  A program that fails on a request also differs."""
    try: fn()
    except Differ as e: return str(e)
    except (KeyError, TypeError, IndexError, ZeroDivisionError, ValueError, StopIteration, RuntimeError) as e: return 'the program fails: %r' % e
def runs(suite, sw, edits, sizes, walks, cost=2):
    """All runs up to the cost, and random walks, on each set."""
    n = collections.Counter()
    for size in sizes:
        for f in (explore, fuzz):
            m = twin(suite, sw, edits, size); r = f(m, walks if f is fuzz else suite[8][-1] if m.only else cost); assert not r['bad'], r['bad']
            n += m.n; n['states'] += r.get('states', 0); n['steps'] += r.get('steps', 0)
    if not sw: direct(suite, edits)
    return n
def protocol(s, n):
    suite = SUITES[s]; size = (suite[6] + suite[7])[n]; c = runs(suite, (), (), [size], WALKS, suite[8][n])
    return '%-52s cost %d, equal on %d states and %d steps of walks: %d served, %d refused, %d keys, %d failures' % (','.join('%s=%s' % kv for kv in size.items()), suite[8][n], c['states'], c['steps'], c['served'], c['refused'], c['keys'], c['failures'])
def change(s, name, verdict):
    suite = SUITES[s]; edits = suite[4].get(name) or suite[5].get(name) or []; sw = name.partition('@')[0].split('+'); out = []; why = []
    x = re.match(r'cost (\d), set (\d+): (.*)', verdict)
    if x:
        cost, size = int(x[1]), suite[6][int(x[2]) - 1]
        same('verdict', x[3], explore(twin(suite, sw, edits, size), cost)['bad']); out.append('attack runs on the program')
        if edits: why.append(differs(lambda: explore(twin(suite, sw, (), size), cost))); out.append('the unchanged program departs from it' if why[-1] else 'ATTACK RUNS ON THE UNCHANGED PROGRAM')
    elif name in suite[4]: runs(suite, sw, edits, suite[6][:1 if '@1' in name else 4], 20); out.append('no attack, equal runs')
    if edits and name != 'agree-no-C@1': why.append(differs(lambda: runs(suite, (), [e for e in edits if e != CTX], suite[7][-1:] + suite[6], WALKS))); out.append('edit caught' if why[-1] else 'EDIT NOT CAUGHT')
    return '%-52s %s' % (name, '; '.join(out)) + ''.join('\n     %.200s' % y for y in why if '-v' in sys.argv)
def run(job):
    if type(job) is str: return job
    try: return job[0](*job[1:])
    except Differ as e: return 'DIFFERENCE %r: %s' % (job[1:], e)

if __name__ == '__main__':
    a = sys.argv[1:]; word = a[a.index('-k') + 1] if '-k' in a else ''; jobs = []
    blocks = dict(x.split('\n', 1) for x in open(os.path.join(HERE, 'verdicts.txt')).read().split('# ')[1:])
    for s, suite in enumerate(SUITES):
        stored = dict(x.split(None, 1) for x in blocks[suite[0]].split('\n') if x[:1].isalpha()); jobs.append('# ' + suite[0])
        jobs += [(protocol, s, n) for n in range(len(suite[6] + suite[7])) if word in 'protocol']
        jobs += [(change, s, c, stored.get(c, '')) for c in list(suite[4]) + list(suite[5]) if word in c]
        jobs.append('no counterpart: ' + ', '.join(c for c in stored if c not in suite[4]))
    text = ''
    with multiprocessing.Pool(maxtasksperchild=1) as pool:
        for line in pool.imap(run, jobs): print(line, flush=True); text += line + '\n'
    print('%d sets, %d attacks, %d edits caught' % (text.count('equal on'), text.count('attack runs'), text.count('edit caught')))
    sys.exit(bool(re.search('DIFFERENCE|NOT CAUGHT|UNCHANGED', text)))
