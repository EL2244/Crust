"""Symbolic values, the knowledge of the adversary, and a bounded search for attacks.

Values.  A value V is a hidden number modulo the prime P together with its gradient in the unknowns (symbols).  Sums and
products are exact, and comparisons use the hidden numbers.  The view determines x if the gradient of x lies in the span of
the gradients of the view (the Jacobian criterion at a random point).  With m=2 a value is a bit string under XOR.  The output
of a hash function, PRF, MAC or commitment is a fresh symbol for each input, and the adversary obtains it once it knows the
input.  Hidden numbers are random, so equal values have equal gradients except with negligible probability.
Worlds.  A World holds the processes of the honest parties (durable and volatile state), the messages sent, the records of
the checks and the knowledge of the adversary.  A Model defines the first world, the moves and the goals.
Search.  explore runs all paths whose deviations from the honest schedule cost at most a bound, fuzz runs guided random
walks with a fixed seed.  Neither depends on time.  Standard library only.
"""
import itertools, random
try: import fast as _C              # optional: the inner functions in C (fast.c)
except ImportError: _C = None
if not hasattr(_C, 'VBase'): _C = None

P = 2**61 - 1
M64 = 2**64 - 1
SMALL = 1 << 20                     # hidden numbers of symbols are at least SMALL; smaller constants print in full
_rng = random.Random(1)
_SYM, _NAME, _SH = {}, {}, {}
_NEEDS, _MOD = {}, {}               # for each oracle output: the values in its input that are not constant, and its modulus
_E = {}


class Bad(Exception):
    """A goal of the protocol is violated."""
class Refuse(Exception):
    """The party ignores the input, and the move changes nothing."""
class ModelError(Exception):
    """The model itself is wrong (for example, the adversary uses a value that it does not know)."""


def _lin(a, x, b, y, m):
    g = {s: c * a % m for s, c in x.items()} if a != 1 else dict(x)
    for s, c in y.items():
        t = (g.get(s, 0) + c * b) % m
        if t: g[s] = t
        else: g.pop(s, None)
    return g


class V:
    """Hidden number v, gradient g and modulus m, which is P or 2."""
    __slots__ = ('v', 'g', 'm')
    def __init__(self, v, g=_E, m=P):
        self.v, self.g, self.m = (v if m == 2 else v % m), g, m
    def __add__(a, b):
        if not isinstance(b, V): b = V(b, _E, a.m)
        if a.m != b.m: raise ModelError('two moduli')
        g = a.g if not b.g else b.g if not a.g else _lin(1, a.g, 1, b.g, a.m)
        return V(a.v ^ b.v if a.m == 2 else a.v + b.v, g, a.m)
    def __sub__(a, b):
        if a.m == 2 or b.m == 2: return a + b
        return V(a.v - b.v, a.g if not b.g else _lin(1, a.g, -1, b.g, a.m), a.m)
    def __mul__(a, b):
        if a.m == 2 or isinstance(b, V) and b.m == 2: raise ModelError('no products of bit strings')
        if not isinstance(b, V):
            b %= a.m
            if b == 0: return V(0, _E, a.m)
            return a if b == 1 else V(a.v * b, {s: c * b % a.m for s, c in a.g.items()}, a.m)
        if not b.g: return a * b.v
        return V(a.v * b.v, _lin(b.v, a.g, a.v, b.g, a.m), a.m)
    def __eq__(a, b):
        if isinstance(b, V): return a.v == b.v
        return isinstance(b, int) and a.v == (b if a.m == 2 else b % a.m)
    def __hash__(a): return hash(a.v)
    def __repr__(a):
        if a.v < SMALL: return '<%d>' % a.v
        if len(a.g) == 1:
            (s, c), = a.g.items()
            if c == 1: return show(s)
        return '<#%04x>' % (a.v & 0xffff)

if _C: V = type('V', (_C.VBase,), dict(__slots__=(), __doc__=V.__doc__, __repr__=V.__repr__))


def show(s):
    n = _NAME[s]
    t = '.'.join(repr(x) if not isinstance(x, str) else x for x in n) if isinstance(n, tuple) else n
    return t if len(t) < 60 else t[:50] + '~%x' % (s & 0xffff)

def const(n, m=P): return V(n, _E, m)

def _fresh(key, name, m):
    s = len(_NAME) + 1; _NAME[s] = name
    x = _SYM[key] = V(_rng.randrange(SMALL, P), {s: 1}, m)
    return s, x

def sym(name, m=P):
    """The symbol with this name."""
    x = _SYM.get((name, m))
    return x if x is not None else _fresh((name, m), name, m)[1]

def leaves(x, out=None):
    """All values V inside a term of tuples, lists and frozensets."""
    if out is None: out = []
    t = type(x)
    if t is V: out.append(x)
    elif t is tuple or t is list or t is frozenset:
        for y in x:
            t = type(y)
            if t is V: out.append(y)
            elif t is not str and t is not int and y is not None: leaves(y, out)
    elif x is not None and not isinstance(x, (str, int)): raise ModelError('cannot look inside %r' % (t,))
    return out

def oracle(fn, *inp, m=P):
    """A random oracle with domain label fn on hashable inputs (tuples, not lists)."""
    key = (fn, inp, m); x = _SYM.get(key)
    if x is None:
        s, x = _fresh(key, (fn,) + inp, m)
        _NEEDS[s] = tuple(y for y in leaves(inp) if y.g); _MOD[s] = m
    return x

def H(*inp): return oracle('H', *inp)
def prf(k, *inp, m=P): return oracle('prf', k, *inp, m=m)
def tag(k, *inp, m=P): return oracle('tag', k, *inp, m=m)
def commit(x, r): return oracle('com', x, r)


class Know:
    """The span of the view, closed under calls of the oracles.  rows: the span in echelon form, by least symbol.  watch: rules
    that wait for a row with this least symbol.  reg: oracle outputs that have a rule or were shown, and terms already added.
    track: if a list, it collects each added or derived row that was already in the span."""
    __slots__ = ('rows', 'watch', 'reg', 'track')
    def __init__(self): self.rows, self.watch, self.reg, self.track = {}, {}, set(), None
    def copy(self):
        k = Know.__new__(Know)
        k.rows, k.watch, k.reg, k.track = dict(self.rows), dict(self.watch), set(self.reg), None
        return k
    def reduce(self, g, m):
        rows = self.rows; own = False
        while g:
            p = min(g); r = rows.get(p)
            if r is None: break
            if len(r) == 1:
                if len(g) == 1: return _E
                if not own: g = dict(g); own = True
                del g[p]; continue
            if not own: g = dict(g); own = True
            a = m - g[p]
            for s, c in r.items():
                t = (g.get(s, 0) + c * a) % m
                if t: g[s] = t
                else: del g[s]
        return g
    def row(self, x, work):
        """The gradient and modulus of x.  Each new oracle output in x gets the rule that its input gives it."""
        for s in x.g:
            if s in _NEEDS and s not in self.reg:
                self.reg.add(s); self.wait(None, _NEEDS[s], 0, ({s: 1}, x.m), work)
        return x.g, x.m
    def wait(self, res, needs, i, gives, work):
        """The rule that needs[i:] give the row gives; res is the reduced row of needs[i] if known."""
        while i < len(needs):
            g, m = res or self.row(needs[i], work)
            g = self.reduce(g, m)
            if g:
                p = min(g); self.watch[p] = self.watch.get(p, ()) + (((g, m), needs, i, gives),)
                return
            res = None; i += 1
        work.append(gives)
    def run(self, work):
        while work:
            g0, m = work.pop()
            g = self.reduce(g0, m)
            if not g:
                if self.track is not None and g0: self.track.append(g0)
                continue
            p = min(g)
            if g[p] != 1:
                i = pow(g[p], -1, m); g = {s: c * i % m for s, c in g.items()}
            self.rows[p] = g
            for r in self.watch.pop(p, ()): self.wait(*r, work)
    def add(self, x):
        work = []
        for y in leaves(x):
            if len(y.g) == 1:
                (s,) = y.g
                if s in _NEEDS and s not in self.reg: self.reg.update((s, ('shown', s)))      # a shown output needs no rule
            work.append(self.row(y, work))
        self.run(work)
    def recomputing(self):
        """A copy in which each shown output also has the rule that its input gives it.  With track set, an added guess
        from which such an output can be recomputed leaves an entry in track: the view tests the guess."""
        k = self.copy(); work = []
        for x in self.reg:
            if type(x) is tuple and x[0] == 'shown': k.wait(None, _NEEDS[x[1]], 0, ({x[1]: 1}, _MOD[x[1]]), work)
        k.run(work); return k
    def knows(self, y):
        """Does the view determine the value y?  Changes nothing."""
        g = y.g; un = [s for s in g if s in _NEEDS and s not in self.reg]
        if un:
            for s in un:
                if not all(self.knows(z) for z in _NEEDS[s]): return False
            if len(un) == len(g): return True
            g = {s: c for s, c in g.items() if s not in un}
        return not self.reduce(g, y.m)
    def has(self, x): return all(self.knows(y) for y in leaves(x))


# ---- polynomials and sharings modulo P (points are integers) ----
_LAG = {}
def lag(points, x0=0):
    """Lagrange weights of the points at x0, as a dict."""
    key = (points, x0); r = _LAG.get(key)
    if r is None:
        r = {}
        for i in points:
            n = d = 1
            for j in points:
                if j != i: n = n * (x0 - j) % P; d = d * (i - j) % P
            r[i] = n * pow(d, -1, P) % P
        _LAG[key] = r
    return r
def interp(pairs, x0):
    """Value at x0 of the polynomial of least degree through {point: value}."""
    w = lag(tuple(pairs), x0)
    if _C: return _C.comb(pairs, w)
    r = 0
    for i, y in pairs.items(): r = y * w[i] + r
    return r
def peval(coefs, x):
    r = 0
    for c in reversed(coefs): r = c + r * x
    return r
def share(name, x, deg, i):
    """The share at point i of a Shamir sharing of x of degree deg; name determines the random coefficients."""
    key = (name, x, deg, i); y = _SH.get(key)
    if y is None: y = _SH[key] = peval([x] + [sym(('co', name, k)) for k in range(1, deg + 1)], i)
    return y


# ---- worlds ----
def clone(x):
    """A copy of a state, which consists of dicts, tuples and immutable values."""
    t = type(x)
    if t is dict: return {k: clone(v) for k, v in x.items()}
    if t is tuple and any(type(v) in (dict, tuple) for v in x): return tuple(clone(v) for v in x)
    return x
def fz(x):
    """A tuple form of x, with sets and dicts as sorted hashes.  Python gives '' and 0 one hash, and also -1 and -2, so these are
    replaced, and a tag keeps dicts, sets and tuples apart."""
    t = type(x)
    if t is str: return x or '\0'
    if t is int: return x if x >= 0 else ('\0-', -x)
    if t is dict: return ('\0d', *sorted([hash((fz(k), fz(v))) for k, v in x.items()]))
    if t is list or t is tuple: return tuple(map(fz, x))
    if t is frozenset: return ('\0s', *sorted([hash((fz(y),)) for y in x]))
    return x
def hz(x):
    """A hash of x.  Worlds add such hashes, and Python's own are too close to linear for that, so they are mixed."""
    h = hash(fz(x)) & M64
    h = (h ^ h >> 30) * 0xbf58476d1ce4e5b9 & M64; h = (h ^ h >> 27) * 0x94d049bb133111eb & M64
    return h ^ h >> 31
if _C:
    _C.init(V, _E, _NEEDS, ModelError, leaves, P)
    leaves, clone, hz = _C.leaves, _C.clone, _C.hz
    Know.reduce = lambda self, g, m: _C.reduce(self.rows, g, m)
    Know.knows = lambda self, y: _C.knows(self.rows, self.reg, y)

class Proc:
    """The process of party i: d is durable state, v is volatile state, h caches the hash."""
    __slots__ = ('i', 'd', 'v', 'h')
    def __init__(self, i, d=None, v=None): self.i, self.d, self.v, self.h = i, d or {}, v or {}, None
    def copy(self): return Proc(self.i, clone(self.d), clone(self.v))
    def key(self):
        if self.h is None: self.h = hz((self.i, self.d, self.v))
        return self.h

class World:
    """procs: processes.  pool: messages sent, by kind.  env, ghost: records of the model and of the checks.  K: the knowledge
    of the adversary.  hp: a hash of pool and K.  Processes and K are copied on the first write (own, kown)."""
    __slots__ = ('procs', 'own', 'pool', 'env', 'ghost', 'draws', 'K', 'kown', 'hp', 'secrets', 'snaps', 'said')
    def __init__(self):
        self.procs, self.own, self.pool, self.env, self.ghost, self.draws = {}, set(), {}, {}, {}, {}
        self.K, self.kown, self.hp, self.secrets, self.snaps, self.said = Know(), True, 0, (), {}, None
    def copy(self):
        w = World.__new__(World)
        w.procs, w.own, w.pool, w.env, w.ghost = dict(self.procs), set(), self.pool, clone(self.env), dict(self.ghost)
        w.draws, w.K, w.kown, w.hp, w.secrets, w.snaps, w.said = self.draws, self.K, False, self.hp, self.secrets, self.snaps, self.said
        self.own = set(); self.kown = False
        return w
    def key(self):
        return hz(({k: p.h or p.key() for k, p in self.procs.items()}, self.hp, self.env, self.ghost,
                   {k: p.h or p.key() for k, p in self.snaps.items()}))
    # processes
    def add(self, k, d=None, v=None):
        self.procs[k] = Proc(k, clone(d), clone(v)); self.own.add(k); return self.procs[k]
    def proc(self, k):
        """The process k, for writing.  Use w.procs[k] for reading only."""
        if k not in self.own: self.procs[k] = self.procs[k].copy(); self.own.add(k)
        p = self.procs[k]; p.h = None; return p
    def attempt(self, fn, *a):
        """Runs fn(self, *a) as one step of a longer move.  On Refuse it undoes the step and returns False."""
        own = self.own; w = self.copy()
        try: fn(w, *a)
        except Refuse: self.own = own; return False
        for k in own & w.own & self.procs.keys() & w.procs.keys():
            p, q = self.procs[k], w.procs[k]; p.d, p.v, p.h = q.d, q.v, None; w.procs[k] = p
        w.own |= {k for k in own if w.procs.get(k) is self.procs.get(k)}
        for s in World.__slots__: setattr(self, s, getattr(w, s))
        return True
    def restart(self, k): self.proc(k).v = {}
    def snapshot(self, k, disk_only=False):
        p = self.procs[k].copy()
        if disk_only: p.v = {}
        self.snaps = dict(self.snaps); self.snaps[k] = p
    def rollback(self, k): self.procs[k] = self.snaps[k].copy(); self.own.add(k)
    def draw(self, *name, m=P):
        """A fresh uniform value."""
        n = self.draws.get(name, 0); self.draws = dict(self.draws); self.draws[name] = n + 1
        return sym((name, ('n', n)), m)
    # the view of the adversary
    def learn(self, *x):
        h = ('k', hz(x))
        if h in self.K.reg: return
        if not self.kown: self.K = self.K.copy(); self.kown = True
        self.K.add(x); self.K.reg.add(h); self.hp = (self.hp + hz(h)) & M64
    def can(self, *x):
        """Can the adversary compute all values in x?"""
        return self.K.knows(x[0]) if len(x) == 1 and type(x[0]) is V else self.K.has(x)
    def given(self, given, *x):
        """Can the adversary compute all values in x once it also knows the given values?"""
        K = self.K.copy(); K.add(given); return K.has(x)
    def send(self, kind, *body, hidden=False):
        """Records a message, which the adversary learns unless it is hidden."""
        old = self.pool.get(kind, ())
        if body in old: return
        self.pool = dict(self.pool); self.pool[kind] = old + (body,)
        self.hp = (self.hp + hz((kind, body))) & M64
        if not hidden: self.learn(*body)
        if self.said is not None: self.said.append('   sends %s %s' % (kind, body))
    def seen(self, kind): return self.pool.get(kind, ())
    # checks
    def secret(self, name, *x):
        """The view must never determine a value in x.  Call it in start() only."""
        self.secrets += ((name, x),)
    def mark(self, kind, x=True): self.ghost[kind] = self.ghost.get(kind, frozenset()) | {x}
    def marks(self, kind): return self.ghost.get(kind, frozenset())
    def count(self, kind, bound=None):
        n = self.ghost[kind] = self.ghost.get(kind, 0) + 1
        if bound is not None and n > bound: raise Bad('%s: more than %d' % (kind, bound))
    def never(self, cond, msg):
        if cond: raise Bad(msg)


def pick(slots, budget, rng=None, samples=6):
    """Choices of one option from each slot, where a slot lists (cost, option).  Yields (cost, options): all choices within
    the budget, or, with rng, the first options and a few random choices."""
    if rng is not None:
        yield from pick([s[:1] for s in slots], budget)
        for _ in range(samples):
            ch = [rng.choice(s) if rng.random() < 2 / max(2, len(slots)) else s[0] for s in slots if s]
            if len(ch) == len(slots): yield sum(c for c, _ in ch), tuple(o for _, o in ch)
        return
    def go(i, left):
        if i == len(slots): yield 0, (); return
        for c, o in slots[i]:
            if c <= left:
                for c2, r in go(i + 1, left - c): yield c + c2, (o,) + r
    yield from go(0, budget)

def subsets(xs, lo, hi=None):
    xs = list(xs)
    for n in range(lo, (len(xs) if hi is None else hi) + 1): yield from itertools.combinations(xs, n)


class Model:
    """A subclass sets depth and budget, the limits on the moves and on the cost of a random walk.  Parameters arrive as
    keyword arguments, and self.on(name) tells whether a switch is set."""
    cost = 4        # bound on the cost of the deviations in the exhaustive search
    def __init__(self, sw=(), **size): self.sw = frozenset(sw); self.used = set(); self.__dict__.update(size)
    def on(self, name): self.used.add(name); return name in self.sw
    def start(self): """The first world."""
    def moves(self, w, budget, rng): """Yields (cost, label, fn, *args), where fn(w2, *args) changes a copy of w.  The honest schedule has cost 0."""
    def check(self, w):
        """Called after each move; raises Bad if a goal is violated."""
        for name, x in w.secrets:
            if any(w.can(y) for y in leaves(x)): raise Bad('the view determines ' + name)
    def at_rest(self, w): """Called where no move of cost 0 changes the state; raises Bad if a run has ended wrongly."""
    def done(self, w): """True if an honest run has reached its end, which shows that the model is not void."""
    def features(self, w): """A summary of the state; fuzz keeps the states whose summary is new."""


def step(model, w, mv):
    w2 = w.copy()
    try: mv[2](w2, *mv[3:])
    except Refuse: return None
    model.check(w2)
    return w2

def explore(model, bound, cap=10**7):
    """All paths whose deviations cost at most bound.  tested: the largest number of tested guesses in a state."""
    res = dict(states=1, bad=None, trace=None, done=False, tested=0)
    w0 = model.start()
    try: model.check(w0)
    except Bad as e: res.update(bad=str(e), trace=[]); return res
    best = {w0.key(): bound}; back = {}; busy = {}; live = type(model).at_rest is not Model.at_rest
    stack = [(w0, w0.key(), bound, iter(list(model.moves(w0, bound, None))), [False], None)]
    while stack:
        w, k, left, it, moved, _ = stack[-1]
        mv = next(it, None)
        try:
            if mv is None:
                if not moved[0]: model.at_rest(w)
                stack.pop(); continue
            if mv[0] > left: continue
            w2 = step(model, w, mv)
        except Bad as e:
            res.update(bad=str(e), trace=[s[5] for s in stack[1:]] + ([mv] if mv else [])); return res
        if w2 is None: continue
        k2 = w2.key()
        if k2 == k: continue
        if mv[0] == 0:
            if live:
                back.setdefault(k2, set()).add(k)
                if k not in busy: busy[k] = [s[5] for s in stack[1:]]
            moved[0] = True
        l2 = left - mv[0]
        if best.get(k2, -1) >= l2: continue
        best[k2] = l2
        if len(best) > cap: raise ModelError('more than %d states' % cap)
        res['done'] = res['done'] or model.done(w2); res['tested'] = max(res['tested'], len(w2.marks('tested')))
        stack.append((w2, k2, l2, iter(list(model.moves(w2, l2, None))), [False], mv))
    res['states'] = len(best)
    go = [k for k in back if k not in busy]; ends = set(go)      # moves of cost 0 must be able to come to rest
    while go:
        for k in back.get(go.pop(), ()):
            if k not in ends: ends.add(k); go.append(k)
    for k in busy:
        if k not in ends: res.update(bad='free moves never come to rest', trace=busy[k]); break
    return res

def fuzz(model, walks, dev=0.25, keep=4000):
    """Random walks from a corpus of states with new features.  The kind of a move is label[0], and dev sets the rate of deviations."""
    rng = random.Random(1)
    w0 = model.start()
    corpus = [(w0, (), model.budget)]; seen = {model.features(w0)}
    res = dict(steps=0, bad=None, trace=None)
    for _ in range(walks):
        r = rng.random()
        w, tr, left = corpus[0] if r < 0.2 else corpus[rng.randrange(len(corpus))] if r < 0.6 else corpus[-1 - int(rng.random() ** 2 * min(len(corpus), 200))]
        p = rng.choice((dev / 3, dev, 2 * dev))
        for _ in range(model.depth - len(tr)):
            ms = [m for m in model.moves(w, left, rng) if m[0] <= left]
            free = [m for m in ms if m[0] == 0]; paid = [m for m in ms if m[0] > 0]
            k = w.key(); w2 = None; mv = None
            try:
                for attempt in range(12):
                    src = paid if paid and (not free or rng.random() < p) else free
                    if not src: break
                    kind = rng.choice(sorted({m[1][0] for m in src})); c = [m for m in src if m[1][0] == kind]
                    mv = rng.choice(c); src.remove(mv)
                    w2 = step(model, w, mv)
                    if w2 is not None and w2.key() != k: break
                    w2 = None
                if w2 is None:
                    for mv in [m for m in model.moves(w, 0, None) if m[0] == 0]:
                        w2 = step(model, w, mv)
                        if w2 is not None and w2.key() != k: break
                    else: w2 = mv = None; model.at_rest(w)
            except Bad as e:
                res.update(bad=str(e), trace=list(tr) + ([mv] if mv else [])); return res
            if w2 is None: break
            w, tr, left = w2, tr + (mv,), left - mv[0]; res['steps'] += 1
            f = model.features(w)
            if f not in seen:
                seen.add(f); corpus.append((w, tr, left))
                if len(corpus) > keep: del corpus[rng.randrange(1, keep // 2)]
    return res

def replay(model, trace):
    """Runs a trace of explore or fuzz again and prints the moves and the messages sent."""
    w = model.start()
    try:
        model.check(w)
        for mv in trace:
            print(' ', mv[0], mv[1]); w.said = said = []
            try: w = step(model, w, mv) or w
            finally:
                for x in said: print(x)
        model.at_rest(w)
    except Bad as e: print('  VIOLATION:', e)
