"""Cuts the word function of a routine, as the symbolic executor extracts it from the code, into parts: products, reductions and linear steps.

A model of the generator (lines384.Routine, words384.Words) runs on sample words and says which words make up each element; the nodes of the
extracted function that hold these words are found by their values.  So the cut follows the flow of data, whatever the order of the instructions.
Nothing here is trusted: Lean compares the sequence of parts with the extracted function, and checks a certificate for each part."""
import contextlib, hashlib, itertools, random, re, types
import routines as R
from lines384 import parse, Routine, T, L, WIDE, OFFSET
from words384 import Words

P, H, M, K = R.P, R.H, 2**64 - 1, 40
COMM = {'add', 'and', 'or', 'xor', 'adc', 'carry:64', 'mul', 'umulh'}


# ---- the generator on sample words
class V:
    clock = 0

    def __init__(s, v, *src, parts=None):
        s.v, V.clock = tuple(x & M for x in v), V.clock + 1
        s.t, s.parts, s.src = V.clock, parts, [x for x in src if isinstance(x, V)]
        s.deps = frozenset().union(*[x.deps for x in src if isinstance(x, V)])

    def two(s, o, g, parts=None): return V(map(g, s.v, vec(o)), s, o, parts=parts)
    def terms(s): return s.parts or [(1, s)]
    def __add__(s, o): return s if isinstance(o, int) and o == 0 else s.two(o, lambda a, b: a + b, s.terms() + o.terms() if isinstance(o, V) else None)
    __radd__ = __add__
    def __sub__(s, o): return s.two(o, lambda a, b: a - b)
    def __rsub__(s, o): return s.two(o, lambda a, b: b - a)
    def __and__(s, o): return s.two(o, lambda a, b: a & b)
    def __or__(s, o): return s.two(o, lambda a, b: a | b)
    def __xor__(s, o): return s.two(o, lambda a, b: a ^ b)
    __rand__, __ror__, __rxor__ = __and__, __or__, __xor__
    def __lshift__(s, n): return V((a << n for a in s.v), s)
    def __rshift__(s, n): return V((a >> n for a in s.v), s)
    def __neg__(s): return V((-a for a in s.v), s)
    def __invert__(s): return V((~a for a in s.v), s)


vec = lambda x: x.v if isinstance(x, V) else (x & M,) * K
many = lambda g, *a: V(map(g, *map(vec, a)), *a)


class Sample:
    """stands for the function that the generator builds"""
    _blocks = [[]]
    wrapping = staticmethod(contextlib.nullcontext)
    def word(s, c): return c
    def addc(s, a, b, c=0): return many(lambda x, y, z: x + y + z, a, b, c), many(lambda x, y, z: x + y + z >> 64, a, b, c)
    def subb(s, a, b, c=0): return many(lambda x, y, z: x - y - z, a, b, c), many(lambda x, y, z: int(x < y + z), a, b, c)
    def mulw(s, a, b): return types.SimpleNamespace(lo=many(lambda x, y: x * y, a, b), hi=many(lambda x, y: x * y >> 64, a, b))
    def shrd(s, lo, hi, n): return many(lambda x, y: (y << 64 | x) >> n, lo, hi)
    def carry_mask(s, c): return many(lambda x: -x, c)
    def bit_mask(s, a, i): return many(lambda x: -(x >> i & 1), a)
    def select(s, m, a, b): return many(lambda x, y, z: y if x else z, m, a, b)

    def chain(s, g, xs, ys, c):
        out = []
        for x, y in zip(xs, ys, strict=True):
            r, c = g(x, y, c)
            out.append(r)
        return out, c
    def add_chain(s, xs, ys, c=0): return s.chain(s.addc, xs, ys, c)
    def sub_chain(s, xs, ys, c=0): return s.chain(s.subb, xs, ys, c)


def before(w, words):
    """the places of the words whose values occur where the generator computes w"""
    seen, values, todo = set(), set(), list(w.src) if isinstance(w, V) else []
    while todo:
        x = todo.pop()
        if id(x) not in seen:
            seen.add(id(x)); values.add(x.v); todo += x.src
    return {i for i, x in enumerate(words) if vec(x) in values}


class Element:
    """words with weights; cls: T, L, offset, wide, or a range; kind: input, linear, product; how: the formula of a product in the elements src"""
    def __init__(s, words, cls, kind, weights=None, how=None, src=None):
        s.words, s.cls, s.kind, s.how = words, cls, kind, how
        s.weights = weights or [1 << 64 * i for i in range(len(words))]
        s.src = src or sorted(frozenset().union(*[w.deps for w in words if isinstance(w, V)]), key=lambda e: e.t)
        V.clock += 1
        s.t = V.clock
        s.before = [before(w, words) for w in words]
        s.values = [sum(c * vec(w)[k] for c, w in zip(s.weights, words)) for k in range(K)]


class Recorder(Words):
    def __init__(s, few):
        super().__init__(Sample(), few=few)
        s.elements, s.of, s.depth, s.quiet = [], {}, 0, False

    def note(s, words, cls, kind, **kw):
        e = Element(list(words), cls, kind, **kw)
        fresh = [V(w.v) if isinstance(w, V) else w for w in words]      # the same values, now known as words of e
        for w in fresh:
            if isinstance(w, V): w.deps = frozenset([e])
        s.elements.append(e); s.of[tuple(map(id, fresh))] = e; e.keep = fresh
        return fresh

    def elem(s, w): return s.of[tuple(map(id, w))]

    def step(name, cls):
        def g(s, *a, **kw):
            s.depth += 1
            r = getattr(Words, name)(s, *a, **kw)
            s.depth -= 1
            return r if s.depth else s.note(r, cls(s, *a), 'linear')
        return g
    plus = step('plus', lambda s, a, b: L)
    minus = step('minus', lambda s, a, b: L if s.elem(a).cls == L else T)
    negative, half = step('negative', lambda s, *a: T), step('half', lambda s, *a: T)

    def plus_exact(s, a, b):
        """Words.plus_exact in three parts: the sum with its carry, the sum less p, the choice"""
        r, c = s.add(a, b)
        *r, c = s.note(r + [c], 'sum', 'linear')
        d, b = s.sub(r, R.lines384.C.words(P))
        w = s.note(r + [c] + d + [s.f.subb(c, 0, b)[1]], 'both', 'linear', weights=[1 << 64 * i for i in range(7)] + [0] * 7)
        return s.note([s.f.select(s.f.carry_mask(w[13]), x, y) for x, y in zip(w[:6], w[7:13])], T, 'pick')

    def reduce(s, w, *rest):
        """up to the first fold, then the rest"""
        fold = s.fold
        def first(low, x, extra, more=0):
            del s.fold
            t, c = fold(low, x, extra, more)
            new = s.note(s.note(w[:3] + t + [c], 'folded', 'linear'), 'kept', 'lift')
            w[:3] = new[:3]
            return new[3:9], new[9]
        w, s.fold = list(w), first
        return s.note(Words.reduce(s, w, *rest), T, 'linear')

    def keep(s, w): return w if tuple(map(id, w)) in s.of else s.note(w, T, 'linear')      # unh and sumh

    def product(s, a, b, start=None):
        s.depth += 1
        r = Words.product(s, a, b, start)
        s.depth -= 1
        return r if s.quiet else s.note(r, WIDE, 'product', how='a0 * a1', src=[s.elem(a), s.elem(b)])

    def square(s, a, half=None):
        s.depth += 1
        r = Words.square(s, a, half)
        s.depth -= 1
        return s.note(r, WIDE, 'product', how='a0 * a0' + ' + 2 * a1' * bool(half), src=[s.elem(x) for x in (a, half) if x])


class Lines(Routine):
    """2 a b + c^2 is one part: its twelve words and the carries that count 2^768"""
    def line(s, text, n):
        o = s.o
        expr = R.split(text)[2]
        products = [] if '(' in expr and expr.split('(')[0] in ('half', 'unh', 'difh', 'sumh') else parse(expr)[0]
        o.quiet = not o.few and any(abs(k) == 2 for k, _, _ in products) and any(a == b for _, a, b in products)
        if o.quiet:
            seen, keep = [], (o.product, o.diagonal, o.reduce)
            o.product = lambda a, b: seen.append((o.elem(a), o.elem(b))) or keep[0](a, b)
            def diagonal(w, a):
                r = keep[1](w, a)
                seen.append((o.elem(a), r[0]))
                return r
            def reduce(w, top, *rest):
                (a, b), (c, acc) = seen
                assert w == acc, text
                tops = {}
                for k, x in top.terms(): tops[id(x)] = (tops.get(id(x), (0, x))[0] + k, x)
                new = o.note(acc + [x for _, x in tops.values()], WIDE, 'product', how='2 * a0 * a1 + a2 * a2', src=[a, b, c],
                             weights=[1 << 64 * i for i in range(12)] + [k << 768 for k, _ in tops.values()])
                o.elements[-1].top = top
                return keep[2](new[:12], sum(k * 1 and sum([x] * k) for (k, _), x in zip(tops.values(), new[12:])), *rest)
            o.diagonal, o.reduce = diagonal, reduce
        r = super().line(text, n)
        if o.quiet:
            del o.product, o.diagonal, o.reduce
            o.quiet = False
        return r


def sample(cls, rnd):
    v = rnd.getrandbits(768) if cls == WIDE else rnd.getrandbits(374) + (rnd.getrandbits(1) << 384) if cls in ('top', 'settled') else rnd.randrange(2 * P) if cls == 'sum' else rnd.getrandbits(576) if cls == 'kept' else rnd.randrange(P)
    return v + H * (cls == OFFSET)


def elements(lines, where, few, given, probe=None):
    """the elements in the order in which they are made; for each name that is read its element, and for each that is written"""
    o, ins, outs = Recorder(few), {}, {}

    class View:
        def __init__(s, name): s.name, s.length = name, where[name][0].n
        def load(s):
            w = o.note([V(x) for x in given[s.name]], where[s.name][1], 'input', src=[])
            ins[s.name] = o.elem(w)
            return w
        def store(s, w): outs[s.name] = o.elem(w)
    places, program = {n: (View(n), c) for n, (_, c) in where.items()}, '\n'.join(lines)
    Lines(o.f, o, places).run(program)
    return o.elements, ins, outs


# ---- word functions in text form
def read(path):
    fns, cur = {}, None
    for l in open(path):
        w = l.split()
        if w[0] == 'fn':
            cur = fns[w[2]] = dict(n=int(w[3]), body=[])
        elif w[0] == 'outs':
            cur['outs'] = w[1:]
        elif w[0] not in ('end', 'extern'):
            cur['body'].append(w)
    return fns


def text(i, name, f):
    return 'fn %d %s %d\n%souts %s\nend\n' % (i, name, f['n'], ''.join(' '.join(s) + '\n' for s in f['body']), ' '.join(f['outs']))


def args(s):
    return s[2:] if s[0] == 'op' else s[3:] if s[0] == 'app' else [x.split(':')[0] for x in s[1:]]


def rename(s, r):
    if s[0] == 'cat':
        return ['cat'] + [':'.join([r(x.split(':')[0])] + x.split(':')[1:]) for x in s[1:]]
    return s[:2] + [r(a) for a in s[2:]]


OPS = {'add': lambda a, b, c: a + b, 'sub': lambda a, b, c: a - b, 'adc': lambda a, b, c: a + b + (c & 1), 'sbb': lambda a, b, c: a - b - (c & 1),
       'carry:64': lambda a, b, c: a + b + (c & 1) >> 64, 'borrow:64': lambda a, b, c: int(a < b + (c & 1)), 'and': lambda a, b, c: a & b,
       'or': lambda a, b, c: a | b, 'xor': lambda a, b, c: a ^ b, 'mul': lambda a, b, c: a * b, 'umulh': lambda a, b, c: a * b >> 64,
       'ltu': lambda a, b, c: int(a < b), 'eqz': lambda a, b, c: int(a == 0), 'mux': lambda a, b, c: b if a else c, 'sext:1': lambda a, b, c: -(a & 1),
       'sext:32': lambda a, b, c: (a + 2**31) % 2**32 - 2**31, 'sar': lambda a, b, c: (a + 2**63) % 2**64 - 2**63 >> b}


def run(f, x):
    """the values of all nodes on the samples x (one tuple of K words for each input)"""
    v = list(x)
    g = lambda a: v[int(a[1:])] if a[0] == 'n' else (int(a, 16),) * K
    for s in f['body']:
        if s[0] == 'cat':
            r, p = [0] * K, 0
            for y in s[1:]:
                a, lo, n = y.split(':')
                r = [u | (w >> int(lo) & (1 << int(n)) - 1) << p for u, w in zip(r, g(a))]
                p += int(n)
            v.append(tuple(r))
        else:
            v.append(tuple(u & M for u in map(OPS[s[1]], *map(g, s[2:]))))
    return v


def cone(defs, outs, stop):
    """the nodes that compute outs from those in stop, and those of stop that are met; None if an input of the function is met outside stop"""
    order, met, todo = set(), set(), list(outs)
    while todo:
        a = todo.pop()
        if a[0] != 'n' or a in order or a in met:
            continue
        if a in stop:
            met.add(a)
        elif a not in defs:
            return None
        else:
            order.add(a); todo += args(defs[a])
    return order, met


def canonical(defs, outs, ins, calls=()):
    """the part as a function of ins, in an order that depends on its shape only; calls: (number, inputs, results) of smaller parts in it"""
    key = {a: '%06d' % i for i, a in reversed(list(enumerate(ins)))}
    defs = dict(defs, **{a: ['app', str(i), str(j)] + x for i, x, y in calls for j, a in enumerate(y) if a not in x})
    width = {(str(i), tuple(x)): y for i, x, y in calls}

    def shape(a):
        if a[0] != 'n':
            return a
        if a not in key:
            s = defs[a][:3] + list(map(shape, defs[a][3:])) if defs[a][0] == 'app' else rename(defs[a], shape)
            if s[0] == 'op' and s[1] in COMM:
                s = s[:2] + sorted(s[2:4]) + s[4:]
            key[a] = hashlib.sha1(' '.join(s).encode()).hexdigest()[:20]
        return key[a]
    for a in sorted((a for a in cone(defs, outs, set(ins))[0]), key=lambda a: int(a[1:])):
        shape(a)
    m, body, nxt = {a: 'n%d' % i for i, a in reversed(list(enumerate(ins)))}, [], len(ins)
    for a in outs:
        todo = [(a, False)]
        while todo:
            b, ready = todo.pop()
            if b[0] != 'n' or b in m:
                continue
            s = defs[b]
            if s[0] == 'op' and s[1] in COMM and s[2][0] == s[3][0] == 'n':
                s = s[:2] + sorted(s[2:4], key=shape) + s[4:]
            if not ready:
                todo += [(b, True)] + [(x, False) for x in reversed(args(s))]
            elif s[0] == 'app':
                y = width[s[1], tuple(s[3:])]
                body.append(['app', s[1], str(len(y))] + [m.get(x, x) for x in s[3:]])
                m.update({w: 'n%d' % (nxt + j) for j, w in enumerate(y) if w not in m})
                nxt += len(y)
            else:
                body.append(rename(s, lambda x: m.get(x, x)))
                m[b] = 'n%d' % nxt
                nxt += 1
    return dict(n=len(ins), body=body, outs=[m.get(a, a) for a in outs])


N = lambda a, n: ['n%d' % i for i in range(a, a + n)]
FIXED = dict(      # as in Few.lean
    signed3=lambda d, e, t: dict(n=12, body=[['app', d, '11'] + N(0, 6), ['app', e, '11'] + N(6, 6), ['app', t, '6'] + N(18, 3) + N(29, 3), ['op', 'ltu', 'n33', '0x1', '0x0'],
                                             ['op', 'xor', 'n21', hex(M), '0x0'], ['op', 'mux', 'n40', 'n21', 'n41']] + [['op', 'xor', a, 'n42', '0x0'] for a in N(34, 6)] +
                                 [['op', 'carry:64', 'n42', '0x1', '0x0']], outs=N(43, 6) + ['n42', 'n49']),
    thirds=lambda m, _, __, s, ___, ____, g: dict(n=6, body=[['app', m, '2', 'n%d' % i, 'n%d' % (3 + i)] for i in range(3)] + [
        ['app', s, '4'] + ['n%d' % k for k in (i, j, 3 + j, 3 + i)] for i, j in ((0, 1), (0, 2), (1, 2))] + [['app', g, '6'] + N(6, 18)], outs=N(24, 6)),
    product=lambda t, _, s, g: dict(n=12, body=[['app', t, '6'] + N(0, 3) + N(6, 3), ['app', t, '6'] + N(3, 3) + N(9, 3), ['app', s, '8'] + N(0, 6) + N(9, 3) + N(6, 3),
                                                ['app', g, '12'] + N(12, 20)], outs=N(32, 12)),
    square=lambda q, _, d, g: dict(n=6, body=[['app', q, '6'] + N(0, 3), ['app', q, '6'] + N(3, 3), ['app', d, '6'] + N(0, 6), ['app', g, '12'] + N(6, 18)], outs=N(24, 12)),
    apart=lambda d, s: dict(n=6, body=[['app', d, '11'] + N(0, 6), ['app', s, '6'] + N(12, 3)], outs=N(17, 6)))


def inner(g, add):
    """a multiplication or squaring of few word products with its smaller products as calls; add(kind, function) gives their numbers"""
    rnd, o, tree = random.Random(9), Words(Sample(), few=True), [[]]
    x = [V([rnd.getrandbits(64) for _ in range(K)]) for _ in range(g['n'])]

    def node(kind, ins, make):
        tree.append([])
        r = make()
        tree[-2].append((kind, ins, r, tree.pop()))
        return r
    thirds, square3, distance, signed, far = o.thirds, o.square3, o.distance, o.signed, []
    def three(a, b):
        r = thirds(a, b)
        tree[-1][:0] = [('word', [x, y], o.mul(x, y), []) for x, y in zip(a, b)]
        tree[-1].append(('sum3', [w for c in tree[-1] for w in c[2]], r, []))
        return r
    o.thirds = lambda a, b: node('thirds', a + b, lambda: three(a, b))
    o.square3 = lambda a: node('square3', a, lambda: square3(a))

    def apart(a, b):
        d, m = distance(a, b)
        far.append((a + b, [('distance', a + b, a + b + d + [m, m & 1], [])] * (len(a) > 1)))
        return d, m
    o.distance = apart

    def turned(w, q, m):
        inside = [tree[-1].pop()] if len(q) > 2 else []
        b, a = [far.pop(i) for i in [i for i, d in enumerate(far) if len(d[0]) == len(q)][:-3:-1]]
        tree[-1].append(('signed%d' % (len(q) // 2), a[0] + b[0], [v ^ m for v in q] + [m, m & 1], a[1] + b[1] + inside))
        return signed(w, q, m)
    o.signed = turned
    if g['n'] == 12:
        r = o.product(x[:6], x[6:])
    else:
        r = o.square(x)
        last = tree[-1].pop()
        tree[-1].append(('apart', x, last[2], far.pop()[1] + [last]))
    tree[-1].append(('sum6' if g['n'] == 12 else 'sum5', [w for c in tree[-1] for w in c[2]], r, []))
    by, defs = {}, {'n%d' % (g['n'] + i): s for i, s in enumerate(g['body'])}
    for i, v in enumerate(run(g, list(map(vec, x)))):
        by.setdefault(v, []).append('n%d' % i)

    def find(w, stop):
        return next(a for a in reversed(by[vec(w)]) if (c := cone(defs, [a], stop)) is not None)

    def calls(l, stop):
        out, made = [], {}
        for kind, ins, outs, below in l:
            i = [made.get(id(w)) or find(w, stop) for w in ins]
            y = [find(w, set(i)) for w in outs[:-1]]
            y.append(find(outs[-1], set(i)) if kind[:4] not in ('sign', 'dist') else      # the bit of the mask
                     next(a for a in by[vec(outs[-1])] if a in defs and (defs[a][1:4] == ['carry:64', y[-1], '0x1'] if kind != 'distance' else a == defs[y[-1]][3])))
            made.update(zip(map(id, outs), y))
            sub = calls(below, set(i))
            out.append((add(kind, FIXED[kind](*[str(c[0]) for c in sub]) if kind in FIXED else canonical(defs, y, i, sub)), i, y))
        return out
    return FIXED['product' if g['n'] == 12 else 'square'](*[str(c[0]) for c in calls(tree[0], set(N(0, g['n'])))])


def solve(e):
    """e as a linear form in its sources and 1, modulo p"""
    n = len(e.src)
    rows = [[x.values[k] % P for x in e.src] + [1, e.values[k] % P] for k in range(K)]
    for c in range(n + 1):
        r = next(i for i in range(c, K) if rows[i][c])
        rows[c], rows[r] = rows[r], rows[c]
        inv = pow(rows[c][c], -1, P)
        rows[c] = [x * inv % P for x in rows[c]]
        for i in range(K):
            if i != c and rows[i][c]:
                rows[i] = [(x - rows[i][c] * y) % P for x, y in zip(rows[i], rows[c])]
    assert all(r[-1] == 0 for r in rows[n + 1:]), 'not linear'
    return [rows[c][-1] for c in range(n + 1)]


def fresh(f, e, src):
    """the part on samples of its own"""
    rnd, x, ins = random.Random(7), [], []
    for s in src:
        n = min(len(s.weights), 12)
        vals = [sample(s.cls, rnd) for _ in range(K)]
        ws = [tuple(v >> 64 * i & M for v in vals) for i in range(n)] + [tuple(rnd.randrange(2) for _ in range(K)) for _ in s.weights[12:]]
        x += ws
        ins.append(types.SimpleNamespace(values=[sum(c * w[k] for c, w in zip(s.weights, ws)) for k in range(K)]))
    v = run(f, x)
    out = [v[int(a[1:])] if a[0] == 'n' else (int(a, 16),) * K for a in f['outs']]
    return types.SimpleNamespace(src=ins, values=[sum(c * w[k] for c, w in zip(e.weights, out)) for k in range(K)])


def small(c): return str(c) if c < 2**20 else '(0 - %d)' % (P - c) if P - c < 2**20 else hex(c) if c < P // 2 else '(0 - %s)' % hex(P - c)


DELTA = 2**384 - P
BOUND = {T: '0..p384', OFFSET: '%s..%s+p384' % (hex(H), hex(H)), 'sum': '0..2*p384', 'folded': '%s..2^577-1' % hex(DELTA), 'top': '0..2^384+2^374', 'settled': '0..2^384+2^374'}
RANGES = {'top': ' : 0..2^64-1x6 0..1', 'settled': ' : 0..2^64-1x6 0..1', 'sum': ' : 0..2^64-1x6 0..1', 'folded': ' : 0..2^64-1x9 0..1', 'kept': ' : 0..2^64-1x9 0..1'}
HAND = {'lift': 'NistP.Cores.A64P384.Hand Hand.liftSpec Hand.lift_holds (by native_decide)',
        'pick': 'NistP.Cores.A64P384.Hand Hand.pickSpec Hand.pick_holds (by native_decide)',
        'settle': 'NistP.Cores.A64P384.Top Top.settleSpec Top.settle_holds (by native_decide)',
        'choose': 'NistP.Cores.A64P384.Top Top.chooseSpec Top.choose_holds (by native_decide)'}
number = lambda name, n, c=1, at=0: ' + '.join('%s %s.%d' % (hex(c << 64 * i), name, at + i) for i in range(n))


def side(t, name, e, at, loose=False, whole=False):
    n = len(e.weights)
    if e.cls == 'both':      # the sum s, d = s - p + 2^384 m, and m
        return ('  {t} {x} r64 i{a}x7 : 0..2^64-1x6 0..1\n  {t} bound {x} 0..2*p384\n  {t} {x}d word i{b}x6 : 0..2^64-1\n  {t} {x}m word i{c} : 0..1\n'
                '  {t} tie 0..0 : {d} - {y} {x}m.0 - ({s}) + {p}\n').format(t=t, x=name, a=at, b=at + 7, c=at + 13, d=number(name + 'd', 6), y=hex(2**384),
                                                                           s=number(name, 7), p=hex(P))
    if e.cls == 'tried':      # six words and a bit, and the words with delta added
        return ('  {t} {x} r64 i{a}x7 : 0..2^64-1x6 0..1\n  {t} bound {x} 0..2^384+2^374\n  {t} {x}d word i{b}x6 : 0..2^64-1\n  {t} {x}m word i{c} : 0..1\n'
                '  {t} tie {e}..{e} : {d} + {y} {x}m.0 - ({s})\n').format(t=t, x=name, a=at, b=at + 7, c=at + 13, d=number(name + 'd', 6), y=hex(2**384), s=number(name, 6), e=hex(DELTA))
    s = '  %s %s %s i%dx%d' % (t, name, 'r64' if n <= 12 else 'w' + '_'.join(str(w >> 768) for w in e.weights[12:]), at, n)
    s += ' : 0..2^64-1x12 %s' % ' '.join(e.top_ranges) if n > 12 else RANGES.get(e.cls, ' : 0..2^64-1' * whole)
    s += '\n' + ('  %s bound %s %s\n' % (t, name, BOUND[e.cls]) if e.cls in BOUND and not loose else '')
    if e.cls == 'kept':      # what the second fold makes of it
        s += '  %s tie %s..2^577 : %s + %s\n' % (t, hex(DELTA), number(name, 6), number(name, 4, DELTA, 6))
    if e.cls == 'settled':
        s += '  %s tie 0..2^384-1 : %s + %s %s.6\n' % (t, number(name, 6), hex(DELTA), name)
    return s


class Parts:
    def __init__(s):
        s.fns, s.key, s.stages, s.fmts, s.does = [], {}, {}, {}, {}

    def number(s, f):
        i = s.key.setdefault(text(0, '', f), len(s.fns))
        if i == len(s.fns):
            s.fns.append(f)
        return i

    def few(s, kind, f):
        """a smaller product (see inner and Few.lean): the number of its function"""
        i, full, ones = s.number(f), ' : 0..2^64-1', hex(M)
        name, use = 'part%d' % i, list(dict.fromkeys('part%d' % int(x[1]) for x in f['body'] if x[0] == 'app'))
        if name in s.stages:
            return i
        elem = lambda x, at, n, top: '  in %s r64 i%dx%d\n  in bound %s 0..(2^%d-1)^2\n' % (x, at, n, x, top)
        signed = lambda x, at, n: '  in {x} s{n} i{a}x{k} i{c} : 0..2^64-1x{k} 0..1\n  in {x}m word i{m}\n  in tie 0..0 : {x}m.0 - {o} {x}.{k}\n'.format(
            x=x, n=n, a=at, k=2 * n, m=at + 2 * n, c=at + 2 * n + 1, o=ones)
        s.fmts.update({'s%d' % n: [1 << 64 * j for j in range(2 * n)] + [1 - (1 << 128 * n)] for n in (1, 3)})
        whole = lambda m, ins, n, e: '  mod %s\n%s  in tie 0..2^%d-1 : %s\n  out r r64 i0x%d%s\n  r = %s\nend\n' % (m, ins, 64 * n, e, n, full, e)
        found = dict(
            distance='  mod 0\n  in x r64 i0x3\n  in y r64 i3x3\n  out x r64 i0x3{0}\n  out y r64 i3x3{0}\n  out d word i6x3{0}\n  out m word i9{0}\n  out b word i10 : 0..1\n'
                     '  out tie 0..0 : m.0 - {2} b.0\n  out tie 0..0 : x - y - ({1}) (1 - 2 b.0)\nend\n'.format(full, number('d', 3), ones),
            square3='  mod p521\n  in a r64 i0x3\n  out r r64 i0x6%s\n  r = a * a\nend\n' % full,
            sum3=whole('p521', ''.join(elem(x, 2 * j, 2, 64) for j, x in enumerate('pqt')) + ''.join(signed(x, 6 + 4 * j, 1) for j, x in enumerate('uvw')), 6,
                       '(1 + 2^64 + 2^128) * (p + 2^64 * q + 2^128 * t) + 2^64 * u + 2^128 * v + 2^192 * w'),
            sum6=whole('p384', elem('p', 0, 6, 192) + elem('q', 6, 6, 192) + signed('u', 12, 3), 12, '(1 + 2^192) * (p + 2^192 * q) + 2^192 * u'),
            sum5=whole('p384', elem('p', 0, 6, 192) + elem('q', 6, 6, 192) + elem('u', 12, 6, 192), 12, '(1 + 2^192) * (p + 2^192 * q) - 2^192 * u'))
        if kind in found:
            s.stages[name] = i, found[kind]
            s.does[name] = '(Few.%s_does (%s.%s F) h_%s (by native_decide))' % (kind, name, 'holds' if kind == 'distance' else 'refines', name)
            return i
        proof = 'Few.%s_does %s(by native_decide)' % (kind, ''.join(s.does['part%d' % int(x[1])] + ' ' for x in {x[1] if kind[:3] != 'sig' else k: x for k, x in enumerate(f['body']) if x[0] == 'app'}.values()))
        head = '  use %s\n' % ' '.join(use) if use else ''
        if kind in ('product', 'square'):
            s.stages[name] = i, '  by NistP.Cores.A64P384.Few Few.%sSpec %s\n%s  mod p384\n%s  out r r64 i0x12%s\n  r = %s\nend\n' % (
                kind, proof, head, ''.join('  in a%d r64 i%dx6\n' % (j, 6 * j) for j in range(f['n'] // 6)), full, 'a0 * a1' if kind == 'product' else 'a0 * a0')
        else:
            s.stages[name], s.does[name] = (i, head + 'end\n'), '(Few.does_call h_%s (%s))' % (name, proof)
        return i

    def add(s, f, e, src, few=False):
        """the number of the function and the name of its stage"""
        if few and e.kind == 'product':
            i = s.few('product' if len(src) == 2 else 'square', inner(f, s.few))
            return i, 'part%d' % i
        i = s.number(f)
        if e.kind == 'linear':
            co = solve(fresh(f, e, src))
            how = ' + '.join(['a%d / 2' % j if 2 * c % P == 1 else '%s * a%d' % (small(c), j) for j, c in enumerate(co[:-1])] + [small(co[-1])] * (co[-1] != 0))
        else:
            how = e.how or 'a0'
        t, at = ('  by %s\n' % HAND[e.kind] if e.kind in HAND else '') + '  mod p384\n', 0
        for j, x in enumerate(src):
            t += side('in', 'a%d' % j, x, at, loose=how in ('a0 * a1', 'a0 * a0'))
            at += len(x.weights)
        t += side('out', 'r', e, 0, whole=e.kind in HAND) + '  r = %s\nend\n' % how
        for x in src + [e]:
            if len(x.weights) > 12 and x.cls == WIDE:
                s.fmts['w' + '_'.join(str(w >> 768) for w in x.weights[12:])] = x.weights
        return s.stage(i, t)

    def stage(s, i, t):
        name = next((n for n, u in s.stages.items() if u == (i, t)), 'part%d' % i if 'part%d' % i not in s.stages else 'part%d_%d' % (i, len(s.stages)))
        s.stages[name] = (i, t)
        return i, name

    def text(s):
        return ''.join('fmt %s %s\n' % (n, ' '.join(hex(x) if x >= 0 else '0-' + hex(-x) for x in w)) for n, w in s.fmts.items()) + ''.join(
            '%s %s part%d\n%s' % ('stage' if '  mod ' in t else 'seg', n, i, t) for n, (i, t) in s.stages.items())


def carve(f, lines, where, few, parts):
    """f as calls of parts only; the names of the parts' stages"""
    i_names, o_names = R.sides(lines, where)
    rnd, given = random.Random(5), {}
    for n in i_names:
        l = [sample(where[n][1], rnd) for _ in range(K)]
        given[n] = [tuple(v >> 64 * i & M for v in l) for i in range(where[n][0].n)]
    vals = run(f, [w for n in i_names for w in given[n]])
    defs = {'n%d' % (f['n'] + i): s for i, s in enumerate(f['body'])}
    es, ins, outs = elements(lines, where, few, given, any('@' in l for l in lines) and (defs, vals))
    by = {}
    for i, v in enumerate(vals):
        by.setdefault(v, []).append('n%d' % i)
    at, nodes, known = 0, {}, {}
    for n in i_names:
        nodes[ins[n]] = ['n%d' % (at + j) for j in range(len(ins[n].words))]
        at += len(ins[n].words)
    m, body, nxt, uses = {'n%d' % i: 'n%d' % i for i in range(f['n'])}, [], f['n'], []
    for e in nodes:
        known.update({a: e for a in nodes[e]})
    for e in es:
        if e.kind == 'input':
            continue
        allowed = {a for s in e.src for a in nodes[s]}

        like = {i: set(by.get(vec(w), [])) for i, w in enumerate(e.words) if len(set(vec(w))) > 1}
        passed = {id(w): a for s in e.src for w, a in zip(s.keep, nodes[s])}

        def find(v, j=None):
            """the last node with these values that depends on the sources only, and if possible on no other word of e than the generator's does"""
            fit = [(a, c) for a in reversed(by.get(v, [])) if (c := cone(defs, [a], known)) and c[1] <= allowed]
            others = {a for i, l in like.items() if j is not None and i not in e.before[j] for a in l} - set(by.get(v, []))
            return next((a for a, c in fit if not c[0] & others), fit[0][0] if fit else None)
        found = nodes[e.src[0]] if e.kind in ('lift', 'settle') else [passed.get(id(w)) or find(vec(w), j) if isinstance(w, V) else hex(w) for j, w in enumerate(e.words)]
        for n in o_names:      # results are the nodes that the function gives
            k = sum(len(outs[x].words) for x in o_names[:o_names.index(n)])
            if outs[n] is e and all((c := cone(defs, [a], known)) and c[1] <= allowed for a in f['outs'][k:k + len(found)]): found = f['outs'][k:k + len(found)]
        if e.cls == 'tried':      # on the samples the sum with delta hardly changes the upper words
            found, c = list(nodes[e.src[0]]), '0x0'
            for a, k in zip(found[:6], R.lines384.C.words(DELTA)):
                one = lambda *ops: next(n for n, s in defs.items() if s[1] in ops and sorted(s[2:4]) == sorted([a, hex(k)]) and s[4] == c)
                found.append(one('add', 'adc'))
                c = one('carry:64')
            found.append(c)
        if len(e.words) > 12 and e.cls == WIDE:       # the count of 2^768, in the words that the code has for it
            whole = find(e.top.v)
            if None in found[12:] or whole:
                assert whole, 'the count of 2^768'
                most = sum(w >> 768 for w in e.weights[12:])
                found, e.weights, e.top_ranges = found[:12] + [whole], e.weights[:12] + [1 << 768], ['0..%d' % most]
            else:
                e.top_ranges = ['0..1'] * (len(e.words) - 12)
        assert None not in found, ('not found', e.kind, e.how, [(s.kind, s.cls) for s in e.src], found, [by.get(vec(w)) for w in e.words])
        nodes[e] = found
        orders = [e.src] if e.kind == 'product' else [list(p) for p in itertools.permutations(e.src)] if len(e.src) < 5 else [e.src]
        orders = [p for p in orders if [(len(s.weights), s.cls) for s in p] == sorted([(len(s.weights), s.cls) for s in p], reverse=True)] or orders
        src, g = min(((p, canonical(defs, found, [a for s in p for a in nodes[s]])) for p in orders), key=lambda t: text(0, '', t[1]))
        i, name = parts.add(g, e, src, few)
        uses.append(name)
        body.append(['app', str(i), str(len(found))] + [m.get(a, a) for s in src for a in nodes[s]])
        for j, a in enumerate(found):
            if a[0] == 'n':
                m[a] = 'n%d' % (nxt + j)
                known[a] = e
        nxt += len(found)
    want = [a for n in o_names for a in nodes[outs[n]]]
    assert want == f['outs'], ('results', lines, want, f['outs'])
    return dict(n=f['n'], body=body, outs=[m[a] for a in want]), uses
