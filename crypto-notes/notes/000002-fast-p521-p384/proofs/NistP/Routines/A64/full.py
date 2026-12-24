"""full.py: cuts the word function of a piece written by gen/full384.go into parts, at the values that the generator marks (MARKS) and the executor reports (probes).
Nothing here is trusted: Lean compares the sequence of parts with the function, and checks a certificate for each part."""
import itertools, json, os, random, re, sys
sys.dont_write_bytecode = True
sys.setrecursionlimit(10**6)
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)) + '/words')
from carve import canonical, run, text, number, small, N, K, P, H, M, DELTA, args

HAND = 'NistP.Cores.A64P384.Hand NistP.Cores.A64P384.Hand.%sSpec NistP.Cores.A64P384.Hand.%s_holds (by native_decide)'
BY = dict(kept=HAND % ('lift', 'lift'), pick=HAND % ('pick', 'pick'), settled='NistP.Routines.A64.Settle settleSpec settle_holds (by native_decide)')
BOUND = dict(tight='0..p384', withH='%s..%s+p384' % (hex(H), hex(H)), sum='0..2*p384', folded='%s..2^577-1' % hex(DELTA), top='-p384..2^384+p384-1', settled='-p384..2^384+p384-1')
RANGES = dict(sum='0..2^64-1x6 0..1', folded='0..2^64-1x9 0..1', kept='0..2^64-1x9 0..1', top='0..2^64-1x6 -1..1', settled='0..2^64-1x6 -1..1')
piece = lambda x: (lambda a, b, c: (a, int(b), int(c)))(*x.split(':'))
bits = lambda s: [(a, lo + i) for a, lo, n in map(piece, s[1:]) for i in range(n)]
cuts = lambda a, i, b, m: ['n%d:%d:%d' % (j, max(0, a * i - b * j), min(b, a * i + a - b * j) - max(0, a * i - b * j)) for j in range(m) if b * j < a * i + a and a * i < b * j + b]
UNPACK = dict(n=6, body=[['cat'] + cuts(48, i, 64, 6) for i in range(8)], outs=N(6, 8))


class Element:
    def __init__(s, cls, words, extents=None, most=1):
        s.cls, s.words, s.extents, s.most = cls, words, extents, most
        s.weights = [1 << 48 * i for i in range(8)] if cls == 'limbs' else [1 << 64 * i for i in range(7)] + [0] * 7 if cls == 'both' else [1 << 64 * i for i in range(len(words))]

    def side(s, t, x, at, loose=False, whole=False):
        n = len(s.words)
        if s.cls == 'limbs':
            return '  %s %s r48 i%dx8 : %s\n' % (t, x, at, ' '.join('%d..%d' % e for e in s.extents))
        if s.cls == 'both':      # the sum s, d = s - p + 2^384 m, and m
            return ('  {t} {x} r64 i{a}x7 : 0..2^64-1x6 0..1\n  {t} bound {x} 0..2*p384\n  {t} {x}d word i{b}x6 : 0..2^64-1\n  {t} {x}m word i{c} : 0..1\n'
                    '  {t} tie 0..0 : {d} - {y} {x}m.0 - ({s}) + {p}\n').format(t=t, x=x, a=at, b=at + 7, c=at + 13, d=number(x + 'd', 6), y=hex(2**384), s=number(x, 7), p=hex(P))
        r = '0..2^64-1x12 0..%d' % s.most if n == 13 else RANGES.get(s.cls, '0..2^64-1' * whole)
        o = '  %s %s r64 i%dx%d%s\n' % (t, x, at, n, ' : ' * bool(r) + r) + ('  %s bound %s %s\n' % (t, x, BOUND[s.cls]) if s.cls in BOUND and not loose else '')
        if s.cls == 'kept': o += '  %s tie %s..2^577 : %s + %s\n' % (t, hex(DELTA), number(x, 6), number(x, 4, DELTA, 6))
        if s.cls == 'settled': o += '  %s tie 0..2^384-1 : %s + %s %s.6\n' % (t, number(x, 6), hex(DELTA), x)
        return o

    def sample(s, rnd):
        """words, and the value"""
        if s.cls == 'limbs':
            w = [rnd.randint(*e) for e in s.extents]
            return [x & M for x in w], sum(c * x for c, x in zip(s.weights, w))
        v = dict(tight=lambda: rnd.randrange(P), withH=lambda: H + rnd.randrange(P), loose=lambda: rnd.getrandbits(384), sum=lambda: rnd.randrange(2 * P), kept=lambda: rnd.getrandbits(576),
                 wide=lambda: rnd.getrandbits(768) + (rnd.randint(0, s.most) << 768) * (len(s.words) > 12), settled=lambda: rnd.randrange(-P, P + 2**384))[s.cls]()
        return [v >> 64 * i & M for i in range(len(s.words))], v

    def value(s, w): return sum(c * (x - (x >> 63 << 64) * (s.cls == 'limbs' or s.cls == 'top' and i == 6)) for i, (c, x) in enumerate(zip(s.weights, w)))


def formula(g, e, src, degree):
    """e as a polynomial in its sources, found on samples"""
    rnd = random.Random(7)
    x = [[s.sample(rnd) for s in src] for _ in range(K)]
    v = run(g, list(zip(*[sum((w for w, _ in row), []) for row in x])))
    out = [e.value([v[int(a[1:])][k] if a[0] == 'n' else int(a, 16) for a in g['outs']]) % P for k in range(K)]
    terms = [t for d in range(degree, -1, -1) for t in itertools.combinations_with_replacement(range(len(src)), d)]
    rows = [[eval('*'.join(['1'] + [str(x[k][i][1]) for i in t])) % P for t in terms] + [out[k]] for k in range(K)]
    for c in range(len(terms)):
        r = next(i for i in range(c, K) if rows[i][c])
        rows[c], rows[r] = rows[r], rows[c]
        rows[c] = [y * pow(rows[c][c], -1, P) % P for y in rows[c]]
        for i in range(K):
            if i != c and rows[i][c]: rows[i] = [(a - rows[i][c] * b) % P for a, b in zip(rows[i], rows[c])]
    assert all(r[-1] == 0 for r in rows[len(terms):]), ('no formula', e.cls, [s.cls for s in src])
    term = lambda c, t: small(c) if not t else 'a%d / 2' % t[0] if 2 * c % P == 1 else ('' if c == 1 and len(t) > 1 else small(c) + ' * ') + ' * '.join('a%d' % i for i in t)
    return ' + '.join(term(rows[c][-1], t) for c, t in enumerate(terms) if rows[c][-1])


class Parts:
    def __init__(s): s.fns, s.key, s.stages = [], {}, {}

    def add(s, f, t):
        i = s.key.setdefault(text(0, '', f), len(s.fns))
        if i == len(s.fns): s.fns.append(f)
        name = next((n for n, u in s.stages.items() if u == (i, t)), 'part%d' % i if 'part%d' % i not in s.stages else 'part%d_%d' % (i, len(s.stages)))
        s.stages[name] = i, t
        return i, name

    def lanes(s): return sorted({i for i, t in s.stages.values() if '# lifted' in t})
    def text(s): return ''.join('stage %s part%d\n%s' % (n, i, t) for n, (i, t) in s.stages.items())


def carve(f, marks, seen, inputs, parts):
    """f as calls of parts.  marks: of this piece; seen: mark -> what the probes report, by lane; inputs: (name, class) of six words each"""
    defs = {'n%d' % (f['n'] + i): s for i, s in enumerate(f['body'])}
    node = {tuple(s): a for a, s in defs.items() if s[0] == 'cat'}
    known, virtual, width, now, unpacked, tops, m, body, uses = {}, {}, {}, {}, {}, {}, {}, [], []
    count = itertools.count(10**7)
    for i, (n, c) in enumerate(inputs):
        now[n] = Element(c, N(6 * i, 6))
        known.update({a: now[n] for a in now[n].words}); m.update({a: a for a in now[n].words})

    def word(x):
        if x[:3] != 'cat': return x
        s = ('cat', *x[4:-1].split(','))
        if s not in node:
            node[s] = 'n%d' % next(count); defs[node[s]] = list(s)
        return node[s]

    def call(g, stage, e, src):
        i, name = parts.add(g, stage)
        at = f['n'] + sum(int(x[2]) for x in body)
        body.append(['app', str(i), str(len(e.words))] + [a for s in src for a in getattr(s, 'at', s.words)]); uses.append(name)
        e.at = N(at, len(e.words))
        for j, a in enumerate(e.words):
            if a[0] != 'n': continue
            m[a], known[a] = 'n%d' % (at + j), e
            if defs.get(a, ' ')[0] == 'cat':
                b = bits(defs[a])
                while b[-1][0] == '0x0': b.pop()
                virtual.update({y: (a, k) for k, y in enumerate(b) if y[0][0] == 'n' and y[0] not in known}); width[a] = len(b)

    def part(e, more={}):
        """the function of e and its sources"""
        d, same, met = {}, {}, []
        def visit(a, top=False):
            todo = [a]
            while todo:
                a = todo.pop()
                if a[0] != 'n' or a in d or a in same: continue
                if a in known and not (a in defs and defs[a][0] == 'cat' and bits(defs[a])[0] in more):
                    if known[a] not in met: met.append(known[a])
                    continue
                s = defs[a]
                if s[0] == 'cat':
                    new = []
                    for y in bits(s):
                        y, k = more.get(y) or virtual.get(y, y)
                        if new and new[-1][0] == y and (y[0] != 'n' and y == '0x0' or new[-1][1] + new[-1][2] == k): new[-1][2] += 1
                        else: new.append([y, k * (y != '0x0'), 1])
                    while len(new) > 1 and new[-1][0] == '0x0': new.pop()
                    if len(new) == 1 and new[0][1:] == [0, width.get(new[0][0])]:
                        same[a] = new[0][0]; todo.append(same[a]); continue
                    s = ['cat'] + ['%s:%d:%d' % tuple(y) for y in new]
                    if len(new) == 1 and new[0][1:] == [24, 24] and width.get(new[0][0]) == 48:      # as of any other limb
                        b = 'n%d' % next(count)
                        d[b], s = ['cat', new[0][0] + ':24:32'], ['op', 'sext:32', b, '0x0', '0x0']
                        todo.append(new[0][0])
                d[a] = s; todo += args(s)
        for a in e.words: visit(a)
        r = lambda y: same.get(y, y)
        d = {a: ['cat'] + [':'.join([r(x.split(':')[0])] + x.split(':')[1:]) for x in s[1:]] if s[0] == 'cat' else s[:2] + [r(y) for y in s[2:]] for a, s in d.items()}
        return d, [r(a) for a in e.words], met

    def make(e, degree=1, by=None, how=None, src=None, more={}, lanes=False):
        d, outs, met = part(e, more)
        assert src is None or set(map(id, met)) <= set(map(id, src)), (e.cls, how, [x.cls for x in met])
        key = lambda p: [(len(s.words), s.cls) for s in p]
        orders = [src] if src else [p for p in map(list, itertools.permutations(met)) if key(p) == sorted(key(p), reverse=True)]
        src, g = min(((p, canonical(d, outs, [a for s in p for a in s.words])) for p in orders), key=lambda t: text(0, '', t[1]))
        how = how or ('a0' if by else formula(g, e, src, degree))
        t, at = '  # lifted\n' * lanes + ('  by %s\n' % BY[by] if by else '') + '  mod p384\n', 0
        for j, x in enumerate(src):
            t += x.side('in', 'a%d' % j, at, loose=how in ('a0 * a1', 'a0 * a0')); at += len(x.words)
        call(g, t + e.side('out', 'r', 0, whole=bool(by)) + '  r = %s\nend\n' % how, e, src)
        return e

    def again(cls, e):      # the same words, of which more is said
        x = Element(cls, e.words)
        call(dict(n=len(e.words), body=[], outs=N(0, len(e.words))), '  by %s\n  mod p384\n%s%s  r = a0\nend\n' % (BY[cls], e.side('in', 'a0', 0), x.side('out', 'r', 0, whole=True)), x, [e])
        return x

    def limbs(e):
        if id(e) not in unpacked:
            x = Element('limbs', ['n%d' % next(count) for _ in range(8)], [(0, 2**48 - 1)] * 8)
            call(UNPACK, '  mod p384\n  in a0 r64 i0x6\n%s  r = a0\nend\n' % x.side('out', 'r', 0), x, [e])
            width.update({a: 48 for a in x.words})
            to = {}
            for j, a in enumerate(e.words):
                for k, y in [(k, (a, k)) for k in range(64)] + list(enumerate(bits(defs[a]) if defs.get(a, ' ')[0] == 'cat' else [])):
                    i, b = divmod(64 * j + k, 48); to[y] = x.words[i], b
            unpacked[id(e)] = x, to
        return unpacked[id(e)]
    both = None
    for k in marks:
        kind, name = k['kind'], k['name']
        words = lambda lane=0: [word(seen[i][lane]) if i else '0x0' for i in k['ids']]
        if kind == 'lanes':
            new = {}
            for lane, (x, e) in enumerate(zip(*(s.split(', ') for s in name.split(' = ', 1)))):
                src, more = [], {}
                def source(n):
                    if n[0] == 'H': return hex(H)
                    y = now[n[0]]
                    if y.cls != 'limbs':
                        y, to = limbs(y); more.update(to)
                    if y not in src: src.append(y)
                    return 'a%d' % src.index(y)
                how = re.sub(r'(?<!\w)[A-Za-z]\w*', source, e).replace('*', ' * ')
                new[x] = make(Element('limbs', words(lane), [tuple(map(int, r)) for r in k['extents']]), how=how, src=src, more=more, lanes=' * a' in how or ' * (' in how)
            now.update(new)
            continue
        w = words()
        if kind == 'both':
            both = w; continue
        if all(a in known for a in w if a[0] == 'n') and len({id(known[a]) for a in w if a[0] == 'n'}) == 1 and known[w[0]].words == w:
            e = known[w[0]]      # no more than a name
        elif kind == 'top': e = again('settled', make(Element('top', w), how='a0'))
        elif kind == 'folded': e = again('kept', make(Element('folded', w)))
        elif kind == 'product': e = make(Element('wide', w[:12 + (w[-1] != '0x0' and len(w) > 12)], most=2), 2)
        elif both:
            make(Element('both', both + [defs[w[0]][2]])); both = None
            e = make(Element('tight', w), by='pick')
        else: e = make(Element(kind, w))
        if name: now[name] = e
    return dict(n=f['n'], body=body, outs=[m[a] for a in f['outs']]), uses


def places(asm, name, labels=()):
    """mark -> the place behind its instruction and the register, from the remarks of the text"""
    t = open(asm).read()
    label, k, out = name, 0, {}
    for l in t[t.index('L%s:' % name):t.index('L%s_to:' % name)].split('\n')[1:]:
        c = re.sub(r'/\*.*?\*/', '', l).strip()
        if c.endswith(':'): label, k = c[:-1], 0
        elif c and c[0] != '.':
            k += 1
            out.update({int(i): ('%s+%d' % (label, k), r) for i, r in re.findall(r'#(\d+)=(\w+)', l)})
    return out


def pieces(path):
    out = []
    for k in map(json.loads, open(path)):
        if k['kind'] == 'write': out.append((k['name'], []))
        else: out[-1][1].append(k)
    return out


def probes(marks, at):
    ids = sorted({i for k in marks for i in k['ids'] if i})
    return ids, ''.join(' probe %s %s\n' % (at[i][0], at[i][1] + 'x2' * (at[i][1][0] == 'v')) for i in ids)
