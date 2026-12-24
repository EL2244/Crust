#!/usr/bin/env python3
"""turns.py DIR FIELD..: cuts the straight loops, which smallx has written to DIR (TURNS=DIR), at the factors and columns of their products, finds what the parts compute and
their ranges (needs stagex), and writes Check/IfmaTurns.lean, IfmaClasses.lean, FIELD.fn.links and FIELD.links.json.  Not trusted."""
import collections, concurrent.futures as cf, functools, hashlib, itertools, json, math, os, random, re, subprocess, sys, tempfile
sys.setrecursionlimit(100000)
here = os.path.dirname(os.path.abspath(__file__))
w521 = [47 + (14 - k) // 11 for k in range(11)]
P = {'ifma384': 2**384 - 2**128 - 2**96 + 2**32 - 1, 'ifma521': 2**521 - 1}
AT = {'ifma384': list(range(0, 384, 48)), 'ifma521': [0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143]}
outer = {'ifma384': lambda c: [(0, 9 << 45 if c == 0 else 6 << 48 if c == 100 else 3 * 2**48 - 1)] * 8, 'ifma521': lambda c: [(0, 2**w + 2**13 if c == 0 else 2**(w + 4) if c == 100 else 2**(w + 1) - 2) for w in w521]}
results = {'twice': range(4, 8), 'step': range(12, 20)}
loose = {('step', 13): 1, ('sqr', 6): 1, ('mul', 6): 1, ('mul', 2): 1, ('sum', 6): 100, ('sum', 2): 1, ('sum=', 6): 1, ('chord', 9): 1, ('chord', 12): 1, ('window', 2): 1}      # the class of what a register points to, if not 0
M, MUL = 2**64 - 1, ('mul52lo', 'mul52hi', 'mul', 'smulh', 'umulh', 'mul32s', 'mul32u')
signed = lambda a, w=64: (a + 2**(w - 1)) % 2**w - 2**(w - 1)
more_ops = {'mul': lambda a, b, c, w: a * b, 'smulh': lambda a, b, c, w: signed(a) * signed(b) >> 64, 'umulh': lambda a, b, c, w: a * b >> 64, 'mul32s': lambda a, b, c, w: signed(a, 32) * signed(b, 32),
    'mul32u': lambda a, b, c, w: a % 2**32 * (b % 2**32), 'sext': lambda a, b, c, w: signed(a, w), 'eqz': lambda a, b, c, w: int(a == 0), 'mux': lambda a, b, c, w: b if a else c,
    'carry': lambda a, b, c, w: a % 2**w + b % 2**w + c % 2 >> w, 'ovfAdd': lambda a, b, c, w: int((t := signed(a, w) + signed(b, w) + c % 2) != signed(t, w)), 'adc': lambda a, b, c, w: a + b + c % 2}

class Fn:
    def __init__(s, path):
        s.ins, s.outs, s.st, s.const, s.want, s.single = {}, {}, {}, {}, [], False      # single: one product a lane
        loc, atom = (lambda w: (w[0], *map(int, w[1:])) if w[0] != 'cell' else None), (lambda a: int(a[1:]) + 10**5 * (int(a[1:]) >= s.n) if a[0] == 'n' else -1 - int(a, 16))      # constants are negative
        order = []
        for w in map(str.split, open(path)):
            if w[0] == 'in': s.ins[int(w[1])] = loc(w[2:])
            elif w[0] == 'out': order.append(loc(w[2:]))
            elif w[0] == 'fn': s.n = int(w[3]); n = s.n + 10**5
            elif w[0] == 'outs': s.outs.update({l: atom(a) for l, a in zip(order, w[1:]) if l})
            elif w[0] == 'want': s.want.append(('reg', int(w[1])))
            elif w[0] == 'copy': s.outs[loc(w[2:])] = int(w[1])
            elif w[0] == 'const': s.const[loc(w[2:])] = int(w[1])
            elif w[0] == 'cat': s.st[n] = ('cat', [(atom(a), int(lo), int(k)) for a, lo, k in (t.split(':') for t in w[1:])]); n += 1
            elif w[0] == 'op': s.st[n] = (w[1], *map(atom, w[2:])); n += 1
        s.index()
    def then(s, g):
        """s, then g"""
        far = lambda a: a if a < 0 else a + 10**6 if a in g.st else s.outs.get(g.ins[a], s.at.get(g.ins[a], -1 - s.const.get(g.ins[a], 0)))
        s.st.update({far(i): ('cat', [(far(a), lo, k) for a, lo, k in t[1]]) if t[0] == 'cat' else (t[0], *map(far, t[1:])) for i, t in g.st.items()})
        s.outs.update({l: far(a) for l, a in g.outs.items()}); s.index(); return s
    def index(s):
        s.at = {l: k for k, l in s.ins.items()}
        s.users = collections.defaultdict(list)
        for i in s.st:
            for a in s.args(i): s.users[a].append(i)
    def mul(s, i): return (t := s.st.get(i, ' '))[0] in MUL and t[1] >= 0 and t[2] >= 0
    def args(s, i):
        t = s.st.get(i)
        return [] if t is None else [a for a in dict.fromkeys(x[0] for x in t[1]) if a >= 0] if t[0] == 'cat' else [a for a in dict.fromkeys(t[1:]) if a >= 0]
    def cone(s, nodes, stop=()):
        seen, todo = set(), [a for a in nodes if a >= 0]
        while todo:
            if (i := todo.pop()) not in seen:
                seen.add(i)
                if i not in stop: todo += s.args(i)
        return seen

def run(body, outs, x):
    v = {k: u & M for k, u in x.items()}
    at = lambda a: v[a] if a >= 0 else -1 - a
    for i, t in body:
        if t[0] == 'cat':
            r = k0 = 0
            for a, lo, k in t[1]: r, k0 = r | (at(a) >> lo & (1 << k) - 1) << k0, k0 + k
        else:
            o, a, b, c = t[0], *map(at, t[1:])
            if (g := more_ops.get(o.split(':')[0])): v[i] = g(a, b, c, int(o.split(':')[1]) if ':' in o else 64) & M; continue
            low = (a & 2**52 - 1) * (b & 2**52 - 1)
            r = sum((int(o[5:]) >> k & 1) * ((a if k & 4 else ~a) & (b if k & 2 else ~b) & (c if k & 1 else ~c)) for k in range(8)) if o[:5] == 'tern:' else {'add': a + b, 'sub': a - b, 'and': a & b, 'or': a | b,
                'xor': a ^ b, 'shl': a << b % 64, 'shr': a >> b % 64, 'sar': a - (a >> 63 << 64) >> b % 64, 'mul52lo': low & 2**52 - 1, 'mul52hi': low >> 52}[o]
        v[i] = r & M
    return [at(a) for a in outs]

def null(rows, p):
    rows, piv, n = [r[:] for r in rows], [], len(rows[0])
    for c in range(n):
        k = next((i for i in range(len(piv), len(rows)) if rows[i][c] % p), None)
        if k is None: continue
        r = len(piv); rows[r], rows[k] = rows[k], rows[r]; inv = pow(rows[r][c], -1, p); rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and (m := rows[i][c]): rows[i] = [(x - m * y) % p for x, y in zip(rows[i], rows[r])]
        piv.append(c)
    return [[1 if j == c else -rows[piv.index(j)][c] % p if j in piv else 0 for j in range(n)] for c in range(n) if c not in piv]

def cut(f, sources, sinks, inside, late):
    """a least set of nodes of inside between sources and sinks, the one next to the sinks if late"""
    flow, into = collections.defaultdict(int), collections.defaultdict(list)
    edge = collections.defaultdict(dict)
    def add(a, b, c): edge[a][b] = c; edge[b].setdefault(a, 0)
    for i in inside:
        add((i, 0), (i, 1), 1)
        if i in sources: add('s', (i, 0), 10**6)
        else:
            for a in f.args(i):
                if a in inside: add((a, 1), (i, 0), 10**6)
        if i in sinks: add((i, 1), 't', 10**6)
    def reach(start, forward):
        prev, todo = {start: None}, collections.deque([start])
        while todo:
            a = todo.popleft()
            for b in edge[a]:
                if b not in prev and (edge[a][b] if forward else edge[b][a]) > 0: prev[b] = a; todo.append(b)
        return prev
    while 't' in (prev := reach('s', True)):
        b = 't'
        while prev[b] is not None: edge[prev[b]][b] -= 1; edge[b][prev[b]] += 1; b = prev[b]
    r = reach('t', False) if late else prev
    return sorted(i for i in inside if ((i, 1) in r and (i, 0) not in r if late else (i, 0) in r and (i, 1) not in r))

class Vec:
    def __init__(s, nodes, cls=None): s.nodes, s.cls = list(nodes), cls

class Field:
    def __init__(s, name):
        s.name, s.p, s.L = name, P[name], len(AT[name])
        s.cls = {c: [[2**e for e in AT[name]], outer[name](c), 0] for c in (0, 1, 100)}      # places, spans, more
        s.pow = {pow(2, e, s.p): e for e in reversed(range(s.p.bit_length() + (0 if name == 'ifma521' else 500)))}
        s.memo, s.shared = {}, set()
    def number(s, w): return w
    def new(s, at, span, more, shared=False):
        if shared and (c := next((c for c, v in s.cls.items() if v == [at, span, more] and c in s.shared), None)): return c
        c = 1000 + len(s.cls) - 3; s.cls[c] = [at, span, more]; (s.shared.add if shared else s.shared.discard)(c); return c
    def text(s, f, body, args, outs):
        num = {a: k for k, a in reversed(list(enumerate(a for v in args for a in v.nodes)))}
        n = n0 = sum(len(v.nodes) for v in args)
        name = lambda a: 'n%d' % num[a] if a >= 0 else '%#x' % (-1 - a)
        l = []
        for i, t in body:
            l.append('cat ' + ' '.join('%s:%d:%d' % (name(a), lo, k) for a, lo, k in t[1]) if t[0] == 'cat' else 'op %s %s' % (t[0], ' '.join(map(name, t[1:])))); num[i] = n; n += 1
        return '%d\n%s\nouts %s\nend\n' % (n0, ''.join(x + '\n' for x in l).rstrip('\n'), ' '.join(map(name, outs))) if l else '%d\nouts %s\nend\n' % (n0, ' '.join(map(name, outs)))
    def stage(s, name, x, span=None):
        ins, (at, more), (k, pair, lin) = x['ins'], x['out'], x['e']
        fmt = lambda at: 'w' + hashlib.md5(str(at).encode()).hexdigest()[:8]
        rng = lambda sp: ' : ' + ' '.join('%#x..%#x' % tuple(r) for r in sp)
        v = lambda j: '(v%d - %d)' % (j, s.cls[ins[j]][2]) if s.cls[ins[j]][2] else 'v%d' % j
        head = ['fmt %s %s' % (fmt(a), ' '.join('%#x' % e if e >= 0 else '(0-%#x)' % -e for e in a)) for a in [s.cls[c][0] for c in ins] + [at]]
        l, n = ['stage %s %s' % (name, name), '  mod p' + s.name[4:]], 0
        for j, c in enumerate(ins): l.append('  in v%d %s i%dx%d%s' % (j, fmt(s.cls[c][0]), n, len(s.cls[c][0]), rng(s.cls[c][1]))); n += len(s.cls[c][0])
        terms = [(1, 'v0')] if x.get('same') else ([(k, '%s * %s' % (v(pair[0]), v(pair[1])))] if k else []) + [(c, '%s * %s' % (v(a), v(b))) for c, (a, b) in x.get('also', ())] + [(c, v(j)) for j, c in enumerate(lin) if c]
        e = '%d' % (0 if x.get('same') else more) + ''.join(' %s %d * %s' % ('+-'[c < 0], abs(c), t) for c, t in terms)
        return head, l + ['  out r %s i0x%d%s' % (fmt(at), len(at), rng(span) if span else ''), '  r = ' + e, 'end']
    def proved(s, x, span=None):
        head, l = s.stage('x', x, span)
        key = (x['text'], tuple(l))
        kept = os.environ.get('KEPT') and '%s/%s' % (os.environ['KEPT'], hashlib.sha256(repr((key, head)).encode()).hexdigest())      # results of earlier runs
        if kept and key not in s.memo and os.path.exists(kept): s.memo[key] = eval(open(kept).read()); s.why = ''
        if key not in s.memo:
            with tempfile.TemporaryDirectory() as t:
                open(t + '/x.fn', 'w').write('fn 0 x ' + x['text'])
                open(t + '/x.stages', 'w').write('table %s/x.fn\n%s\n' % (t, '\n'.join(list(dict.fromkeys(head)) + l)))
                r = subprocess.run([sys.executable, here + '/../../../tools-machine/stage.py', 'check', t + '/x.stages', '-o', t], capture_output=True, text=True)
                if 'PROVED' not in r.stdout: sys.exit('stage.py failed: ' + r.stderr[-400:])
                num = lambda a: eval(a.replace('^', '**'))
                s.memo[key] = [r for _, r in sorted((int(i), (num(a), num(b))) for a, b, i in re.findall(r'out range (\S+) (\S+) : (\d+)', open(t + '/x.spec').read()))] if ': PROVED' in r.stdout else None
                if s.memo[key] is None: s.why = r.stdout[-600:] + r.stderr[-300:] + '\n'.join(l)[:1500]
                if kept: open(kept, 'w').write(repr(s.memo[key]))
        return s.memo[key]
    def solve(s, body, args, nodes, pair, at=None, also=()):
        """places, coefficient of the product, coefficients of the arguments and the rest"""
        p, m = s.p, len(nodes)
        rows = []
        for _ in range((m if at is None else 1) + len(args) + len(also) + 6):
            w = [[random.randint(a + (b - a) // 4, b - (b - a) // 4) for a, b in s.cls[v.cls][1]] for v in args]
            t = [sum(u * e for u, e in zip(x, s.cls[v.cls][0])) - s.cls[v.cls][2] for x, v in zip(w, args)]
            y = list(map(s.number, run(body, nodes, {a: u for v, x in zip(args, w) for a, u in zip(v.nodes, x)})))
            rows.append([u % p for u in (y if at is None else [sum(u * e for u, e in zip(y, at))]) + ([-pair(t) if callable(pair) else -t[pair[0]] * t[pair[1]]] if pair else [0]) + [-u for u in t] + [-t[a] * t[b] for a, b in also] + [-1]])
        m = m if at is None else 1
        dead = [j for j in range(m) if len({r[j] for r in rows}) == 1 and m > 1]      # constant limbs
        l = [v for v in null([[0 if j in dead else u for j, u in enumerate(r)] for r in rows], p) if any(v[:m]) and not (sum(map(bool, v)) == 1)]
        if 'V' in os.environ and len(l) != 1: print('  kernel', len(l), 'of', m, 'words on', [(v.cls, len(v.nodes)) for v in args], 'body', len(body))
        if 'V' in os.environ and len(l) != 1 and pair and pair[0] == pair[1]: print(s.cls[args[0].cls], [t for i, t in body if t[0] == 'cat' and len(t[1]) == 1 and t[1][0][1] == 1], collections.Counter(t[0] for i, t in body), nodes)
        if len(l) != 1: return None
        best, small = None, lambda c: c - p if c > p // 2 else c
        for j in range(m):
            if j in dead or not l[0][j]: continue
            v = [c * pow(l[0][j], -1, p) % p for c in l[0]]
            c = list(map(small, v[m:-1]))
            if all(k in dead or v[k] in s.pow for k in range(m)) and max(map(abs, c)) < 100 and (best is None or sum(map(abs, c)) < best[0]):
                e = at or [1 if k in dead else 2**s.pow[v[k]] for k in range(m)]
                best = (sum(map(abs, c)), e, c[0], c[1:], (v[-1] + sum(rows[0][k] for k in dead)) % p)
        if not best and any(l[0][m:-1]):      # other weights
            v = [c * pow(next(filter(None, l[0][m:-1])), -1, p) % p for c in l[0]]
            if at is None and max(abs(small(c)) for c in v[m:-1]) < 100:
                best = (0, [1 if k in dead else 2**s.pow[v[k]] if v[k] in s.pow else small(v[k]) for k in range(m)], small(v[m]), list(map(small, v[m + 1:-1])), (v[-1] + sum(rows[0][k] for k in dead)) % p)
        if 'V' in os.environ and not best: print('  no scale', [hex(small(c * pow(next(filter(None, l[0])), -1, p) % p))[:12] for c in l[0]])
        return best and best[1:]

class Piece:
    def __init__(s, F, f, given, want):
        """given: vectors of inputs; want: lists of nodes with places and class (or None), or None to group the results by their origins"""
        s.F, s.f, s.known, s.links = F, f, list(given), []
        live = f.cone(want)
        muls = sorted(i for i in live if f.mul(i))
        depth = {}
        for i in sorted(live): depth[i] = max([depth[a] for a in f.args(i)], default=0) + f.mul(i)
        s.origin = {a: frozenset([('in', k)]) for k, v in enumerate(given) for a in v.nodes}
        up = {i: i for i in muls}
        def root(i):
            while up[i] != i: up[i] = i = up[up[i]]
            return i
        s.products = []
        for d in range(1, max(depth.values(), default=0) + 1):
            l = [i for i in muls if depth[i] == d]
            kind = lambda i: frozenset([s.tag(f.st[i][1]), s.tag(f.st[i][2])])
            held = {}      # the products under sums
            for i in sorted(live):
                if depth[i] < d: continue
                held[i] = ({i} if depth[i] == d else set()) if i in up else set().union(*(held.get(a, ()) for a in f.args(i)))
                by = {}
                for j in held[i]: j = root(j); k = by.setdefault(kind(j), j); up[j] = root(k)
                held[i] = {root(j) for j in held[i]}
            groups = collections.defaultdict(list)
            if f.single:      # columns that no carry joins yet
                for i in l: up[root(i)] = root(held.setdefault(kind(i), i))
            for i in l: groups[root(i)].append(i)
            for r, g in groups.items():
                for i in g: s.origin[i] = frozenset([('mul', r)])
                s.products.append(g)
        s.live, s.depth = live, depth
    def tag(s, i):
        if i < 0: return frozenset()
        if i not in s.origin: s.origin[i] = frozenset().union(*map(s.tag, s.f.args(i)))
        return s.origin[i]
    def link(s, nodes, first=(), at=None, pair=None, also=(), factor=False):
        """the vector of these nodes from known ones"""
        F, f = s.F, s.f
        if (v := next((v for v in s.known if set(v.nodes) == set(nodes)), None)): return v
        for skip in ([], 'partial'):
            use = list(first) + [v for v in reversed(s.known) if v not in first and not (skip and v.soft and v in partial)]
            stop = {a for v in use for a in v.nodes}
            own, hard = {a for v in first for a in v.nodes}, {a for v in use if not v.soft for a in v.nodes}
            if own: stop -= {a for a in f.cone(nodes, own | hard) & stop - own - hard if not f.cone([a], own) & hard - own}      # multiples of the factors
            cone = f.cone(nodes, stop)
            ends, args = cone & stop, list(dict.fromkeys(first))
            for v in sorted(use, key=lambda v: -len(ends & set(v.nodes)) / len(v.nodes)):
                if v not in args and (ends - {a for u in args for a in u.nodes}) & set(v.nodes): args.append(v)
            partial = [v for v in args if not set(v.nodes) <= ends]
            body = [(i, f.st[i]) for i in sorted(cone - stop) if i in f.st]
            if [i for i in cone - stop if i not in f.st]: sys.exit('an input in no element: %s' % [f.ins[i] for i in cone - stop if i not in f.st][:9])
            if r := F.solve(body, args, nodes, pair and [args.index(v) for v in pair], at, also := [[args.index(v) if isinstance(v, Vec) else v for v in y] for y in also]): break
        else: return None
        x = dict(text=F.text(f, body, args, nodes), ins=[v.cls for v in args], out=(r[0], r[3]), e=(r[1], pair and [args.index(v) for v in pair], r[2][:len(args)]), also=list(zip(r[2][len(args):], also)), args=args, factor=factor)
        if (span := F.proved(x)) is None: sys.exit('no certificate: ' + F.why)
        if pair and F.L == 11:      # the checker sharpens bounds when it is asked to: columns lie near those at the corners
            pick = (lambda a, b, m: a, lambda a, b, m: b, lambda a, b, m: min(a | m, b), lambda a, b, m: max(a, (b & ~m) - 1), lambda a, b, m: max(a, b & ~m))
            corner = lambda v, k: [[g(a, b, 2**47 - 1) for a, b in F.cls[v.cls][1]] for g in pick[:k]]
            seen = list(zip(*(run(body, nodes, {a: u for v, y in zip(args, w) for a, u in zip(v.nodes, y)}) for w in itertools.product(*(corner(v, 5 if v in pair else 2) for v in args)))))
            asks = [[(max(a, min(v) - room, 0), min(b, max(v) + room)) for (a, b), v in zip(span, seen)] for room in (6 << 52, 13 << 52, 20 << 52, 27 << 52)]
            span = next((a for a, ok in zip(asks, pool.map(lambda a: F.proved(x, a), asks)) if ok), span)
        v = Vec(nodes, F.new(r[0], span, r[3], True)); v.soft, v.span, v.at, v.more = not pair, span, r[0], r[3]
        x['vec'] = v; s.links.append(x); s.known.append(v)
        return v
    def multiply(s, outs):
        f = s.f
        ends, waiting = set(outs), []
        todo = sorted(s.products, key=lambda g: s.depth[g[0]])
        for d, level in itertools.groupby(todo, key=lambda g: s.depth[g[0]]):
            level = list(level)
            for v in s.soon:      # results that are ready
                if v not in s.done and max(s.depth[a] for a in v[0] if a >= 0) < d and not any(set(y[0]) & f.cone(v[0]) for y in waiting): s.done.append(v); s.give(v)
            def factors(g):
                stop = {a for v in s.known if not v.soft for a in v.nodes}
                kinds = sorted({s.tag(f.st[i][k]) for i in g for k in (1, 2)}, key=sorted)
                sides = [{f.st[i][k] for i in g for k in (1, 2) if s.tag(f.st[i][k]) == t} for t in kinds] if len(kinds) == 2 else [{f.st[i][k] for i in g} for k in (1, 2)]
                half = lambda a: half(t[1]) if a not in stop and (t := f.st[a])[0] == 'add' and t[1] == t[2] else a      # what is doubled is even
                both = lambda l: sorted(map(half, cut(f, stop, l, f.cone(l, stop), True)))
                a, b, c = both(sides[0]), both(sides[1]), both(sides[0] | sides[1])
                return (c, c) if len(c) <= max(len(a), len(b)) else (a, b)
            pairs = []
            for g in level:
                a, b = factors(g)
                if 'V' in os.environ: print(d, len(g), len(a), len(b), sorted(s.tag(f.st[g[0]][1])), sorted(s.tag(f.st[g[0]][2])), flush=True)
                pairs.append([s.link(x, factor=True) or sys.exit('no factor %s' % sorted(s.tag(x[0]))) for x in (a, b)])
            def columns(g, sums, late):
                pure = set(g)
                for i in sorted(s.live):
                    if i not in pure and s.depth[i] == d and not f.mul(i) and (not sums or f.st[i][0] in ('add', 'sub')) and all(a in pure or s.depth[a] < d for a in f.args(i)): pure.add(i)
                return cut(f, set(g), {i for i in pure if i in ends or any(u in s.live and u not in pure for u in f.users[i])}, pure, late)
            for g, (a, b) in zip(level, pairs):
                sums = f.cone(columns(g, 0, 1), {x for v in s.known for x in v.nodes})
                old = [y for y in waiting if set(y[0]) & sums]      # products whose terms stand in the same sums
                if any(s.link(columns(g, *w), (a, b, *(v for y in old for v in y[1])), pair=(a, b), also=[y[1] for y in old]) for w in ((0, 0), (0, 1), (1, 1))): waiting = [y for y in waiting if y not in old]
                else: waiting.append((g, (a, b)))
        if waiting: sys.exit('no product')
        for v in s.soon:
            if v not in s.done: s.give(v)
    def give(s, v):
        """the result in a class of its own, which later parts take, and the same in the class that is wanted"""
        nodes, locs, at, cls = v
        F, u = s.F, s.link(nodes, at=at)
        if u:
            c, k = F.cls[u.cls], [u.nodes.index(a) for a in nodes]
            if cls is None and sorted(c[0]) == sorted(F.cls[0][0]):      # in the order of the field
                locs = [locs[nodes.index(u.nodes[c[0].index(e)])] for e in F.cls[0][0]]; nodes = [s.f.outs[l] for l in locs]; k = [u.nodes.index(a) for a in nodes]
            w = Vec(nodes); w.at, w.span, w.more = [c[0][j] for j in k], [c[1][j] for j in k], c[2]
            fits = lambda d: w.at == F.cls[d][0] and not w.more and all(x[0] <= y[0] and y[1] <= x[1] for x, y in zip(F.cls[d][1], w.span))
            w.cls = next(filter(fits, (0, 1, 100)), None) if cls == 0 else cls
            if cls != 0 or w.cls is not None:
                s.links.append(dict(text=F.text(s.f, [], [u], nodes), ins=[u.cls], out=(w.at, w.more), e=(0, None, [1]), args=[u], vec=w, same=True)); s.gave.append((w, locs)); return
        if cls != 0: sys.exit('no value for %s' % (locs[:2],))
        print('left out:', locs[0])

def planes(F, kind, f, locs):
    by = collections.defaultdict(dict)
    for l in locs:
        if l[0] == 'mem': by[l[1], (l[2] + 2400) % 4800 - 2400][(l[2] + 2400) // 4800] = l
    return [([d[k] for k in range(F.L)], loose.get((kind, r), loose.get((kind.rstrip('='), r), 0))) for (r, o), d in sorted(by.items()) if len(d) == F.L]

reads = lambda f, locs: {f.ins[i] for i in f.cone([f.outs[l] for l in locs if l in f.outs]) if i in f.ins}
def piece(F, kind, f, carried, soon, final=()):
    """soon: places with weights and class, or a set of places that are grouped by their origins"""
    mine, state = reads(f, [*(soon if isinstance(soon, set) else [l for v in soon for l in v[0]]), *(l for v in final for l in v[0])]), {l for v in carried for l in v[0]}
    given = [(locs, c) for locs, c in carried + planes(F, kind, f, [l for l in f.at if l not in state]) if mine & set(locs)]
    extra = itertools.count(10**7)
    vs = [Vec([f.at[l] if l in f.at else next(extra) for l in locs], c) for locs, c in given]
    for v in vs: v.soft = False
    s = Piece(F, f, vs, [f.outs[l] for l in [*(soon if isinstance(soon, set) else [l for v in soon for l in v[0]]), *(l for v in final for l in v[0])]])
    s.given, s.done, s.gave = given, [], []
    if isinstance(soon, set):
        by = collections.defaultdict(list)
        for l in sorted(soon): by[s.tag(f.outs[l])].append(l)
        soon = []
        for locs in by.values():
            while locs:      # copies, and values that are made of others
                one = list({f.outs[l]: l for l in reversed(locs)}.values())[::-1]
                if len(one) > F.L + 5:
                    nodes = {f.outs[l] for l in one}
                    low = [l for l in one if not f.cone(f.args(f.outs[l]), nodes) & nodes]
                    one = low if len(low) == F.L else one[:F.L]
                soon.append((one, None, None)); locs = [l for l in locs if l not in one]
    s.copies = [(locs, v.cls, v) for locs, at, c in soon for v in vs if final != () and {f.outs[l] for l in locs} == set(v.nodes)]      # these keep their class
    soon = [x for x in soon if x[0] not in [y[0] for y in s.copies]] + list(final)
    s.soon = [([f.outs[l] for l in locs], locs, at, c) for locs, at, c in soon]
    s.multiply([a for v in s.soon for a in v[0]])
    return s

def family(F, d, kind, E, Ts, Xs):
    """E begins, the Ts carry a state, the Xs end: names, functions, and for the Xs the places of results"""
    live = set().union(*({l for v in final for l in v if not f or l not in f.outs} | (reads(f, sum(final, [])) if f else set()) for _, f, final in Xs))
    while (more := live.union(*(reads(f, live) for _, f in Ts))) != live: live = more
    first = E[1] if E[1].st and any(map(E[1].mul, E[1].st)) else Fn('%s/%s' % (d, E[0])).then(Ts[0][1])      # the state is grouped after products
    state = {l for l in live if l in Ts[0][1].outs and E[1].outs.get(l, -1) >= 0}
    fixed = {l: E[1].const[l] for l in live if l in E[1].const and l not in state}
    later = Ts + [x[:2] for x in Xs if x[1] and x[1].st]
    if any(l in f.at for l in fixed for _, f in later):      # smallx has to run again, with these constants
        for n, f in later: open('%s.%s.fixed' % (d, n), 'w').write(repr({l: v for l, v in fixed.items() if l in f.at}))
        return [(n, None) for n, _ in later]
    assert all(T.const.get(l) == v or l not in T.outs and l not in T.const for l, v in fixed.items() for _, T in Ts), 'not constant'
    e = piece(F, kind, first, [], state)
    if first is not E[1]: e = piece(F, kind, E[1], [], [(l, v.at, -1) for v, l in e.gave])
    g = 40 if F.L == 8 else 8
    hull = lambda a, b: [(min(x[0], y[0] >> g << g), max(x[1], -(-y[1] >> g) << g)) for x, y in zip(a, b)]
    carried = [(locs, F.new(v.at, hull(v.span, v.span), v.more)) for v, locs in e.gave]
    at = {tuple(l): c for l, c in carried}
    print(E[0], len(e.links), 'links; state', [len(l) for l, _ in carried], flush=True)
    for turn in range(12):
        mark, again, ts = dict(F.cls), False, []
        for n, T in Ts:
            ts.append((n, t := piece(F, n[len(F.name):].rstrip('+') if kind == 'rows' else kind, T, carried, [(locs, F.cls[c][0], c) for locs, c in carried if locs[0] in T.outs])))
            for v, locs in t.gave:
                c = F.cls[at[tuple(locs)]]
                assert v.more == c[2] and v.at == c[0], 'another constant or other places'
                if any(y[0] < x[0] or y[1] > x[1] for x, y in zip(c[1], v.span)): c[1] = hull(c[1], v.span); again = True
            print(n, turn, len(t.links), 'links', flush=True)
        if not again: break
        F.cls = mark
    else: sys.exit('no end')
    for v, locs in e.gave: v.cls = at[tuple(locs)]
    return [(E[0], e)] + ts + [(n, piece(F, kind, f, carried, soon)) for n, f, final in Xs if f and f.st and (soon := [(v, F.cls[0][0], 0) for v in final if all(f.outs.get(a, -1) >= 0 for a in v)])]

def sequence(F, d, kind, l, final):
    """pieces that follow one another; final: the places of the results"""
    need, fixed, out = [{x for v in final for x in v}], {}, []
    for _, f in l[:0:-1]: need.insert(0, reads(f, need[0]) | need[0] - set(f.outs) - set(f.const))
    again = []
    for n, f in l:
        if (mine := {x: v for x, v in fixed.items() if x in f.at}): open('%s.%s.fixed' % (d, n), 'w').write(repr(mine)); again.append((n, None))
        fixed = {x: v for x, v in fixed.items() if x not in f.outs} | f.const
    if again: return again
    carried = []
    for k, (n, f) in enumerate(l):
        f.single = True
        last = [(v, F.cls[0][0], 0) for v in final if v[0] in f.outs and not any(v[0] in g.outs for _, g in l[k + 1:])]
        s = piece(F, kind, f, carried, {x for x in need[k] if f.outs.get(x, -1) >= 0} - {x for v in last for x in v[0]}, last)
        for v, _ in s.gave: v.cls = F.new(v.at, v.span, v.more, True) if v.cls is None else v.cls
        carried = [c for c in carried if c[0][0] not in f.outs] + [(sorted(locs, key=lambda x: v.nodes.index(f.outs[x])), c) for locs, c, v in s.copies] + [(locs, v.cls) for v, locs in s.gave]
        if s.links: out.append((n, s))
        print(n, len(s.links), 'links', flush=True)
    return out

def pieces(F, d, field):
    have = sorted(x[len(field):] for x in os.listdir(d) if x.startswith(field))
    read = lambda n: (field + n, Fn('%s/%s%s' % (d, field, n)))
    plane = lambda r, l: [[('mem', r, 8 * e + 4800 * k) for k in range(F.L)] for e in l]
    for n in have:
        kind = re.sub(r'\d|\+|_turn', '', n)
        if n.endswith('_turn'):
            T = read(n); base = 9 if any(l[:2] == ('mem', 9) for l in T[1].outs) else 7
            X, final = read(n[:-4] + 'last') if n[:-4] + 'last' in have else (None, None), plane(base, results[kind])
            yield from family(F, d, kind, read(n[:-4] + 'first'), [T], [(*X, X[1] and [v for v in final if all(l in X[1].outs for l in v)] or final)])
        elif (m := re.fullmatch(r'([a-z]+)(\d)_0(\W*)', n)):
            l = [read(x) for x in have if re.fullmatch(r'%s%s_\d%s' % (m[1], m[2], re.escape(m[3])), x)]
            final = [l[-1][1].want[k:k + F.L] for k in range(0, len(l[-1][1].want), F.L)] or [v for r in (7, 9) for v in plane(r, range(int(m[2])))]
            yield from sequence(F, d, m[1] + '=' * ('=' in n), l, final)
        elif n == 'double': yield from family(F, d, 'rows', read('enter'), [read(x) for x in have if x in ('double', 'window')], [(*read(x), plane(9 if '=' in x else 10, range(3))) for x in have if x[:5] == 'leave'])
        elif kind.rstrip('=') in ('sqr', 'mul', 'sum', 'chord'):
            name, f = read(n)
            final = [f.want[k:k + F.L] for k in range(0, len(f.want), F.L)] or [v for v, _ in planes(F, kind, f, [l for l in f.outs if l[:2] in (('mem', 7), ('mem', 9))])]
            yield name, (s := piece(F, kind, f, [], [(v, F.cls[0][0], 0) for v in final]))
            print(name, len(s.links), 'links', flush=True)

watch = lambda l: '.reg %d' % l[1] if l[0] == 'reg' else '.mem %d (%d)' % l[1:]
def lanes(s):
    need = {v: {k} for k, v in enumerate(s.known[:len(s.given)])}
    for x in s.links: need[x['vec']] = set().union(*(need[v] for v in x['args']))
    by = collections.defaultdict(list)
    for k, (v, _) in enumerate(s.gave): by[tuple(sorted(need[v]))].append(k)
    return str([(list(a), b) for a, b in by.items()])

def main(d, names):
    text, turns = '-- Written by X86/turns.py. Do not edit.\nimport NistP.Small.Check.Turn\nnamespace NistP.Small.X86.Ifma\nset_option maxRecDepth 100000\n', []
    again, classes = False, ''
    for name in P:
        F, links, index = Field(name), [], {}
        own = collections.defaultdict(set)
        for field, (n, s) in ((x, y) for x in names if x[-3:] == name[-3:] for y in pieces(F, d, x)):
            fixed = eval(open(x).read()) if os.path.exists(x := '%s.%s.fixed' % (d, n)) else {}
            if not s: turns.append('  { name := "%s", fixed := [%s] }' % (n, ', '.join('(%s, %d)' % (watch(l), v) for l, v in sorted(fixed.items())))); again = True; continue
            num = {v: list(range(k, k + len(v.nodes))) for v, k in zip(s.known, itertools.accumulate([0] + [len(l) for l, _ in s.given]))  if v in s.known[:len(s.given)]}
            parts, k = [], 2**20
            for x in s.links:
                x['cls'] = x['vec'].cls
                if not F.proved(x, F.cls[x['cls']][1]): sys.exit('no certificate at last: ' + F.why)
                key = (x['text'], tuple(x['ins']), x['cls'], x.get('factor'))
                if key not in index: index[key] = len(links); links.append(x)
                own[field].add(index[key])
                parts.append('(%d, %s, %d)' % (index[key], sum((num[v] for v in x['args']), []), len(x['vec'].nodes)))
                num[x['vec']] = list(range(k, k + len(x['vec'].nodes))); k += len(x['vec'].nodes)
            turns.append('  { name := "%s"\n    fixed := [%s]\n    ins := [%s]\n    parts := [%s]\n    outs := [%s]\n    lanes := %s }' % (n, ', '.join('(%s, %d)' % (watch(l), v) for l, v in sorted(fixed.items())),
                ',\n      '.join('(%d, [%s])' % (c, ', '.join(map(watch, l))) for l, c in s.given), ',\n      '.join(parts), ',\n      '.join('(%d, %s, [%s])' % (v.cls, num[v], ', '.join(map(watch, l))) for v, l in s.gave), lanes(s)))
        def expr(x):
            (k, pair, lin), more = x['e'], x['out'][1]
            if x.get('same'): return '(.var 0)'
            v = lambda j: '(.sub (.var %d) (.num %d))' % (j, F.cls[x['ins'][j]][2]) if F.cls[x['ins'][j]][2] else '(.var %d)' % j
            terms = ([(k, '(.mul %s %s)' % (v(pair[0]), v(pair[1])))] if k else []) + [(c, '(.mul %s %s)' % (v(a), v(b))) for c, (a, b) in x.get('also', ())] + [(c, v(j)) for j, c in enumerate(lin) if c]
            g, e = math.gcd(not x['factor'], *(c for c, _ in terms)), '(.num 0)'      # multiples are sums, as in the formulas, but for that of a whole factor
            minus = x['factor'] and all(c < 0 for c, _ in terms)
            for c, t in terms:
                for _ in range(abs(c) // g): e = '(.%s %s %s)' % ('add' if c > 0 or minus else 'sub', e, t)
            e = '(.%s (.num %d) %s)' % ('sub' if minus else 'add', more, e if g == 1 and not minus else '(.mul (.num %d) %s)' % (g, e))
            return e
        classes += '\ndef classes%s : List (List Int × List (Nat × Nat)) := [%s]\n' % (name[4:], ',\n  '.join('(%s, [%s])' % ([] if c[0] == F.cls[0][0] else c[0], ', '.join('(%#x, %#x)' % tuple(r) for r in c[1])) for k, c in sorted(F.cls.items()) if k >= 1000))
        text += '\ndef links%s : List Link := [%s]\n' % (name[4:], ',\n  '.join('⟨%s, (%d, %d), %s⟩' % ([(c, len(F.cls[c][0])) for c in x['ins']], x['cls'], len(x['out'][0]), expr(x)) for x in links))
        for field in (name, name.replace('a', 'a128')):
            l = [(k, x) for k, x in enumerate(links) if k in own[field]]
            open('%s/%s.fn.links' % (here, field), 'w').write(''.join('fn link%d %s' % (k, x['text']) for k, x in l))
            st = [F.stage('link%d' % k, x, F.cls[x['cls']][1]) for k, x in l]
            json.dump(dict(head=list(dict.fromkeys(h for a, _ in st for h in a)), stages=[y for _, b in st for y in b], links=[(k, len(x['ins']), len(x['out'][0])) for k, x in l]), open('%s/%s.links.json' % (here, field), 'w'))
    open(here + '/../Check/IfmaClasses.lean', 'w').write('-- Written by X86/turns.py. Do not edit.\nnamespace NistP.Small.X86.Ifma\nset_option maxRecDepth 100000\n' + classes + '\nend NistP.Small.X86.Ifma\n')
    open(here + '/../Check/IfmaTurns.lean', 'w').write(text + '\ndef turns : List Turn := [\n%s]\n\nend NistP.Small.X86.Ifma\n' % ',\n'.join(turns))
    sys.exit(3 * again)

random.seed(1); pool = cf.ThreadPoolExecutor(int(os.environ.get('J', 8)))
if __name__ == '__main__': main(sys.argv[1], sys.argv[2:])
