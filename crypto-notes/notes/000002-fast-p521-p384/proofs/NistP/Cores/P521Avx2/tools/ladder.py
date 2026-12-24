"""Sides of the ladder's stages: elements by slots, relations between forms from samples, ranges by iteration."""
import sys, random, pickle, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../tools-machine'))
import wordfn
from lib import *
M = 2**64 - 1
sg = lambda v: v - 2**64 if v >> 60 == 15 else v
def record(T, top, inputs):
    rec = {}
    class R:
        def __init__(s, i, f): s.i, s.f = i, f
        def run(s, x, t): y = s.f.run(x, t); rec.setdefault(s.i, []).append((x, y)); return y
    tab = [f and R(i, f) for i, f in enumerate(T)]
    for x in inputs: tab[top].run(x, tab)
    return rec
def sites(T, top, outer):
    """for each call below top (through the functions in outer): function and, for each argument, ('o', g, j), ('c', v) or None"""
    res = []
    def walk(F, src):
        f = T[F]; v = list(src); e = lambda a: ('c', sg(a[1])) if a[0] == 'c' else v[a[1]]
        for s in f.body:
            if s[0] == 'app':
                a = [e(x) for x in s[2]]
                if s[1] in outer: v += walk(s[1], a)
                else: res.append((s[1], a)); v += [('o', s[1], j, len(res)) for j in range(s[3])]
            else: v.append(e(s[2]) if s[:2] == ('op', 'sext:32') else e(s[1][0][0]) if s[0] == 'cat' and [x[1:] for x in s[1]] == [(0, 32)] else None)
        return [e(a) for a in f.outs]
    walk(top, [None] * T[top].nin)
    return res
def elements(s, side, slots):
    res = []
    def w(o):
        try: return word(s, side, 'rdi', o)
        except AssertionError: return None
    for n, a in slots.items():
        for f, l in (('w', [w(a + wplace(i)) for i in range(9)]), ('s', [w(a + (64 if i == 8 else -128 + 8 * i)) for i in range(9)])):
            if None not in l and (f == 'w' or a < 3200): res.append((n + f, l))
    used = [set(l) for n, l in res if n[-1] == 'w']
    return [(n, l) for n, l in res if n[-1] == 'w' or not any(l[0] in u for u in used)]
def ties(vals, words):
    """vals[i]: samples of word i; words: those that are limbs"""
    key = {}
    res, L = [], 2**29 - 1
    norm = lambda v: tuple(x - v[0] for x in v)
    first = {}
    for w in words:
        k = norm(vals[w])
        if len(set(k)) > 1 and k in first: res.append(([(w, 1), (first[k], -1)], vals[w][0] - vals[first[k]][0]))
        else: first[k] = w
    by = {}
    for i, v in enumerate(vals):
        if i in words or len(set(v)) < 2: continue
        k = norm(v)
        if k in first: res.append(([(i, 1), (first[k], -1)], v[0] - vals[first[k]][0])); words = words + [i]
        else: by.setdefault(tuple(v), []).append(i)
    seen, same, res = set(), res, []
    for w in words:
        lo, hi = tuple(x & L for x in vals[w]), tuple(x >> 29 for x in vals[w])
        if (lo, hi) in seen: continue
        seen.add((lo, hi))
        g = lambda t, c: by.get(tuple(c * x for x in t), [])
        if g(lo, 1) and g(hi, 1):
            res.append(([(w, 1), (g(lo, 1)[0], -1), (g(hi, 1)[0], -2**29)], 0))
            for t in (lo, hi):
                res += [([(x, 1), (g(t, 1)[0], -1)], 0) for x in g(t, 1)[1:]] + [([(x, 1), (g(t, 1)[0], -2)], 0) for x in g(t, 2)]
        elif g(lo, 2) and g(hi, 2):
            res.append(([(w, 2), (g(lo, 2)[0], -1), (g(hi, 2)[0], -2**29)], 0))
            for t in (lo, hi): res += [([(x, 1), (g(t, 2)[0], -1)], 0) for x in g(t, 2)[1:]]
    return res + same
def up(x):
    if x <= 0: return -down(-x)
    b = 1 << x.bit_length() - 1; e = x - b
    return b + (e | (1 << max(e.bit_length() - 5, 0)) - 1)
def down(x):
    if x < 0: return -up(-x - 1) - 1
    return x >> max(x.bit_length() - 5, 0) << max(x.bit_length() - 5, 0)
class Kernels:
    """variants of the two multiplications, made as the calls need them"""
    def __init__(s, S, mul, sqr, fn, d): s.S, s.mul, s.sqr, s.fn, s.d, s.muls, s.sqrs = S, mul, sqr, fn, d, [], []
    def specs(s): return split_kernels(s.S, s.mul, s.sqr, s.muls, s.sqrs), [x[0] for x in s.muls + s.sqrs]
    def calls(s):
        res = {}
        for t, (g, text, sq) in zip(split_kernels(s.S, s.mul, s.sqr, s.muls[:1], s.sqrs[:1]), ((s.mul, lambda a: ['* v%d v%d' % tuple(a)], 0), (s.sqr, lambda a: ['sq v%d' % a[0]], 1))):
            el = lambda side: [[tuple(map(pnum, x.split('*'))) for x in l.split()[2:]] for l in t.splitlines() if l.startswith(side + ' elem')]
            # sums of a product are unsigned; of a square signed where they can be negative
            u = lambda k: (lambda v: v) if not sq or k < 4 or k == 20 else (lambda v: v - 2**64 if v >> 62 == 3 else v)
            res[s.S[g].id] = (el('in'), [[(j, w, u(k)) for k, (j, w) in enumerate(e)] for e in el('out')], text)
        return res
    def add(s, l, x):
        if x[1:] in [y[1:] for y in l]: return False
        l.append(x); r = stagex(s.fn, s.specs()[0], s.d, [x[0]]); print(x[0], [[hex(v) for v in t] for t in x[1:]], r[:1500], flush=True)
        return 'NOT PROVED' not in r and 'PROVED (' in r
    def more(s, g, r):
        top = lambda v: (v >> 54 << 54) + 2**40 - 1 if v % 2**54 < 2**40 else v | 2**54 - 1
        low = lambda v: 0 if v >= 0 else v >> 29 << 29
        hi = [top(v) for v in r[1::2]]
        for k in range(0, len(hi), 9): hi[k:k + 8] = [max(hi[k:k + 8])] * 8
        if g == s.S[s.mul].id: return s.add(s.muls, ('%s%d' % (s.mul, len(s.muls)), hi[:9], hi[9:]))
        return s.add(s.sqrs, ('%s%d' % (s.sqr, len(s.sqrs)), [low(v) for v in r[::2]], hi))
def linsolve(cols, rhs):
    """coefficients c with sum c_i cols[i] = rhs modulo P; of dependent columns the earlier count"""
    n = len(cols); rows = [[c[t] for c in cols] + [rhs[t]] for t in range(len(rhs))]; piv = []
    for i in range(n):
        k = next((t for t in range(len(piv), len(rows)) if rows[t][i] % P), None)
        if k is None: continue
        r = len(piv); rows[r], rows[k] = rows[k], rows[r]; inv = pow(rows[r][i], -1, P); rows[r] = [x * inv % P for x in rows[r]]
        for t in range(len(rows)):
            if t != r and rows[t][i]: c = rows[t][i]; rows[t] = [(x - c * y) % P for x, y in zip(rows[t], rows[r])]
        piv.append(i)
    assert len(rows) > len(piv) + 2 and not any(rows[t][n] for t in range(len(piv), len(rows))), 'no linear form'
    return {i: rows[r][n] for r, i in enumerate(piv) if rows[r][n]}
def program(T, g, xs, i, o, calls):
    """lines that follow the calls; calls: function -> (elements of arguments, of results, lines as text of the arguments' variables)"""
    val = lambda e, x: sum(w * sg2(x[k], k, e) for k, w in e) % P
    sg2 = lambda v, k, e: sg(v)
    f = T[g]; nodes = [f.nodes(x, T) for x in xs]
    at = lambda a, v: a[1] if a[0] == 'c' else v[a[1]]
    cols, names, lines = [[1] * len(xs)] + [[val(e, x) for x in xs] for e in i.elems], [None] + list(range(len(i.elems))), []
    def lin(rhs):
        t = [(names[k], c - P if 2 * c > P else c) for k, c in linsolve(cols, rhs).items()]
        t = [num(c) if v is None else 'v%d' % v if c == 1 else '* %s v%d' % (num(c), v) for v, c in t] or ['0']
        lines.append('+ ' * (len(t) - 1) + t[0] + ''.join(' ' + x for x in t[1:]) if len(t) < 3 else ''.join('+ %s ' % x for x in t[:-1]) + t[-1])
        return len(i.elems) + len(lines) - 1
    for k, s in enumerate(f.body):
        if s[0] != 'app': continue
        ei, eo, text = calls[s[1]]
        a = [lin([sum(w * sg(at(s[2][j], v)) for j, w in e) % P for v in nodes]) for e in ei]
        for e, t in zip(eo, text(a)):
            lines.append(t); names.append(len(i.elems) + len(lines) - 1)
            cols.append([sum(w * u(v[f.first[k] + j]) for j, w, u in e) % P for v in nodes])
    outs = [lin([sum(w * sg(at(f.outs[j], v)) for j, w in e) % P for v in nodes]) for e in o.elems]
    return lines, outs
def solve(fn, S, T, top, outer, rec, names, slots, extra, more, samples, kernels, d):
    """extra(name): elements and ranges given by hand: [(indices, weights, lo, hi)]"""
    gid = {S[n].id: n for n in names}
    st = [(g, a) for g, a in sites(T, top, outer) if g in gid]
    I, O = {}, {n: Side() for n in names}
    for n in names:
        s = S[n]; el = elements(s, 'in', slots) + [('y', l) for l in more(n, 'in')]; i = I[n] = Side()
        xs = [x for x, y in rec[s.id]]
        good = [x for x in xs[len(xs) // 3:]][:40]
        vals = [[sg(x[k]) for x in good] for k in range(len(xs[0]))]
        i.names = [m for m, l in el]; i.elems = [[(k, 2**(58 * t)) for t, k in enumerate(l)] for m, l in el]
        for t, c in ties(vals, [k for m, l in el for k in l]): i.tie(*t, c=c)
        for e, c, _ in i.sums: assert all(sum(sg(x[k]) * w for k, w in e) == c for x in xs), (n, e)
        i.need = sorted({k for e in i.elems + [t[0] for t in i.sums] for k, w in e})
        for idx, wt, lo, hi in extra(n): i.elems.append(list(zip(idx, wt))); i.rng(idx, lo, hi); i.names.append('x')
        eo = elements(s, 'out', slots); O[n].names = [m for m, l in eo]; O[n].elems = [[(k, 2**(58 * t)) for t, k in enumerate(l)] for m, l in eo]
        for l in more(n, 'out'): O[n].elems.append([(k, 2**(58 * t)) for t, k in enumerate(l)]); O[n].names.append('y')
        print(n, 'in', i.names, len(i.sums), 'ties; out', O[n].names)
    done = set()
    for g, a in st:
        for e, c, _ in I[gid[g]].sums:
            src = [a[k] for k, w in e]
            if all(x and x[0] == 'c' for x in src): continue
            if len({a[k] for k, w in e}) == 1: continue
            assert all(x and x[0] == 'o' and x[3] == src[0][3] for x in src), (gid[g], e, src)
            t = (src[0][1], tuple((x[2], w) for x, (k, w) in zip(src, e)), c)
            if t not in done and t[0] in gid: done.add(t); O[gid[t[0]]].tie(*t[1], c=c)
    def mixed(n):
        xs, r, par = samples(n), random.Random(3), {}
        def root(x):
            while par.setdefault(x, x) != x: x = par[x]
            return x
        for e in I[n].elems + [t[0] for t in I[n].sums]:
            for k, w in e: par[root(k)] = root(e[0][0])
        res = []
        for _ in xs:
            pick = {}; res.append([pick.setdefault(root(k), r.choice(xs))[k] for k in range(len(xs[0]))])
        return res
    prog = {n: program(T, S[n].id, mixed(n), I[n], O[n], kernels.calls()) for n in names}
    out, ok, log = {}, {}, {}
    while True:
        todo = []
        for n in names:
            new, full = dict(I[n].r), True
            for k in I[n].need:
                c = [(x[1], x[1]) if x[0] == 'c' else out[gid[x[1]]][x[2]] for x in {a[k][:3] for g, a in st if gid[g] == n} if x[0] == 'c' or gid.get(x[1]) in out]
                if not c: full = False; break
                lo, hi = min(x[0] for x in c), max(x[1] for x in c)
                if k in new and new[k][0] <= lo and hi <= new[k][1]: continue
                if k in new: lo, hi = min(lo, new[k][0]), max(hi, new[k][1])
                new[k] = (down(lo), up(hi))
            if full and (n not in ok or new != I[n].r): I[n].r = new; todo.append(n)
        if not todo: break
        n = todo[0]
        while True:
            ks, use = kernels.specs()
            r = stagex(fn, ks + [spec(m, m, I[m], O[m], *prog[m], use=use) for m in names], d, [n]); print(r[:2500], flush=True)
            w = [l.split() for l in r.splitlines() if l.startswith('RANGES')]
            if not w or not kernels.more(int(w[0][1]), [pnum(x) for x in w[0][2:]]): break
        if 'PROVED (' not in r or 'NOT PROVED' in r: sys.exit(1)
        ok[n] = True; out[n] = outranges('%s/%s.spec' % (d, n))
    return I, O
