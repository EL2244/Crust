"""The forms of operands in the routine, for the tools of Cores/P521Avx2/tools. Not trusted."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(HERE + '/../../../Cores/P521Avx2/tools')
import ladder, lib
from ladder import *
L29 = 2**29 - 1
EIGHTH = [2**(58 * k - 3) if k else 2**518 for k in range(9)]      # weights of words times eight
b8place = lambda i: 40 if i == 8 else -128 + 64 * (i % 2) + 8 * (i // 2)
blow = lambda i: 36 if i == 8 else b8place(i) + 32
s8place = lambda i: 8 if i == 8 else 32 + 8 * i + 32 * (i > 3)
top = lambda v: v - 2**64 if v >> 63 else v
up = lambda v: v if ladder.up(v) - v < 64 else ladder.up(v)      # the constants of negated closings leave no room above 2^58 - 2


class Side(lib.Side):
    def __init__(s): super().__init__(); s.dvds = []
    def text(s, t): return super().text(t) + ''.join('%s dvd %d : v%d\n' % (t, d, i) for i, d in s.dvds)


def split_kernels(S, mul, sqr, muls, sqrs):
    """as in lib.py; the bounds are those of the words, of which the kernels take eight times"""
    def out(s, sq, cross):
        r = lambda n: [find(s, 'out', 'v%d.%d' % (n, j)) for j in range(4)]
        W = [116 * j for j in range(4)] + [116 * j + 58 for j in range(4)] + [116 * j + 116 for j in range(4)] + \
            [116 * j + 29 + sq for j in range(4)] + [116 * j + 87 + sq for j in range(4)] + [458, 522]
        o = Side(); o.elems = [list(zip(r(0) + r(1) + r(3) + r(4) + r(5) + [find(s, 'out', 'rax'), find(s, 'out', 'rcx')], [2**w % P for w in W]))]
        for c in range(8):
            t = [[(1 + (i + j > 8)) * x for x in cross(i, j)] for i in range(9) for j in range(9) if (i + j) % 9 == c]
            o.rng([r(4 + c % 2)[c // 2]], sum(x[0] for x in t), sum(x[1] for x in t))
        o.dvds.append((find(s, 'out', 'rax'), 64))
        return o
    res = []
    for name, A, B in muls:
        s, i = S[mul], Side()
        a = [word(s, 'in', 'rsi', wplace(k)) for k in range(9)]
        p = lambda k, h: dword(s, 'in', 'rsi', pplace(k) + 4 * h)
        b, q = lambda k, h: dword(s, 'in', 'rbx', b8place(k) + 4 * h), lambda k: dword(s, 'in', 'rbx', blow(k))
        for k in range(9):
            i.rng([a[k]], 0, 8 * A[k]); i.rng([q(k)], 0, L29); i.rng([b(k, 0)], 0, 8 * L29); i.rng([b(k, 1)], 0, B[k] >> 29)
            i.tie((b(k, 0), 1), (q(k), -8))
            if k < 8: i.rng([p(k, 0)], 0, L29); i.rng([p(k, 1)], 0, A[k] >> 29); i.tie((a[k], 1), (p(k, 0), -8), (p(k, 1), -2**32))
            if k: i.rng([p(k - 9, 0)], 0, 2 * L29); i.rng([p(k - 9, 1)], 0, 2 * (A[k] >> 29))
            if 0 < k < 8:
                for h in (0, 1): i.tie((p(k - 9, h), 1), (p(k, h), -2))
        i.tie((a[8], 1), (p(-1, 0), -4), (p(-1, 1), -2**31)); i.dvds += [(p(-1, 0), 2), (p(-1, 1), 2)]
        i.elems = [list(zip(a, EIGHTH)), [x for k in range(9) for x in ((q(k), 2**(58 * k)), (b(k, 1), 2**(58 * k + 29)))]]
        res.append(spec(name, mul, i, out(s, 0, lambda i, j: (0, L29 * (A[i] >> 29) + L29 * (B[j] >> 29))), ['* v0 v1'], [2]))
    for name, lo, hi in sqrs:
        s, i = S[sqr], Side()
        a = [word(s, 'in', 'rsi', s8place(k)) for k in range(9)]
        e = lambda k, h: dword(s, 'in', 'rsi', 8 * k - 64 + 4 * h)          # -4..8
        for k in range(9):
            i.rng([a[k]], 8 * lo[k], 8 * hi[k]); R = ((0, L29), (lo[k] >> 29, hi[k] >> 29))
            for h in (0, 1):
                i.rng([e(k, h)], *R[h])
                if k > 4: i.rng([e(k - 9, h)], 2 * R[h][0], 2 * R[h][1]); i.tie((e(k - 9, h), 1), (e(k, h), -2))
            i.tie((a[k], 1), (e(k, 0), -8), (e(k, 1), -2**32))
        i.elems = [list(zip(a, EIGHTH))]
        res.append(spec(name, sqr, i, out(s, 1, lambda i, j: (L29 * min(lo[j] >> 29, 0), L29 * (hi[j] >> 29))), ['sq v0'], [1]))
    return res


def flags(con, name):
    """which inputs of a product are taken by unsigned halves, of a square by signed ones: all but the words times eight of the first factor"""
    seg = open(con).read().split('contract %s ' % name)[1]
    pre = dict(x.split('=') for x in seg.split('\n pre ')[1].split('\n')[0].split())
    b, o = pre['rsi'].split('+')
    whole = {'%s:%d' % (b, (int(o) + (wplace if 'mul' in name else s8place)(k)) // 8) for k in range(9)}
    by = {int(v[2:]): k for k, v in pre.items() if v.startswith('in')}
    return ','.join('%d*1' % ((1 + ('mul' in name)) * (by[i] not in whole)) for i in range(int(seg.split(' args ')[1].split()[0])))


SLOTS = dict(W=320, C=576, Z=832, Y0=1088, H0=1344, NU=1600, Y1=1856, H1=2112, T=2368, S=2624, U=2880, E=3136)
WORDS = dict(M=(3232, 1152), TY=(3328,), R=(3424,), N=(3520,), J=(3616, 1664), Q=(3712,), V=(3808,))      # and another place of word 8
W58 = [2**(58 * k) for k in range(9)]


def elements(s, side, xs):
    """name, words with weights, and for each limb a function that reads it off a sample; xs: samples of this side"""
    def at(f, o):
        try: return f(s, side, 'rdi', o)
        except AssertionError: return None
    w, d, res = lambda o: at(word, o), lambda o: at(dword, o), []
    plain, eighth = lambda i: lambda x: sg(x[i]), lambda i: lambda x: top(x[i]) // 8
    for n, a in SLOTS.items():
        l = [w(a + wplace(k)) for k in range(9)]
        if None not in l:
            if all(x[i] % 8 == 0 for x in xs for i in l): res.append((n + 'p', list(zip(l, EIGHTH)), list(map(eighth, l))))
            else: res.append((n + 'w', list(zip(l, W58)), list(map(plain, l))))
            continue
        l = [w(a + s8place(k)) for k in range(9)]
        if None not in l: res.append((n + 's', list(zip(l, EIGHTH)), list(map(eighth, l))))
        elif None not in l[:8] and w(a + 64) is not None:
            res.append((n + 'n', list(zip(l[:8], EIGHTH)) + [(w(a + 64), W58[8])], list(map(eighth, l[:8])) + [plain(w(a + 64))]))
        lo, l8, hi = ([d(a + f(k)) for k in range(9)] for f in (blow, b8place, lambda k: b8place(k) + 4))
        if None not in hi + l8:
            res.append((n + 'b', [x for k in range(9) for x in ((l8[k], EIGHTH[k]), (hi[k], W58[k] << 29))],
                        [(lambda a, b: lambda x: x[a] // 8 + (x[b] << 29))(a, b) for a, b in zip(l8, hi)]))
    for n, (a, *other) in WORDS.items():
        l = [w(a + wplace(k)) for k in range(8)] + [next((i for o in [a + 48] + other if (i := w(o)) is not None), None)]
        if None not in l: res.append((n, list(zip(l, W58)), list(map(plain, l))))
    return res


def ties(xs, limbs):
    """relations among the words that hold a limb, its halves or multiples of them; and divisors"""
    by, res, dvd = {}, [], []
    for i in range(len(xs[0])): by.setdefault(tuple(top(x[i]) for x in xs), []).append(i)
    for v in dict.fromkeys(tuple(f(x) for x in xs) for f in limbs):
        if len(set(v)) < 2: continue
        lo, hi = tuple(t & L29 for t in v), tuple(t >> 29 for t in v)
        g = lambda t, c: by.get(tuple(c * x for x in t), [])
        if g(lo, 1) and g(hi, 1): a, b, k = g(lo, 1)[0], g(hi, 1)[0], 1
        elif g(lo, 2) and g(hi, 2): a, b, k = g(lo, 2)[0], g(hi, 2)[0], 2; dvd += [(a, 2), (b, 2)]
        elif g(lo, 8) and g(hi, 1): a, b, k = g(lo, 8)[0], g(hi, 1)[0], 0; dvd += [(a, 8)]
        else:
            one = g(v, 1) + g(v, 8)
            res += [[(x, 1), (one[0], -c if g(v, 1) else -1)] for c in (1, 8) for x in g(v, c) if x != one[0]]
            dvd += [(one[0], 8)] * (not g(v, 1))
            continue
        if k == 0: assert not g(v, 1) + g(v, 8); continue
        res += [[(x, 1), (a, -8 // k), (b, -2**32 // k)] for x in g(v, 8)]
        res += [[(x, k), (a, -1), (b, -2**29)] for x in g(v, 1)]
        res += [[(x, 1), (y, -c // k)] for t, y in ((lo, a), (hi, b)) for c in (1, 2, 8) if c >= k for x in g(t, c) if x != y]
    return res, dvd


class Kernels:
    """variants of the multiplications, made as the calls need them; pairs: names of a multiplication and a squaring"""
    def __init__(s, S, pairs, fn, d):
        s.S, s.pairs, s.fn, s.d, s.have = S, pairs, fn, d, {n: [] for p in pairs for n in p}
        t = [2**58 + 2**40 - 1] * 8 + [2**58 - 1]
        for m, q in pairs: assert s.add(m, t, t) and s.add(q, [0] * 9, t) and s.add(q, [-2**58 - 2**29] * 5 + [-2**58] * 4, t)
    def start_tapes(s):
        for n in s.tapes:
            s.have[n] = [(n + '_x', [(0, 8 * 2**58)] * 8 + [(0, 2**57)] + [(0, 8 * 2**57)] * 8 + [(0, 2**56)])]
            r = stagex(s.fn, s.specs()[0], s.d, [n + '_x']); print(n + '_x', r[:1200], flush=True)

    tapes = ()
    def tape(s, name, fn=None, rs=None):
        """a difference of two operands of squares (words times eight, word 8 plain) as the tape of the square isqr"""
        i, o = Side(), Side()
        for b in (0, 9):
            i.rng(range(b, b + 8), 0, 8 * (2**58 + 2**39)); i.rng([b + 8], 0, 2**58 + 2**39); i.elems.append(list(zip(range(b, b + 9), EIGHTH[:8] + [W58[8]])))
            for k in range(9):
                if rs: i.rng([b + k], *rs[b + k])
            i.dvds += [(k, 8) for k in range(b, b + 8)]
        d = lambda k, h: (i.r[k][h] - i.r[9 + k][1 - h]) // (8 if k < 8 else 1)
        t = split_kernels(s.S, s.pairs[-1][0], s.pairs[-1][1], [], [(name, [d(k, 0) for k in range(9)], [d(k, 1) for k in range(9)])])[0]
        side = ''.join(l + '\n' for l in t.splitlines() if l.startswith('out '))
        return spec(name, fn or name, i, o, ['sq - v0 v1'], [2]).replace('end\n', side + 'end\n')
    def known(s, t):
        """a specification with the ranges of its results that an earlier proof found"""
        name = t.split()[1]; done = '%s/%s.spec' % (s.d, name)
        if not os.path.exists(done): return t
        have = {l.split()[-1] for l in t.splitlines() if l.startswith('out range')}
        more = ''.join(l for l in open(done) if l.startswith('out range') and l.split()[-1] not in have)
        return t.replace('end\n', more + 'end\n')
    def specs(s):
        return [s.known(t) for m, q in s.pairs for t in split_kernels(s.S, m, q, s.have[m], s.have[q])] + [s.tape(x, n, rs) for n in s.tapes for x, rs in s.have.get(n, [])], \
            [x[0] for p in s.pairs for n in p for x in s.have[n]] + [x for n in s.tapes for x, rs in s.have.get(n, [])]
    def calls(s):
        res = {}
        for m, q in s.pairs:
            for t, (g, text, sq) in zip(split_kernels(s.S, m, q, s.have[m][:1], s.have[q][:1]), ((m, lambda a: ['* v%d v%d' % tuple(a)], 0), (q, lambda a: ['sq v%d' % a[0]], 1))):
                el = lambda side: [[tuple(map(pnum, x.split('*'))) for x in l.split()[2:]] for l in t.splitlines() if l.startswith(side + ' elem')]
                u = lambda k, sq=sq: (lambda v: v) if not sq or k < 4 or k == 20 else (lambda v: v - 2**64 if v >> 62 == 3 else v)
                res[s.S[g].id] = (el('in'), [[(j, w, u(k)) for k, (j, w) in enumerate(e)] for e in el('out')], text)
        for n in s.tapes:
            t = s.tape(n + '_0', n, [(0, 2**61)] * 18)
            el = lambda side: [[tuple(map(pnum, x.split('*'))) for x in l.split()[2:]] for l in t.splitlines() if l.startswith(side + ' elem')]
            u = lambda k: (lambda v: v) if k < 4 or k == 20 else (lambda v: v - 2**64 if v >> 62 == 3 else v)
            res[s.ids[n]] = (el('in'), [[(j, w, u(k)) for k, (j, w) in enumerate(e)] for e in el('out')], lambda a: ['sq - v%d v%d' % tuple(a)])
        return res
    def add(s, n, a, b):
        if (a, b) in [y[1:] for y in s.have[n]]: return False
        x = ('%s%d' % (n, len(s.have[n])), a, b); s.have[n].append(x)
        r = stagex(s.fn, s.specs()[0], s.d, [x[0]]); print(x[0], [[hex(v) for v in t] for t in x[1:]], r[:1500], flush=True)
        return 'NOT PROVED' not in r and 'PROVED (' in r
    def more(s, g, r):
        tn = next((n for n in s.tapes if s.ids[n] == g), None)
        if tn:
            rs = [(ladder.down(a), ladder.up(b)) for a, b in zip(r[::2], r[1::2])]
            if rs in [x[1] for x in s.have.setdefault(tn, [])]: return False
            x = ('%s_%d' % (tn, len(s.have[tn])), rs); s.have[tn].append(x)
            out = stagex(s.fn, s.specs()[0], s.d, [x[0]]); print(x[0], out[:1500], flush=True)
            return 'NOT PROVED' not in out and 'PROVED (' in out
        up = lambda v: (v >> 54 << 54) + 2**40 - 1 if v % 2**54 < 2**40 else v | 2**54 - 1
        even = lambda l: [max(l[k % 2:8:2]) for k in range(8)] + l[8:]
        n = next(n for n in s.have if s.S[n].id == g)
        hi = even([up(v // 8) for v in r[1:18:2]])
        if any(n == m for m, q in s.pairs): return s.add(n, hi, even([up((v << 29) + L29) for v in r[21::4]]))
        return s.add(n, [min(v // 8, 0) >> 29 << 29 for v in r[::2]], hi)


def program(T, g, xs, i, o, calls):
    """as in ladder.py, with the signs of this file"""
    f = T[g]; nodes = [f.nodes(x, T) for x in xs]
    at = lambda a, v: a[1] if a[0] == 'c' else v[a[1]]
    val = lambda e, get: sum(w * (sg if w in W58 else top)(get(k)) for k, w in e) % P
    cols, names, lines = [[1] * len(xs)] + [[val(e, x.__getitem__) for x in xs] for e in i.elems], [None] + list(range(len(i.elems))), []
    def lin(rhs):
        t = [(names[k], c - P if 2 * c > P else c) for k, c in linsolve(cols, rhs).items()]
        t = [num(c) if v is None else 'v%d' % v if c == 1 else '* %s v%d' % (num(c), v) for v, c in t] or ['0']
        lines.append(''.join('+ %s ' % x for x in t[:-1]) + t[-1])
        return len(i.elems) + len(lines) - 1
    for k, s in enumerate(f.body):
        if s[0] != 'app': continue
        ei, eo, text = calls[s[1]]
        a = [lin([sum(w * top(at(s[2][j], v)) for j, w in e) % P for v in nodes]) for e in ei]
        for e, t in zip(eo, text(a)):
            lines.append(t); names.append(len(i.elems) + len(lines) - 1)
            cols.append([sum(w * u(v[f.first[k] + j]) for j, w, u in e) % P for v in nodes])
    return lines, [lin([val(e, lambda j: at(f.outs[j], v)) for v in nodes]) for e in o.elems]


TIED = set()      # results that go to no segment, but to a product
def solve(fn, S, T, top_, rec, names, extra, more, samples, kernels, d, live=None):
    """as in ladder.py; live: the results that count, by function"""
    gid = {S[n].id: n for n in names}
    st = [(g, a) for g, a in sites(T, top_, set()) if g in gid]
    I, O = {}, {n: Side() for n in names}
    for n in names:
        s, i = S[n], Side(); I[n] = i
        xs, ys = [x for x, y in rec[s.id]], [y for x, y in rec[s.id]]
        el = elements(s, 'in', xs) + [('y', list(zip(l, W58)), [(lambda k: lambda x: sg(x[k]))(k) for k in l]) for l in more(n, 'in')]
        i.names, i.elems = [e[0] for e in el], [e[1] for e in el]
        t, i.dvds = ties(xs[len(xs) // 3:][:40], [f for e in el for f in e[2]])
        for e in t: i.tie(*e); assert all(sum(top(x[k]) * w for k, w in e) == 0 for x in xs), (n, e)
        i.need = sorted({k for e in i.elems + t for k, w in e})
        for idx, wt, lo, hi in extra(n): i.elems.append(list(zip(idx, wt))); i.rng(idx, lo, hi); i.names.append('x')
        eo = [e for e in elements(s, 'out', ys) if not live or all(k in live[s.id] for k, w in e[1])]
        O[n].names, O[n].elems = [e[0] for e in eo], [e[1] for e in eo]
        t, dv = ties(ys, [f for e in eo if (n, e[0]) in TIED for f in e[2]])
        for e in t: O[n].tie(*e)
        O[n].dvds += dv
        for l in more(n, 'out'):
            if list(zip(l, W58)) not in O[n].elems: O[n].elems.append(list(zip(l, W58))); O[n].names.append('y')
        print(n, 'in', i.names, len(i.sums), 'ties', len(i.dvds), 'divisors; out', O[n].names, flush=True)
    done = set()
    for g, a in st:
        for e, c, _ in I[gid[g]].sums:
            src = [a[k] for k, w in e]
            if all(src) and any(x[0] == 'c' for x in src): continue
            assert all(x and x[0] == 'o' and x[3] == src[0][3] for x in src), (gid[g], e, src)
            t = (src[0][1], tuple((x[2], w) for x, (k, w) in zip(src, e)))
            if t not in done and t[0] in gid: done.add(t); O[gid[t[0]]].tie(*t[1])
        for e in I[gid[g]].elems:
            src = [a[k] for k, w in e]
            if all(x and x[0] == 'o' and x[3] == src[0][3] for x in src) and src[0][1] in gid:
                t = [(x[2], w) for x, (k, w) in zip(src, e)]
                if t not in O[gid[src[0][1]]].elems: O[gid[src[0][1]]].elems.append(t)
        for k, v in I[gid[g]].dvds:
            if a[k][0] == 'o' and (a[k][2], v) not in O[gid[a[k][1]]].dvds: O[gid[a[k][1]]].dvds.append((a[k][2], v))
    for g, a in st:
        for x in (a[k] for k in I[gid[g]].need):
            if x and x[0] == 'o' and x[1] in gid and all(x[2] != k for e in O[gid[x[1]]].elems + [t[0] for t in O[gid[x[1]]].sums] for k, w in e): (v,) = {y[x[2]] for _, y in rec[x[1]]}; O[gid[x[1]]].rng([x[2]], v, v)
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
    out, ok = {}, {}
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
            opts = ''.join('opt %s\n' % o for o in os.environ.get('ZOPT', '').split(',') if o)
            texts = ks + [spec(m, m, I[m], O[m], *prog[m], use=use).replace('end\n', opts + 'end\n') for m in names]
            open(d + '/seg.specs', 'w').write(''.join(texts))
            r = stagex(fn, texts, d, [n]); print(r[:2500], flush=True)
            w = [l.split() for l in r.splitlines() if l.startswith('RANGES')]
            if not w or not kernels.more(int(w[0][1]), [pnum(x) for x in w[0][2:]]): break
        if 'PROVED (' not in r or 'NOT PROVED' in r: sys.exit(1)
        ok[n] = True; out[n] = outranges('%s/%s.spec' % (d, n))


if __name__ == '__main__': print(flags(*sys.argv[1:]))
