"""Places of words in contracts, specifications as text, and those of the multiplications in split form. Not trusted."""
import re
class Seg:
    pass
def load(con, split):
    segs, cur = {}, None
    for l in open(con):
        w = l.split()
        if not w: continue
        if w[0] == 'contract': cur = segs[w[1]] = Seg(); cur.name = w[1]
        elif w[0] in ('pre', 'post'): setattr(cur, w[0], dict(x.split('=') for x in w[1:]))
    for l in open(split):
        if l[0] == '#': continue
        n, i, g, si, so = l.split(); s = segs[n]; s.id = int(g)
        def pos(f):
            o, k = [], 0
            for c in f[1:]: o.append((k, c != '0')); k += 1 + (c != '0')
            return o
        s.si, s.so = pos(si), pos(so)
    return segs
def cell(s, reg, off):
    b, o = s.pre[reg].split('+'); o = (int(o) + off) % 2**64
    return '%s:%d' % (b, o // 8), o % 8
def find(s, side, place, half=None):
    v = (s.pre if side == 'in' else s.post).get(place)
    if v is None or not v.startswith(side): return None
    t = (s.si if side == 'in' else s.so); k = int(v[len(side):])
    if k >= len(t): return None
    k, sp = t[k]
    if half is None:
        assert not sp, (s.name, place, 'is split'); return k
    assert sp, (s.name, place, 'is whole'); return k + half
def word(s, side, reg, off): p, r = cell(s, reg, off); assert r == 0; return find(s, side, p)
def dword(s, side, reg, off): p, r = cell(s, reg, off); assert r % 4 == 0; return find(s, side, p, r // 4)
def ws(l): assert None not in l, l; return ' '.join('i%d' % k for k in l)

import subprocess, os
P = 2**521 - 1
N = 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
G = (0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,
     0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650)
def multiple(k):
    """[k]G, 0 < k < N"""
    r = None
    for b in bin(k)[2:]:
        for q in ([r] if r else []) + ([G] if b == '1' else []):
            if r is None: r = q; continue
            s = (3 * r[0]**2 - 3) * pow(2 * r[1], -1, P) if r == q else (q[1] - r[1]) * pow(q[0] - r[0], -1, P)
            x = (s * s - r[0] - q[0]) % P; r = x, (s * (r[0] - x) - r[1]) % P
    return r
class Side:
    def __init__(s): s.r, s.sums, s.elems = {}, [], []
    def rng(s, idx, lo, hi):
        for i in idx: assert i is not None; s.r[i] = (lo, hi)
    def tie(s, *t, c=0): s.sums.append((list(t), c, c))
    def text(s, t):
        fe = lambda e: ''.join(' %d*%s' % (i, num(w)) for i, w in e)
        return ''.join('%s range %s %s : %d\n' % (t, num(a), num(b), i) for i, (a, b) in s.r.items()) + \
            ''.join('%s sum %s %s :%s\n' % (t, num(a), num(b), fe(e)) for e, a, b in s.sums) + ''.join('%s elem%s\n' % (t, fe(e)) for e in s.elems)
def num(x): return ('-' if x < 0 else '') + hex(abs(x))
def spec(name, fn, i, o, lines=None, outs=None, use=()):
    return 'spec %s %s p521\n' % (name, fn) + ('use %s\n' % ' '.join(use) if use else '') + i.text('in') + o.text('out') + \
        (''.join('line %s\n' % l for l in lines) + 'outs %s\n' % ' '.join(map(str, outs)) if lines is not None else '') + 'end\n'
def pnum(s):
    neg = s.startswith('-'); s = s.lstrip('-'); v = 2**int(s[2:]) if s.startswith('2^') else int(s, 0); return -v if neg else v
def outranges(path):
    return {int(w[5]): (pnum(w[2]), pnum(w[3])) for w in map(str.split, open(path)) if w[:2] == ['out', 'range']}
def stagex(fn, specs, d, names=()):
    os.makedirs(d, exist_ok=True); open(d + '/all.specs', 'w').write(''.join(specs)); open(d + '/none', 'w').write('')
    r = subprocess.run(['stagex', fn, d + '/all.specs', d + '/none', d] + list(names), capture_output=True, text=True)
    return r.stdout + r.stderr
wplace = lambda i: 48 if i == 8 else 64 + 32 * (i % 2) + 8 * (i // 2)
pplace = lambda i: -128 + 4 * (i + 8) if i % 2 == 0 else -64 + 4 * (i + 7)
bplace = lambda i, h: 40 + 4 * h if i == 8 else ((-96, -32), (-124, -60))[h][i % 2] + 8 * (i // 2)
def split_kernels(S, mul, sqr, muls, sqrs):
    """specifications of the multiplications in split form; muls: (name, bounds of a's nine words, of b's), sqrs: (name, lower, upper bounds)"""
    def out(s, sq, cross):
        r = lambda n: [find(s, 'out', 'v%d.%d' % (n, j)) for j in range(4)]
        W = [116 * j for j in range(4)] + [116 * j + 58 for j in range(4)] + [116 * j + 116 for j in range(4)] + \
            [116 * j + 29 + sq for j in range(4)] + [116 * j + 87 + sq for j in range(4)] + [464, 528]
        o = Side(); o.elems = [list(zip(r(0) + r(1) + r(3) + r(4) + r(5) + [find(s, 'out', 'rax'), find(s, 'out', 'rcx')], [2**w % P for w in W]))]
        for c in range(8):
            t = [[(1 + (i + j > 8)) * x for x in cross(i, j)] for i in range(9) for j in range(9) if (i + j) % 9 == c]
            o.rng([r(4 + c % 2)[c // 2]], sum(x[0] for x in t), sum(x[1] for x in t))
        return o
    res, L = [], 2**29 - 1
    for name, A, B in muls:
        s, i = S[mul], Side()
        a, b = ([word(s, 'in', r, wplace(k)) for k in range(9)] for r in ('rsi', 'rbx'))
        p = lambda k, h: dword(s, 'in', 'rsi', pplace(k) + 4 * h)
        q = lambda k, h: dword(s, 'in', 'rbx', bplace(k, h))
        for k in range(9):
            i.rng([a[k]], 0, A[k]); i.rng([b[k]], 0, B[k]); i.rng([q(k, 0)], 0, L); i.rng([q(k, 1)], 0, B[k] >> 29)
            i.tie((b[k], 1), (q(k, 0), -1), (q(k, 1), -2**29))
            if k < 8: i.rng([p(k, 0)], 0, L); i.rng([p(k, 1)], 0, A[k] >> 29); i.tie((a[k], 1), (p(k, 0), -1), (p(k, 1), -2**29))
            if k: i.rng([p(k - 9, 0)], 0, 2 * L); i.rng([p(k - 9, 1)], 0, 2 * (A[k] >> 29))
            if 0 < k < 8:
                for h in (0, 1): i.tie((p(k - 9, h), 1), (p(k, h), -2))
        i.tie((a[8], 2), (p(-1, 0), -1), (p(-1, 1), -2**29))
        i.elems = [[(w[k], 2**(58 * k)) for k in range(9)] for w in (a, b)]
        res.append(spec(name, mul, i, out(s, 0, lambda i, j: (0, L * (A[i] >> 29) + L * (B[j] >> 29))), ['* v0 v1'], [2]))
    for name, lo, hi in sqrs:
        s, i = S[sqr], Side()
        a = [word(s, 'in', 'rsi', 64 if k == 8 else -128 + 8 * k) for k in range(9)]
        e = lambda k, h: dword(s, 'in', 'rsi', 8 * k - 8 + 4 * h)          # 1..8
        d = lambda k, h: dword(s, 'in', 'rsi', 8 * k - 32 + 4 * h)         # -4..3
        for k in range(9):
            i.rng([a[k]], lo[k], hi[k]); R = ((0, L), (lo[k] >> 29, hi[k] >> 29))
            for h in (0, 1):
                if k: i.rng([e(k, h)], *R[h])
                if k < 4: i.rng([d(k, h)], *R[h])
                if 0 < k < 4: i.tie((d(k, h), 1), (e(k, h), -1))
                if k > 4: i.rng([d(k - 9, h)], 2 * R[h][0] - (R[h][0] < 0), 2 * R[h][1]); i.tie((d(k - 9, h), 1), (e(k, h), -2))
            f = e if k else d
            i.tie((a[k], 1), (f(k, 0), -1), (f(k, 1), -2**29))
        i.elems = [[(a[k], 2**(58 * k)) for k in range(9)]]
        res.append(spec(name, sqr, i, out(s, 1, lambda i, j: (L * min(lo[j] >> 29, 0), L * (hi[j] >> 29))), ['sq v0'], [1]))
    return res
