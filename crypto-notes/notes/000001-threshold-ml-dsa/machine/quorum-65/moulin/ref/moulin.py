"""Threshold ML-DSA-65 (Moulin on a quorum, with disputes) on bytes: a reference written from SPEC.md. Not constant time."""
import copy, functools, hashlib, itertools, math, os, random, struct, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
import mldsa
import kem as mlkem
from num import *

# degrees of E and Eq, rows of the conversion, bytes of view tags, heads and echo tags, values of a key, first kind byte, base of f in heads, first byte of a claim
DP, DQ, ROWS, VT, HD, ET, NK, KIND, HB, ST = 12, 32, 86, 64, 64, 32, 10, 56, 192, 5

# ---------------------------------------------------------------- notation (SPEC 1)
le = lambda n, x: int(x).to_bytes(n, 'little')
num = lambda b: int.from_bytes(b, 'little')
pt = lambda j: j % 128 + 1
pts = lambda G: tuple(pt(j) for j in G)
Z0 = np.zeros(0, I64)
arr = lambda a: np.asarray(a, dtype=I64).reshape(-1)
cat = lambda *a: np.concatenate([arr(x) for x in a]) if a else Z0
def vec(p=Z0, q=Z0): return (arr(p), arr(q))
NONE = vec()
size = lambda v: (len(v[0]), len(v[1]))
body = lambda v: encP(v[0]) + encQ(v[1])
encV = lambda v: le(4, len(v[0])) + le(4, len(v[1])) + body(v)
def encE(e):
    js = [j for j in sorted(e) if size(e[j]) != (0, 0)]
    return le(2, len(js)) + b''.join(bytes([j]) + encV(e[j]) for j in js)
def encW(w):
    if w is None: return b'\0'
    if isinstance(w, bytes): return b'\1' + w
    return bytes([w[0]]) + le(4, len(w[1])) + (encQ if w[0] == 2 else encP)(w[1])
def encT(t): return le(2, len(t)) + b''.join(bytes([j]) + t[j] for j in sorted(t))
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
def xors(l): return functools.reduce(xor, l, bytes(VT))
same = lambda a, b: size(a) == size(b) and (a[0] == b[0]).all() and (a[1] == b[1]).all()
cen = mldsa.centred
ceil = lambda a, b: -(-a // b)
H = lambda x: hashlib.shake_256(x).digest(64)

class Bad(Exception): "A string that has not the form asked for."
class Fail(Exception): "A failed test."
def need(ok):
    if not ok: raise Fail()

class Reader:
    def __init__(s, b): s.b, s.o = b, 0
    def take(s, n):
        if s.o + n > len(s.b): raise Bad()
        s.o += n
        return s.b[s.o - n:s.o]
    def body(s, n):
        p, q = decP(s.take(lenP(n[0])), n[0]), decQ(s.take(3 * n[1]), n[1])
        if p is None or q is None: raise Bad()
        return (p, q)
    def V(s, n):
        if s.take(8) != le(4, n[0]) + le(4, n[1]): raise Bad()
        return s.body(n)
    def E(s, sizes):
        js = [j for j in sorted(sizes) if sizes[j] != (0, 0)]
        if s.take(2) != le(2, len(js)): raise Bad()
        out = {}
        for j in js:
            if s.take(1)[0] != j: raise Bad()
            out[j] = s.V(sizes[j])
        return out
    def W(s, w):
        if s.take(1)[0] != w[0]: raise Bad()
        if w[0] == 0: return None
        if w[0] == 1: return s.take(64)
        if s.take(4) != le(4, w[1]): raise Bad()
        return (w[0], s.body((0, w[1]))[1] if w[0] == 2 else s.body((w[1], 0))[0])
    def T(s, js):
        if s.take(2) != le(2, len(js)): raise Bad()
        out = {}
        for j in sorted(js):
            if s.take(1)[0] != j: raise Bad()
            out[j] = s.take(ET)
        return out
    def end(s):
        if s.o != len(s.b): raise Bad()

def C(label, key, rest, n=64, first=0):
    """n bytes of the stream, from block first on."""
    out = []
    for b in range(first, first + ceil(n, 4096)):
        h = mldsa._C0.copy()
        h.update(bytes([label]) + le(2, b) + key); h.update(rest)
        out.append(h.digest(min(4096, n - 4096 * (b - first))))
    return b''.join(out)

def values(label, key, rest, n, m, first=0):
    """n values of the stream from value first on; first must start a block."""
    per = 16 if m else 8
    assert first % (64 * per) == 0
    return digits(np.frombuffer(C(label, key, rest, 64 * ceil(n, per), first // (64 * per)), dtype='<u8'), n, Q if m else P, per)

def draws(label, key, rest, count, n, first=0):
    """Draw first + k, k < count, of coefficient < n."""
    return np.array([gauss(C(label, key, rest, 4096 * ceil(n, 256), 11 * k))[:n] for k in range(first, first + count)])

AK = [0, 1, 6]
while len(AK) < 22: AK.append(7 * AK[-1] - AK[-2])
def chain(n0, a, g): return (np.array(AK[1:n0 + 1] + [a], dtype=I64)[:, None] * g[:n0 + 1]).sum(axis=0)

@functools.lru_cache(None)
def dither_rule(al, G, f):
    sq = math.ceil(al * 4405800960 * P * P / (Fraction(17424, 100) * G * (f + 1)))
    n0 = max(n for n in range(21) if sq >= sum(a * a for a in AK[1:n + 1]))
    rest = sq - sum(a * a for a in AK[1:n0 + 1])
    sh = max(0, ceil(rest.bit_length(), 2) - 10)
    a = 1
    while (a << sh) ** 2 < rest: a += 1
    return n0, a << sh

def dither(seed, rid, salt, i, c, f):
    (n1, a1), (n2, a2) = dither_rule(Fraction(9, 2), 4, f), dither_rule(Fraction(1, 4), 18, f)
    g = draws(79, seed, rid + salt + bytes([i, c]), max(n1, n2) + 1, 2816)
    return cat(chain(n1, a1, g[:, :1280]), chain(n2, a2, g[:, 1280:]))

def fit(e, G, d, lo=0, hi=None, m=0, at=(0,)):
    """Fit(G, d) on positions lo .. hi of the part mod P (m = 0) or q; the values at the points asked, or the coefficients."""
    p = Q if m else P
    a = np.array([e.get(j, NONE)[m][lo:hi] for j in G], dtype=I64).reshape(len(G), -1)
    x = pts(G)
    if len(G) > d + 1: need((mat(lagm(x[:d + 1], x[d + 1:], p), a[:d + 1], p) == a[d + 1:]).all())
    o = mat(coefm(x[:d + 1], p) if at is None else lagm(x[:d + 1], at, p), a[:d + 1], p)
    return o[0] if at == (0,) else o

def symbols(v, j, f):
    out = []
    for m, p in ((0, P), (1, Q)):
        a = np.zeros(ceil(len(v[m]), f + 1) * (f + 1), I64)
        a[:len(v[m])] = v[m]
        out.append(mat(powers(pt(j), f + 1, p), a.reshape(-1, f + 1).T, p)[0])
    return tuple(out)

def unsymbols(e, G, f, n, m, count):
    return fit(e, G, f, 0, count, m, None).T.reshape(-1)[:n]

def abar(rho, v): return cat(*[mldsa.img(rho, x) for x in arr(v).reshape(-1, 2816)])
def folds(M): return 972, ceil(M, 972)
NAMES = dict(dealt=0, gate=1, locked=2, coin=3, rows=4, omega=5, Tz=6, T=7, stored=8, load=9, loaded=10, sign=11, w=12, wListed=13, acc=14, held=15)


# ---------------------------------------------------------------- tasks and the form of each round (SPEC 2 to 9)
class Form:
    """Sizes (mod P, mod q) of all parts of the messages of a round and of its replies."""
    def __init__(s, G):
        s.G, s.last, s.sum, s.entry, s.tell, s.give, s.seeds = list(G), [], {}, {}, {}, {}, {}
        s.kind, s.name, s.src, s.to, s.word, s.plain, s.kept, s.gS, s.gW, s.deg = None, None, [], [], (0,), {}, {}, {}, {}, 0
        s.list = s.G
    def put(s, kind, name, src, to, n=(0, 0)):
        s.kind, s.src, s.to = kind, list(src), list(to)
        s.name = bytes([NAMES[name]]) if isinstance(name, str) else name
        s.entry = {j: n(j) if callable(n) else n for j in src}
        return s
    def nsum(s): return next(iter(s.sum.values())) if s.sum else (0, 0)
    def tags_to(s, i): return [j for j in s.to if j != i] if i in s.src and s.kind != 'list' else []
    def tags_from(s, j): return [i for i in s.src if i != j] if j in s.to and s.kind != 'list' else []
    def shown(s): return {} if s.kind == 'spread' else s.entry
    def syms(s, j):
        return {i: tuple(ceil(n, s.deg + 1) for n in s.entry[i]) for i in s.tags_from(j)} if s.kind == 'spread' else {}
    def read_CV(s, r, j):
        R = dict(sum=r.V(s.nsum()), e=r.E(s.shown()), word=r.W(s.word))
        o = r.o
        R.update(plain=r.E({i: n for (i, k), n in s.plain.items() if k == j}), kept=r.E({i: n for (i, k), n in s.kept.items() if k == j}),
                 sym=r.E(s.syms(j)), gS=r.V((s.gS.get(j, 0), 0))[0], gW=r.V(s.gW.get(j, (0, 0))), tags=r.T(s.tags_from(j)))
        R['C'], R['V'] = r.b[R.get('o', 0):o], r.b[o:r.o]
        return R
    def read_text(s, r, i):
        t = {k: r.body(getattr(s, k).get(i, (0, 0))) for k in ('sum', 'entry', 'tell', 'give')}
        t['plain'], t['kept'] = {}, {}
        for j in s.list:
            t['plain'][j], t['kept'][j] = r.body(s.plain.get((i, j), (0, 0))), r.body(s.kept.get((i, j), (0, 0)))
        t['tags'] = {j: r.take(ET) for j in s.tags_to(i)}
        return t

class Task:
    """kind: 1 key generation, 2 batch, 3 resharing (bytes 56, 57, 58 in the task). T is the threshold, nt the number of kits."""
    def __init__(s, kind, K, kappa, w, S, old, new=None, name=None, rho=None, t=None, keys=None):
        s.kind, s.K, s.kappa, s.w, s.S, s.name, s.rho, s.t = kind, K, kappa, w, list(S), name, rho, t
        s.d, s.T, s.f, s.N, s.bb = s.head = old
        s.d2, s.T2, s.f2, s.N2, _ = s.head2 = new or old
        s.packed = kappa > 0
        s.new = [128 + j for j in range(s.N2)] if kind == 3 else []
        s.places = s.S + s.new
        s.W = s.S[:w] if s.packed else s.S
        s.D = s.S if kind == 3 else s.W[:2 * s.f + 1]
        s.bytes = (bytes([KIND - 1 + kind, K, kappa, w]) + le(8, s.d) + le(8, s.d2) + bytes([len(S)]) + bytes(S)
                   + (b'\0' if name is None else b'\1' + name) + (b'\0' if rho is None else b'\1' + rho + encQ(t))
                   + (b'' if kind == 2 else H(b'\xff' + head(new or old) + b''.join(keys))))
        s.wd = len(s.D) - s.f
        s.nt = 80
        s.X, s.quorum = 24 * NK, max(s.T, 2 * s.f + 1, ceil(w + s.bb, 2))     # quorum is the t of SPEC 2
        if kind == 1: s.engine(18728, 9186, 3155 + ROWS, 2816 + ROWS, 40925, 15, 28)
        elif kind == 3: s.cplain, s.ckept, s.rounds = (32, 64), (2960, 1312), 7
        else: s.packed_sizes()
    def engine(s, nsrc, nmask, nP, nq, M, k, rounds):
        s.nsrc, s.nmask, s.nP, s.nq, s.M, s.k, s.rounds = nsrc, nmask, nP, nq, M, k, rounds
        s.M1, s.M2 = 972, 329
        s.segs = (28092, 1), (2816, 0), (325, 11), (325, 5), (1472, 1), (64, 2), (1, 127), (1380, 1), (165, 0), (4380, 1), (1, 74), (1, 72)
        s.cplain, s.ckept = (nsrc + nmask + DP * (4 + 2 * s.M1 + 2 * s.M2), DQ), (nP + DP, nq + DQ)
    def partners(s, i): return [j for j in (s.places if i in s.D or s.packed else s.D) if j != i]
    def keyplaces(s, i):
        if s.kind == 2: return []
        return [j for j in (s.places if s.kind == 1 or i >= 128 else s.new) if j != i]
    def side(s, which):
        """The list in which dealers are seeded, the receivers and the degree of the deal plain (0) or kept (1)."""
        if which == 0: return s.D, s.D, s.f
        return (s.new, s.new, s.f2) if s.kind == 3 else (s.D, s.S, s.f)
    def seeded(s, i, which):
        a, _, deg = s.side(which)
        x = s.D.index(i)
        return [a[(x + k) % len(a)] for k in range(1, deg + 2)]
    def nd(s, which): return tuple(ceil(n, s.wd) for n in (s.cplain, s.ckept)[which])
    @functools.lru_cache(None)
    def form(s, r):
        F = Form(s.places)
        F.deg = s.f
        S, D, K = s.S, s.D, s.K
        summ = lambda n, G=D: F.sum.update({i: (n, 0) for i in G})
        if s.packed: return s.packed_form(r, F)
        if r == 2:
            for which, d in ((0, F.plain), (1, F.kept)):
                for i in D:
                    for j in s.side(which)[1]:
                        if j != i and j not in s.seeded(i, which): d[i, j] = s.nd(which)
        elif r == 3:
            F.put('echo', 'dealt', s.places, s.places)
            if s.kind != 3: summ(s.nsrc)
        elif s.kind == 3:
            if r == 4: F.sum = {i: s.ckept for i in S}
            if r == 5: F.put('echo', 'coin', S, s.places, (16, 32))
            if r == 6: F.put('echo', 'rows', s.places, s.new, (16, 32)); F.last = S
            if r == 7: F.put('echo', 'stored', s.new, s.new); F.G = s.new
        elif r <= s.k + 1:
            summ({4: 9364, 5: 4938, 6: 801, 7: 368, 8: 184, 9: 92, 10: 92, 11: 73, 12: 2336, 13: 1168, 14: 584, 15: 292, 16: 2}[r])
        elif r <= s.k + 8:
            n = r - s.k
            if n in (2, 4, 6): F.put('list', None, D, S, (DP, DQ if n == 2 else 0))
            if n == 3: summ(DP * (2 * s.M1 - 2))
            if n == 5: summ(2 * DP * s.M2)
            if n == 7: F.put('echo', 'gate', S, S, lambda j: (5 * DP if j in D else DP, DQ))
            if n == 8: F.put('echo', 'locked', S, S)
        elif s.kind == 1:
            if r == 24: F.sum = {i: (2816 + ROWS, 2816 + ROWS) for i in S}
            if r == 25: F.put('echo', 'omega', S, S, (12, 0))
            if r == 26: F.put('spread', 'Tz', S, S, (0, 1536))
            if r == 27: F.put('echo', 'T', S, S, (2 + ROWS, ceil(1536, s.f + 1) + ROWS))
            if r == 28: F.put('echo', 'stored', S, S)
        return F
    def load_form(s, n, F):
        if n == 0: F.put('spread', 'load', s.W, s.W, (2816, 1536 * s.K))
        else: F.put('echo', 'loaded', s.W, s.W, (ceil(2816, s.f + 1), ceil(1536 * s.K, s.f + 1)))
    def phase_form(s, n, name):
        """An echo of n values mod P among W."""
        F = Form(s.W)
        F.deg = s.f
        return F.put('echo', name, s.W, s.W, (n, 0))

def audit_draw(T, rid, salt):
    """The audited pairs (rising), the rest, and the rows of bits."""
    left, n, o, got = list(range(T.Kc)), 4096, 0, []
    b = C(69, b'', rid + salt, 1026 * T.Ka + 40 * 352 * T.Ka)
    for _ in range(T.Ka):
        for _ in range(1026):
            x = b[o] & ((1 << len(left).bit_length()) - 1); o += 1
            if x < len(left): break
        else: raise Fail()
        got.append(left.pop(x))
    rows = np.unpackbits(np.frombuffer(b[o:o + 40 * 352 * T.Ka], np.uint8), bitorder='little').reshape(40, -1).astype(I64)
    return sorted(got), left, rows


# ---------------------------------------------------------------- circuits on shares (SPEC 4, 6)
INV2 = (P + 1) // 2
def segments(bits, pis, bound):
    out = []
    for d in reversed(range(len(pis))):
        v = (bound >> (2 * d)) & 3
        fn = lambda g: (g[0] + (g[1] - g[0]) * int(bits[2 * d]) + (g[2] - g[0]) * int(bits[2 * d + 1]) + (g[0] - g[1] - g[2] + g[3]) * int(pis[d])) % P
        out.append((fn([int(x < v) for x in range(4)]), fn([int(x == v) for x in range(4)])))
    return out

def less_products(cmps):
    out = []
    for c in cmps:
        for j in range(len(c) // 2):
            out.append((c[2 * j][1], c[2 * j + 1][0]))
            if 2 * j + 2 != len(c): out.append((c[2 * j][1], c[2 * j + 1][1]))
    return out

def less_done(cmps, res):
    it, out = iter(int(v) for v in res), []
    for c in cmps:
        d = [((c[2 * j][0] + next(it)) % P, next(it) if 2 * j + 2 != len(c) else None) for j in range(len(c) // 2)]
        out.append(d + c[-1:] if len(c) % 2 else d)
    return out

def digit_products(bits): return [(bits[2 * d + 1], bits[2 * d]) for d in range(len(bits) // 2)]
number = lambda bits: sum(int(b) << k for k, b in enumerate(bits)) % P
subs = lambda A: [X for X in range(1, A + 1) if X & ~A == 0]
def join_pairs(A, B): return [(X, Y) for X in subs(A) for Y in subs(B)]
from coin import Coins
A1, R1 = (-1648, 1470, 228, -382), (-273, 360, 297, 400)
A2, R2 = (1392, 1940, -1852, 1094, -818, -1104, 1722, 104, 986), (177, -966, -64, 250, 833, -243, 441, -597, 279)
CORE1 = (0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821, 275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877)
CORE2 = (0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477)
def hmix(core, h):
    n = h * len(core)
    return np.array([[P - 1 if ((core[u // h] >> (v // h)) + bin(u % h & v % h).count('1')) & 1 else 1 for v in range(n)] for u in range(n)], dtype=I64)
H1, H2 = hmix(CORE1, 8), hmix(CORE2, 16)
U1 = np.array([11 * (u // 5) + u % 5 for u in range(160)])
U2 = np.array([11 * (u // 6) + 5 + u % 6 for u in range(192)])
quarter = lambda w: [x * pow(4, -1, P) % P for x in w] + [0] * (9 - len(w))

def rel(x=Z0, y=Z0, per=1, lin=None, mask=None, n=None):
    """A block of relations with per products each; mask is None, 'W', 'O' or a vector."""
    x, y = arr(x), arr(y)
    n = n if n is not None else len(x) // per if lin is None else len(arr(lin))
    return dict(x=x, y=y, idx=np.arange(len(x)) // per, lin=np.zeros(n, I64) if lin is None else arr(lin), mask=mask, n=n)
def prods(l, mask='W'): return rel([a for a, _ in l], [b for _, b in l], mask=mask)

def slot_products(x, sh, g=None):
    """For each vector of x and k < 648 the products (g_i slot_k(x_i), slot_{-k}(sh_i))."""
    b = slots(sh)[:, NEG].T
    a = slots(x).reshape(-1, b.shape[1], 648)
    if g is not None: a = mul(a, g[None, :, None])
    a = a.transpose(0, 2, 1)
    return a, np.broadcast_to(b, a.shape)

class Fold:
    """The folds on columns (SPEC.md, section 4): segments (n, pr) after bf relations; tail = (x, y), elements in column M2 - 1."""
    def __init__(s, gp, segs, bf, num, x, y, M1, M2, tail=None):
        s.M1, s.M2, xs, ys, ex, o = M1, M2, [], [], [], 0
        def grid(v, n, pr):
            a = np.zeros(ceil(n, M1) * M1 * pr, I64)
            a[:n * pr] = v
            return a.reshape(-1, M1, pr).transpose(1, 0, 2).reshape(M1, -1)
        for n, pr in segs:
            if pr:
                assert (num[o:o + n * pr] == bf + 1 + np.arange(n * pr) // pr).all()
                xs.append(grid(x[o:o + n * pr], n, pr)); ys.append(grid(y[o:o + n * pr], n, pr)); ex.append(np.repeat(bf + M1 * np.arange(ceil(n, M1)) + 1, pr))
            o, bf = o + n * pr, bf + n
        s.x, s.y, s.w, s.end = np.concatenate(xs, axis=1), np.concatenate(ys, axis=1), gp[cat(*ex)], bf
        s.wide, s.tail = len(s.w), np.zeros((2, M1, 1, DP), I64)
        assert o == len(x) == len(y) and s.wide <= M2 - (tail is not None)
        if tail is not None: s.tail[0, :len(tail[0]), 0], s.tail[1, :len(tail[1]), 0] = tail
    def groups(s): return [np.arange(o, min(o + 128, s.wide)) for o in range(0, s.wide, 128)]
    def h1(s):
        ev, od = rowdot(*s.tail), rowdot(odd_points(s.tail[0]), odd_points(s.tail[1]))
        for c in s.groups():
            x, y = np.ascontiguousarray(s.x[:, c]), np.ascontiguousarray(s.y[:, c])
            ev, od = (ev + mat(mul(x, y), s.w[c])) % P, (od + mat(mul(odd_points(x), odd_points(y)), s.w[c])) % P
        return np.concatenate([ev[1:], od[:-1]])
    def at(s, w):
        X, Y = np.zeros((2, s.M2, DP), I64)
        X[:s.wide], Y[:s.wide] = emul(mat(s.x.T, w), s.w), mat(s.y.T, w)
        X[-1], Y[-1] = (X[-1] + edot(w, s.tail[0])[0]) % P, (Y[-1] + edot(w, s.tail[1])[0]) % P
        return X, Y
    def h2(s, g1, x0, y0):
        X, Y = s.at(elag(zetas(s.M1)[0::2], g1))
        s.X2, s.Y2 = np.concatenate([x0[None], X]), np.concatenate([y0[None], Y])
        s.x = s.y = s.w = s.tail = None
        both, xs = np.concatenate([s.X2, s.Y2], axis=1), tuple(range(s.M2 + 1))
        v = np.concatenate([both] + [mat(lagm.__wrapped__(xs, tuple(range(o, min(o + 512, 2 * s.M2 + 1)))), both) for o in range(s.M2 + 1, 2 * s.M2 + 1, 512)])
        h = emul(v[:, :DP], v[:, DP:])
        return np.concatenate([h[:1], h[2:]])
    def ends(s, g2):
        w = elag(range(s.M2 + 1), g2)
        return edot(w, s.X2[:, None])[0], edot(w, s.Y2[:, None])[0]

zetas = lambda M1: [int(v) for v in powers(EPS, 2 * M1)]
def fold_z1(z, h, g1, M1, g):
    Hs = np.zeros((2 * M1 - 1, DP), I64)
    Hs[2::2], Hs[1::2] = h[:M1 - 1], h[M1 - 1:]
    Hs[0] = (z - vsum(emul(h[:M1 - 1], epows(g, M1)[1:M1]))) % P
    return edot(elag(zetas(M1)[:-1], g1), Hs[:, None])[0]
def fold_z2(z1, h, g2, M2):
    Hs = np.concatenate([h[:1], ((z1 - vsum(h[1:M2])) % P)[None], h[1:]])
    return edot(elag(range(2 * M2 + 1), g2), Hs[:, None])[0]
def g2_ok(g2, M2): return bool(g2[1:].any()) or not 1 <= g2[0] <= M2


# ---------------------------------------------------------------- a process (SPEC 2, 3)
ENTRY = ['make', 'keygen', 'batch', 'leave', 'join', 'first', 'step', 'begin', 'phase', 'close', 'handed', 'free', 'assist', 'hear']
EMPTY = (b'', b'')
def read_head(r):
    d, (T, f, N, b) = num(r.take(8)), r.take(4)
    f -= HB
    n0 = max(T, 2 * f + 1)
    if not (1 <= f < T and n0 <= N <= 128 and f < b <= n0): raise Bad()
    return (d, T, f, N, b)
def read_committee(r):
    h = read_head(r)
    return h, [r.take(1184) for _ in range(h[3])]
def head(h): return le(8, h[0]) + bytes([h[1], HB + h[2], h[3], h[4]])
def read_file(r):
    name, pk, t, h, i = r.take(64), r.take(1952), r.body((0, 1536))[1], read_head(r), r.take(1)[0]
    if i >= h[3]: raise Bad()
    return dict(name=name, pk=pk, t=t, head=h, i=i)
rising = lambda l: all(x < y for x, y in zip(l, l[1:]))
@functools.lru_cache(1)
def batch_task(K, kappa, w, S, old, name, rho, t): return Task(2, K, kappa, w, S, old, None, name, rho, np.frombuffer(t, I64))
lohi = lambda i, j: bytes(sorted((i, j)))

class Proc:
    def __init__(s): s.r, s.dead, s.ready, s.phases, s.stored, s.th, s.ths, s.verdict = 0, True, False, {}, None, None, [], None
    time, last, store = 0, 0, [np.zeros(1, np.uint8), np.zeros(1, np.uint8)]      # for drivers that ask a backend for them
    def copy(s): return copy.deepcopy(s)

    def start(s, entry, inp=b'', msg=b'', priv=b'', coins=b''):
        if entry == 'hear': return hear(inp, msg, priv)
        if entry == 'make':
            if len(coins) != 128: return EMPTY
            ek, dk = mlkem.keygen(coins[:32], coins[32:64])
            return ek, dk[:1152] + coins[32:64] + coins[64:]
        try: return s.open(entry, inp, msg, priv, coins), b''
        except (Bad, Fail): return EMPTY

    def open(s, entry, inp, msg, priv, coins):
        m, p, a = Reader(msg), Reader(priv), Reader(inp)
        s.ek, secret = m.take(1184), p.take(1248)
        need(len(coins) == 72)
        s.dk, hedge, s.k, eks = secret[:1152] + s.ek + mlkem.H(s.ek) + secret[1152:1184], secret[1184:], {}, {}
        if entry == 'keygen':
            s.i = m.take(1)[0]
            h, ks = read_committee(m)
            need(s.i < h[3])
            T, eks = Task(1, 0, 0, 0, range(h[3]), h, keys=ks), dict(enumerate(ks))
        else:
            name, (K, kappa, w, n) = a.take(64), a.take(4)
            S = list(a.take(n))
            if entry != 'batch': pk, t = a.take(1952), a.body((0, 1536))[1]; need((K, kappa, w) == (0, 0, 0))
            if entry == 'join':
                i = m.take(1)[0]
                (new, ks), (old, ko) = read_committee(m), read_committee(m)
                need(i < new[3] and pk == mldsa.pk_encode(pk[:32], t))
                s.i, s.pk = 128 + i, pk
                eks = dict(enumerate(ko))
            else:
                F = read_file(m)
                s.i, old, s.pk = F['i'], F['head'], F['pk']
                s.share = p.body((2944, 1280))
                s.k = {j: p.take(64) for j in range(128)}
                need(name == F['name'] and s.i in S)
                if entry == 'leave':
                    new, ks = read_committee(m)
                    need(pk == F['pk'] and (t == F['t']).all())
                t = F['t']
            need(rising(S) and n >= old[1] and n > 2 * old[2] and S[-1] < old[3])
            if entry == 'batch':
                need(K == 32 and kappa >= 1 and 2 * (old[2] + kappa - 1) + 1 <= n and max(old[1], 2 * old[2] + 1) <= w <= n)
                T = batch_task(K, kappa, w, tuple(S), old, name, s.pk[:32], t.tobytes())
            else:
                need(old[0] < new[0])
                eks.update({128 + j: k for j, k in enumerate(ks)})
                T = Task(3, 0, 0, 0, S, old, new, name, s.pk[:32], t, ks)
        for r in (m, p, a): r.end()
        s.T, s.rho, s.t, i = T, T.rho, T.t, s.i
        kp = T.keyplaces(i)
        need(all(mlkem.check_ek(eks[j]) and any(eks[j][:-32]) for j in kp))
        per = coins[64:]
        s.dr = C(86, hedge, bytes([(KIND, KIND + 3, KIND + 2)[T.kind - 1], i >= 128]) + per + coins[:64])
        s.nonce, s.sv = C(87, s.dr, per + s.ek), C(88, s.dr, per + s.ek)
        enc = {j: mlkem.encaps(eks[j], C(89, s.sv, bytes([i, j]) + eks[j] + T.bytes, 32)) for j in kp}
        s.K, s.ct = {j: e[0] for j, e in enc.items()}, {j: e[1] for j, e in enc.items()}
        s.r, s.dead = 1, False
        return s.nonce + b''.join(s.ct[j] for j in kp)

    def call(s, entry, inp=b'', msg=b''):
        if s.dead: return EMPTY
        try: return getattr(s, 'do_' + entry)(inp, msg)
        except Bad: return EMPTY
        except Fail: return s.end()
    def end(s, out=b'', sec=b''):
        s.dead = True
        return out, sec

    def do_first(s, inp, msg):
        if s.r != 1: return EMPTY
        T, i = s.T, s.i
        kp, n = T.keyplaces(i), len(T.places)
        need(len(inp) == 128 * n + 1088 * len(kp))
        nonces, cts, lst = inp[:64 * n], inp[64 * n:len(inp) - 64 * n], inp[len(inp) - 64 * n:]
        x = T.places.index(i)
        need(lst[64 * x:64 * x + 64] == C(84, b'', cts) and nonces[64 * x:64 * x + 64] == s.nonce)
        s.rid = C(64, b'', T.bytes + nonces)
        s.th = C(65, b'', s.rid + nonces + lst)
        cx = b'\0' + le(64, T.d) if T.kind == 1 else b'\1' + C(68, b'', T.bytes)
        for n, j in enumerate(kp):
            ct = cts[1088 * n:1088 * n + 1088]
            both = cx + (s.ct[j] + ct if i < j else ct + s.ct[j])
            s.k[j] = xor(C(72, s.K[j], bytes([i, j]) + both), C(72, mlkem.decaps(s.dk, ct), bytes([j, i]) + both))
        s.rk = {j: C(73, s.k[j], s.rid + lohi(i, j)) for j in T.partners(i)}
        s.dealer = i in T.D
        s.L = tuple(int(lagm(pts(T.D), (0,), p)[0][T.D.index(i)]) if s.dealer else 0 for p in (P, Q))
        s.seeds = [C(90, s.sv, s.th + bytes([i, c])) for c in range(T.Kc)] if T.kind == 2 and s.dealer else []
        s.r, s.out = 2, (s.packed_deal() if T.packed else s.deal())
        m = s.text(T.form(2), s.out, s.th)
        if T.kind == 2:
            m += b''.join(C(78, x, s.nonce + bytes([i, c]), 192) for c, x in enumerate(s.seeds))
            m += b''.join(C(77, s.rk[j], s.rid + lohi(i, j), 192) for j in sorted(s.rk))
        return m, b''

    def etag(s, F, th, a, b, v): return C(74, s.k[a if b == s.i else b], th + bytes([a, b]) + F.name + encV(v), ET)
    def text(s, F, o, th):
        g = lambda k: o.get(k, NONE)
        for k in ('sum', 'entry', 'tell', 'give'): assert size(g(k)) == getattr(F, k).get(s.i, (0, 0)), (k, s.r, size(g(k)))
        t = b''.join(body(g(k)) for k in ('sum', 'entry', 'tell', 'give'))
        t += b''.join(body(o.get('plain', {}).get(j, NONE)) + body(o.get('kept', {}).get(j, NONE)) for j in F.list)
        on = lambda j: symbols(g('entry'), j, F.deg) if F.kind == 'spread' else g('entry')
        return t + b''.join(s.etag(F, th, s.i, j, on(j)) for j in F.tags_to(s.i))
    def expected(s, G, th, w): return {j: C(81, s.k[j], th + bytes([j, s.i, w]), VT) for j in G if j != s.i}
    def seal(s, G, th, w, last, inside):
        a = s.expected(G, th, w)
        m = b''.join(C(81, s.k[j], th + bytes([s.i, j, w]), VT) for j in a)
        if last: m += b''.join(C(83, a[j], th + bytes([j, s.i])) for j in a)
        inside = bytes(VT) + inside
        return m + xor(inside, C(82, xors(a.values()), th + bytes([s.i, w]), len(inside)))

    def false_tag(s, F, th, R, own):
        """Own, then the least sender with a false tag, or None."""
        if F.kind in ('list', 'echo') and s.i in F.src: need(same(R['e'].get(s.i, NONE), own))
        for j in F.tags_from(s.i):
            if R['tags'][j] != s.etag(F, th, j, s.i, R['sym'][j] if F.kind == 'spread' else R['e'].get(j, NONE)): return j
        if F.kind == 'spread' and s.i in F.to: R['sym'][s.i] = symbols(own, s.i, F.deg)

    def do_step(s, inp, msg):
        if s.r < 2 or s.ready: return EMPTY
        T, i, r = s.T, s.i, s.r
        F, rd = T.form(r), Reader(inp)
        R = F.read_CV(rd, i)
        sm, lst = rd.take(VT if r > 2 else 0), rd.take(64 * len(F.list))
        rd.end()
        if r == 3 and T.kind != 3 and not T.packed:
            R['roots'] = R['sum'][0]
            if (R['roots'] == 0).any() or (R['roots'] > P // 2).any(): raise Bad()
            R['sum'] = vec(mul(R['roots'], R['roots']))
            R['C'] = encV(R['sum']) + R['C'][8 + lenP(T.nsrc):]
        x = F.list.index(i)
        need(lst[64 * x:64 * x + 64] == C(85, b'', bytes([len(sm)]) + sm + R['V']))
        if r > 2: need(sm == xors(s.expected(F.G, s.th, 0).values()))
        if r == 3 and T.kind == 2: s.audited, s.live, s.rows = audit_draw(T, s.rid, R['word'])
        j = s.false_tag(F, s.th, R, s.out.get('entry', NONE))
        if j is not None: return s.end(bytes([j]) if T.kind == 2 else b'')
        s.R = R
        getattr(s, 'take_' + s.mode())(r, R, F)
        s.th = C(66, b'', s.th + R['C'] + b'\1' + lst)
        s.ths.append(s.th)
        if r == T.rounds:
            if T.kind == 2: return s.become_ready()
            s.stored = (5, s.pk)
            return s.end(s.file[0][:64])
        s.r, s.file = r + 1, EMPTY
        F = T.form(s.r)
        s.out = getattr(s, 'emit_' + s.mode())(s.r)
        m = s.seal(F.G, s.th, 0, i in F.last, b''.join(s.out.get('seeds', [])) + s.text(F, s.out, s.th))
        if i in F.last: s.dead = True
        return s.file[0] + m, s.file[1]
    def mode(s): return 'packed' if s.T.packed else ('keygen', 'plain', 'reshare')[s.T.kind - 1]

    def do_close(s, inp, msg):
        if s.T.kind != 2 or inp or not 2 <= s.r < (18 if s.T.packed else 17): return EMPTY
        return s.end(s.seal(s.T.places, s.rid, 1, True, b''.join(s.seeds) + b''.join(s.rk[j] for j in sorted(s.rk))))
    def do_handed(s, inp, msg):
        if s.T.kind != 2 or s.r < 3 or s.ready: return EMPTY
        a = s.expected(s.T.form(s.r).G, s.th, 0)
        if len(inp) != VT * len(a): return EMPTY
        return s.end(next((bytes([j]) for n, j in enumerate(a) if inp[VT * n:VT * n + VT] != a[j]), b''))

    def write(s, h, share):
        x = s.i % 128
        off = s.i - x
        keys = b''.join(s.k[off + j] if j < h[3] and j != x else bytes(64) for j in range(128))
        s.share = share
        s.file = (s.th + s.pk + encQ(s.t) + head(h) + bytes([x]), body(share) + keys)

    # ------------------------------------------------------------ streams, deals and the engine (SPEC 4)
    def stream(s, lab, a, b, n, m): return values(76, s.rk[a if b == s.i else b], bytes([lab, a, b, m]), n, m)
    def pad(s, G, lab, n, m):
        """lab None: late pad."""
        out = np.zeros(n, I64)
        for j in G:
            if j == s.i: continue
            v = values(75, s.k[j], s.rid + lohi(s.i, j) + bytes([m]), n, m) if lab is None else s.stream(lab, *lohi(s.i, j), n, m)
            out = (out + v if j > s.i else out - v) % (Q if m else P)
        return out
    def spread_rows(s, rows, wd, cnt, p, G):
        """Value wd u + h is the sum over i in G of pt_i^h rows[i][u]."""
        return mat(np.array([powers(pt(i), wd, p) for i in G]).T, rows, p).T.reshape(-1)[:cnt]

    def deal(s):
        T, i, o = s.T, s.i, dict(plain={}, kept={})
        s.own = {}
        if not s.dealer: return o
        for which, d in ((0, o['plain']), (1, o['kept'])):
            sd, rc = T.seeded(i, which), T.side(which)[1]
            to = [j for j in rc if j != i and j not in sd]
            both = []
            for m, p in ((0, P), (1, Q)):
                nd = T.nd(which)[m]
                v = mat(lagm(pts(sd), pts(to) + (pt(i), 0), p), np.array([s.stream(2 * 0 + which, i, j, nd, m) for j in sd]), p)
                s.own[which, m], s.own[which, m, 0] = v[-2], v[-1]
                both.append([(v[n] + s.stream(2 + which, i, j, nd, m)) % p for n, j in enumerate(to)])
            d.update({j: (both[0][n], both[1][n]) for n, j in enumerate(to)})
        return o
    def dealt(s, R):
        T, j, got = s.T, s.i, []
        for which, cnt in ((0, T.cplain), (1, T.ckept)):
            two = []
            for m, p in ((0, P), (1, Q)):
                nd = T.nd(which)[m]
                if j not in T.side(which)[1]: two.append(np.zeros(cnt[m], I64)); continue
                rows = [s.own[which, m] if i == j else s.stream(which, i, j, nd, m) if j in T.seeded(i, which)
                        else (R[('plain', 'kept')[which]][i][m] - s.stream(2 + which, i, j, nd, m)) % p for i in T.D]
                two.append(s.spread_rows(np.array(rows), T.wd, cnt[m], p, T.D))
            got.append(tuple(two))
        s.plain, s.kept = got
        if T.kind != 3:
            s.wptr, s.nrel, s.logx, s.logy, s.lognum, s.logz = T.nsrc, 0, [], [], [], []
            s.el = s.plain[0][T.nsrc + T.nmask:].reshape(-1, DP)

    def show(s, r, *blocks):
        x, y, idx, lin, mask, n = [], [], [], [], [], 0
        for b in blocks:
            k = b['mask']
            if k is None: k = np.zeros(b['n'], I64)
            elif isinstance(k, str) and k == 'W': k = s.plain[0][s.wptr:s.wptr + b['n']]; s.wptr += b['n']
            elif isinstance(k, str): k = s.kept[0][s.optr:s.optr + b['n']]; s.optr += b['n']
            x.append(b['x']); y.append(b['y']); idx.append(b['idx'] + n); lin.append(b['lin']); mask.append(k); n += b['n']
        s.pend = x, y, idx, lin, mask = cat(*x), cat(*y), cat(*idx), cat(*lin), cat(*mask)
        if not s.dealer: return {}
        return s.shown(r, (segsum(mul(x, y), idx, n, P) + lin - mask) % P)
    def shown(s, r, v): return dict(sum=vec((mul(arr(v), s.L[0]) + s.pad(s.T.D, 4 + r, arr(v).size, 0)) % P))
    def opened(s, R):
        x, y, idx, lin, mask = s.pend
        o = R['sum'][0]
        if s.dealer: s.logx.append(x); s.logy.append(y); s.lognum.append(idx + s.nrel + 1); s.logz.append((o - lin + mask) % P)
        s.nrel += len(o)
        s.pend = None
        return (o + mask) % P
    def take_sources(s, R):
        s.opened(R)
        s.sign = mul(s.plain[0][:s.T.nsrc], vinv(R['roots'], P))
        s.bit = mul((s.sign + 1) % P, INV2)

    def emit_check(s, n, r):
        T, el = s.T, s.el
        M1, M2 = T.M1, T.M2
        if n == 8: return {}
        if n == 7:
            p = [comb(s.g, s.kept[0][-DP:], s.kept[0][:-DP])]
            if s.dealer:
                s.x2, s.y2 = s.fold.ends(s.g2)
                p += [s.x2, s.y2, s.z2, comb(s.g, el[-1], s.plain[0][:-DP])]
            return dict(entry=vec(cat(*p), comb(s.gq, s.kept[1][-DQ:], s.kept[1][:-DQ], Q)))
        if not s.dealer: return {}
        if n in (2, 4, 6): return dict(entry=vec(el[n // 2 - 1], s.plain[1] if n == 2 else Z0))
        if n == 3:
            s.x, s.y, s.num, s.zl = cat(*s.logx), cat(*s.logy), cat(*s.lognum), cat(*s.logz)
            assert len(s.x) == T.M and s.wptr == T.nsrc + T.nmask
            s.logx = s.logy = s.lognum = s.logz = None
            s.z = comb(s.g, 0, s.zl)
            s.fold = Fold(epows(s.g, s.nrel), T.segs, 0, s.num, s.x, s.y, M1, M2)
            return s.shown(r, (s.fold.h1() - el[3:2 * M1 + 1]) % P)
        return s.shown(r, (s.fold.h2(s.g1, el[2 * M1 + 1], el[2 * M1 + 2]) - el[2 * M1 + 3:-1]) % P)
    def take_check(s, n, R):
        T, el, e = s.T, s.el, R['e']
        if n == 2: s.g, s.gq = fit(e, T.D, T.f), fit(e, T.D, T.f, m=1)
        if n == 3: s.h1 = (el[3:2 * T.M1 + 1] + R['sum'][0].reshape(-1, DP)) % P
        if n == 4:
            s.g1 = fit(e, T.D, T.f)
            if s.dealer: s.z1 = fold_z1(s.z, s.h1, s.g1, T.M1, s.g)
        if n == 5: s.h2 = (el[2 * T.M1 + 3:-1] + R['sum'][0].reshape(-1, DP)) % P
        if n == 6:
            s.g2 = fit(e, T.D, T.f)
            need(g2_ok(s.g2, T.M2))
            if s.dealer: s.z2 = fold_z2(s.z1, s.h2, s.g2, T.M2)
        if n == 7:
            fit(e, T.S, T.f, 0, DP); fit(e, T.S, T.f, m=1)
            v = fit(e, T.D, T.f, DP, 5 * DP)
            need((emul(v[:DP], v[DP:2 * DP]) == v[2 * DP:3 * DP]).all())

    # ------------------------------------------------------------ key generation (SPEC 5)
    def emit_keygen(s, r):
        T, kp, kq = s.T, s.kept[0], s.kept[1]
        if 17 <= r <= 23: return s.emit_check(r - 15, r)
        less = lambda: prods(less_products(s.cmps))
        if r == 3:
            s.optr = ROWS + 12
            return s.show(r, rel(s.plain[0][:T.nsrc], s.plain[0][:T.nsrc]))
        if r == 4:
            s.cand = [[int(v) for v in row] for row in s.bit[15600:].reshape(92, 34)]
            return s.show(r, rel(s.bit[1:15600:2], s.bit[0:15600:2]), prods([p for c in s.cand for p in digit_products(c)]))
        if r == 5:
            tr = ((s.bit[0:15600:2] - s.bit[1:15600:2]) % P)[s.good[:5632]]
            lin = (3 * tr[0::2] + tr[1::2]) % P
            x, y = slot_products(lin, lin, arr([2] * 5 + [9] * 6))
            x1, y1 = slot_products(lin[:1280], lin[:1280])
            return s.show(r, rel(lin=lin, mask='O'), rel(x[0, :325], y[0, :325], 11, mask='O'), rel(x1[0, :325], y1[0, :325], 5, mask='W'), less())
        if r == 6:
            g = cat(*[[s.Gamma[m], s.Gamma[128 - m]] for m in range(1, 64)], [s.Gamma[64], 0])
            return s.show(r, rel(g, g, 2, mask='W'), rel(s.G1[1:], s.G1[1:], 127, mask='W'), less())
        if r in (7, 8, 9) or 12 <= r <= 15: return s.show(r, less())
        if r == 10: return s.show(r, rel(lin=[c[0][0] for c in s.cmps]))
        if r == 11:
            x = [int(v) for v in s.xm]
            val = [int(s.Gamma[0])] + x + [sum(x[a:a + 15]) for a in range(0, 64, 15)] + [sum(x), int(s.G1[0]), int(s.y1)]
            return s.show(r, rel(lin=[(v + number(s.cand[c])) % P for v, c in zip(val, s.chosen)]))
        if r == 16:
            c, bl = s.cmps, []
            for ns in (range(37), range(37, 73)):
                x = [v for n in ns for v in (c[2 * n][0][1], -c[2 * n + 1][0][1] % P)]
                y = [c[k][1][0] for n in ns for k in (2 * n, 2 * n + 1)]
                lin = sum(c[2 * n][0][0] - c[2 * n + 1][0][0] + (s.o[n] < s.CAP[n]) for n in ns) - (len(ns) - 1)
                bl.append(rel(x, y, len(x), [lin % P], 'O'))
            return s.show(r, *bl)
        if r == 24:
            s.wk = C(90, s.sv, s.th + bytes([s.i, 0]))
            s.wide = cat(chain(9, 9437184, draws(80, s.wk, b'', 10, 2816)), chain(9, 9437184, draws(80, s.wk, b'', 10, ROWS, 10)))
            return dict(sum=vec((mul(cat(s.s, kp[:ROWS]), s.L[0]) - s.wide + s.pad(T.S, None, 2816 + ROWS, 0)) % P,
                                (s.wide - mul(kq[:2816 + ROWS], s.L[1], Q) + s.pad(T.S, None, 2816 + ROWS, 1)) % Q))
        if r == 25: return dict(entry=vec(kp[ROWS:ROWS + 12]))
        if r == 26:
            s.sq = (kq[:2816] + cen(s.d[0][:2816], P) + s.d[1][:2816]) % Q
            return dict(entry=vec(q=abar(s.rho, kq[:2816])))
        if r == 27:
            return dict(entry=vec(cat(s.bits2, (s.Vm @ s.s + kp[:ROWS]) % P), cat(s.echo, (s.Vm @ kq[:2816] + kq[2816:2816 + ROWS]) % Q)))
        s.write(T.head, vec(cat(s.s, s.Gamma), s.sq[:1280]))
        return {}
    CAP = [114679] + [1045557020] * 70 + [9204, 11500000]

    def take_keygen(s, r, R, F):
        T = s.T
        if r == 2: return s.dealt(R)
        if r == 3: return s.take_sources(R)
        if 17 <= r <= 23: return s.take_check(r - 15, R)
        if r <= 16: v = s.opened(R)
        if r == 4:
            need((v[:7800] <= 1).all() and (v[:7800] == 0).sum() >= 5632)
            s.good, s.pi = np.flatnonzero(v[:7800] == 0), v[7800:].reshape(92, 17)
            s.cmps = [segments(s.cand[c], s.pi[c], P) for c in range(92)]
        if r == 5:
            both = lambda a: unslots(a[np.minimum(np.arange(648), 648 - np.arange(648))])[0][:128]
            s.s, s.Gamma, s.G1 = v[:2816], both(v[2816:3141]), both(v[3141:3466])
        if r == 6: s.xm, s.y1 = v[:64], v[64]
        if 5 <= r <= 9 or 12 <= r <= 15: s.cmps = less_done(s.cmps, v[{5: 3466, 6: 65}.get(r, 0):])
        if r == 10:
            need((v <= 1).all() and v.sum() >= 73)
            s.chosen = [int(c) for c in np.flatnonzero(v)[:73]]
        if r == 11:
            s.o = [int(x) for x in v]
            s.cmps = [segments(s.cand[c], s.pi[c], b) for c, o, cap in zip(s.chosen, s.o, s.CAP) for b in (o + 1, (o - cap) % P)]
        if r == 16: s.bits2 = v
        if r == 24: s.d = R['sum']
        if r == 25:
            s.sd = fit(R['e'], T.S, T.f)
            s.rho, s.Vm = omega(s.rid, s.sd)
        if r == 26: s.echo = fit(R['sym'], T.S, T.f, m=1)
        if r == 27:
            s.t = (key_tests(T, R['e'], s.d, s.Vm) + abar(s.rho, (cen(s.d[0][:2816], P) + s.d[1][:2816]) % Q)) % Q
            s.pk = mldsa.pk_encode(s.rho, s.t)

    # ------------------------------------------------------------ resharing (SPEC 9)
    def emit_reshare(s, r):
        T, old = s.T, s.i < 128
        if r == 4 and old:
            out = []
            for m, p, d in ((0, P, 16), (1, Q, 32)):
                own = mul(s.own[1, m, 0][:, None], powers(pt(s.i), T.wd, p)[None], p).reshape(-1)[:T.ckept[m]]
                out.append((mul(cat(s.share[m], s.plain[m][d:]), s.L[m], p) - own + s.pad(T.S, None, T.ckept[m], m)) % p)
            return dict(sum=tuple(out))
        if r == 5 and old: return dict(entry=(s.plain[0][:16], s.plain[1][:32]))
        if r == 6:
            if old: return dict(entry=(comb(s.g, s.plain[0][16:], s.share[0]), comb(s.gq, s.plain[1][32:], s.share[1], Q)))
            return dict(entry=(comb(s.g, s.kept[0][2944:], s.kept[0][:2944]), comb(s.gq, s.kept[1][1280:], s.kept[1][:1280], Q)))
        if r == 7: s.write(T.head2, ((s.kept[0] + s.d[0])[:2944] % P, (s.kept[1] + s.d[1])[:1280] % Q))
        return {}
    def take_reshare(s, r, R, F):
        T = s.T
        if r == 2: s.dealt(R)
        if r == 4: s.d = R['sum']
        if r == 5: s.g, s.gq = fit(R['e'], T.S, T.f), fit(R['e'], T.S, T.f, m=1)
        if r == 6:
            for m, p, g, n in ((0, P, s.g, 2944), (1, Q, s.gq, 1280)):
                need(((fit(R['e'], T.S, T.f, m=m) - fit(R['e'], T.new, T.f2, m=m)) % p == comb(g, s.d[m][n:], s.d[m][:n], p)).all())

    # ------------------------------------------------------------ plain batch (SPEC 6)
    def rounding(s, xh, yh):
        T, n = s.T, 2816 * s.T.Kc
        s.dither = cat(*[dither(x, s.rid, s.salt, s.i, c, T.f) for c, x in enumerate(s.seeds)])
        return vec(q=(rnd((mul(xh, s.L[0]) + s.pad(T.D, 36, n, 0)) % P, s.dither) - mul(yh, s.L[1], Q) + s.pad(T.D, 36, n, 1)) % Q)
    def audit_rows(s, o):
        o['tell'] = vec(s.rows @ mul(s.xh[s.audited], LAM[None]).reshape(-1) % P, s.rows @ s.yh[s.audited].reshape(-1) % Q)
        o['seeds'] = [s.seeds[c] for c in s.audited] if s.dealer else []
        return o

    def choose(s, bits, ends):
        """The valid kits, in order: for each side E + r, then the cells."""
        s.kits = [ends[t].copy() for t in range(s.T.nt) if bits[t].all()]

    def emit_load(s, n):
        if n: return dict(entry=s.echo)
        return dict(entry=vec((s.share[0][:2816] - s.sh) % P, abar(s.rho, s.yh[s.live[:s.T.K]])))
    def take_load(s, n, R):
        T = s.T
        if n == 0: s.echo = vec(fit(R['sym'], T.W, T.f), fit(R['sym'], T.W, T.f, m=1))
        else:
            s.st = unsymbols(R['e'], T.W, T.f, 2816, 0, None)
            s.w = loaded_w(T, R['e'], s.wpub)
            x, y = slot_products(s.xa, s.st)
            u = unslots((s.u1 + mul(x, y).sum(axis=2)) % P)
            s.nonces = {a: (u[a].copy(), s.yh[s.live[a]][:1280].copy()) for a in range(T.K)}
            s.unused, s.used = set(range(T.K)) | {1024 + p for p in range(min(24, len(s.kits) // 3))}, set()

    # ------------------------------------------------------------ online phase (SPEC 8)
    # A kept verdict that failed ends the process at once: from then on all replies are empty in both readings.
    def become_ready(s):
        T = s.T
        s.seed = {p: v.copy() for p, v in enumerate(s.uni.reshape(24, NK))}
        s.ready, s.G = True, [j for j in T.W if j != s.i]
        s.k = {j: s.k[j] for j in s.G}
        for n in set(vars(s)) - set(vars(Proc())) - set('T i pk number party who rid w nonces kits seed share k unused used rho G'.split()): delattr(s, n)
        return EMPTY
    def is_wide(s, L, A):
        L = (set(L) | {s.i}) & set(s.T.W)
        return len(L) >= s.T.quorum and len(L & A) >= s.T.T
    def vt(s, th, a, b): return C(81, s.k[a if b == s.i else b], th + bytes([a, b, 2]), VT)
    def do_assist(s, inp, msg): return s.do_begin(inp, msg, False)
    def do_begin(s, inp, msg, approves=True):
        if not s.ready or len(inp) < 32: return EMPTY
        U, A, I = unmask(inp[:16]), unmask(inp[16:32]), read_codes(inp[32:])
        if I is None or not set(I) <= s.unused or not U | A <= set(s.T.W) or not s.is_wide(U, A) or (s.i in A) != approves or msg[:1] == b'\xff': return EMPTY
        s.unused -= set(I)
        s.used |= set(I)
        (th1, th2), p = phase_th(s.th, inp, msg), I[-1] - 1024
        x = s.phases[p] = dict(I=I[:-1], A=A, mu=H(H(s.pk) + msg), th1=th1, th=th2, r=1, own=vec(s.seed[p]), name='wListed',
                               sum=xors(s.vt(th1, j, s.i) for j in s.G if j in U))
        inside = bytes(VT) + s.text(s.T.phase_form(NK, 'wListed'), dict(entry=x['own']), th2)
        return b''.join(s.vt(th1, s.i, j) for j in s.G) + xor(inside, C(82, x['sum'], th1 + bytes([s.i, 2]), len(inside))), b''
    def phase_of(s, inp):
        x = s.phases.get(inp[0]) if s.ready and len(inp) >= 2 else None
        if x is None or x['r'] == 0: raise Bad()
        return inp[0], x

    def do_phase(s, inp, msg):
        p, x = s.phase_of(inp)
        r, rd = inp[1], Reader(inp[2:])
        if r > 3 or x['r'] != max(r, 1): return EMPTY
        try: return (s.unseal, s.second, s.third, s.check)[r](p, x, rd), b''
        except Fail: return EMPTY
    def unseal(s, p, x, rd):
        U = [j for j in s.G if rd.take(VT) == s.vt(x['th1'], j, s.i)]
        rd.end()
        return mask(U) + (x['sum'] if s.is_wide(U, x['A']) else b'')
    def counted(s, x, rd, n, sm):
        F, rd = s.T.phase_form(n, x['name']), Reader(rd.b[rd.o:])
        R = F.read_CV(rd, s.i)
        got = rd.take(len(sm))
        rd.end()
        need(got == sm and same(R['e'][s.i], x['own']))
        need(sum(R['tags'][j] == s.etag(F, x['th'], j, s.i, R['e'][j]) for j in s.G) >= 2 * s.T.f)
        return fit(R['e'], s.T.W, s.T.f), R['C']
    def second(s, p, x, rd):
        psi, Cs = s.counted(x, rd, NK, x['sum'])
        pk = picks(s.rho, x['mu'], [s.w[c % 32] for c in x['I']], psi)
        need(pk is not None)
        cs = [y[3] for y in pk]
        v = [(int(s.kits[3 * p + g // 2][g % 2][0]) - formF(c, s.nonces[x['I'][g // 2] % 32][0], s.share[0][2816:])[0]) % P for g, c in enumerate(cs)]
        x.update(th=C(66, b'', x['th'] + Cs + b'\0'), r=2, c=cs, name=gv_name(cs), own=vec(v), th1=None, sum=None)
        return s.text(s.T.phase_form(len(cs), x['name']), dict(entry=x['own']), x['th'])
    def third(s, p, x, rd):
        n, lk = len(x['I']), rd.take(1)[0]
        if lk >= 4 ** n: raise Bad()
        v, _ = s.counted(x, rd, 2 * n, b'')
        B = [sum(int(s.kits[3 * p + g // 2][g % 2][1 + k]) for k in window(int(v[g]))) for g in range(2 * n)]
        out = b''
        for j in range(n):
            part = encP(s.part(p, j, (B[2 * j] - B[2 * j + 1]) % P))
            out += shut(j, s.key(p, j - 1, 0), bytes(HD) + part) if j else part
        for g in range(2 * n): out += s.encresp(p, x, g)[:ENCRESP if lk >> g & 1 else HD]
        x.update(r=3, own=None)
        s.erase(p, x)
        return out
    def check(s, p, x, rd):
        j = rd.take(1)[0]
        v = rd.body(((NK + 1) * len(s.G), 0))[0].reshape(-1, NK + 1)
        rd.end()
        if j >= len(x['I']): raise Bad()
        return b''.join(bytes(ET) if (term(s.k[k], s.rid, s.i, k, p, j, y[0]) == y[1:]).all() else ticket(s.k[k], s.rid, s.i, k, p, j, y) for k, y in zip(s.G, v))

    def xi(s, p): return (sum(lv(s.k[k], s.rid, s.i, k, p)[:6 * NK] for k in s.G) % P).reshape(3, 2, NK)
    def key(s, p, j, o):
        xi = s.xi(p)
        return (o * xi[j, 0] + xi[:j + 1, 1].sum(axis=0)) % P
    def chal_key(s, p, g): return s.key(p, g // 2, 1 - 2 * (g % 2))
    def part(s, p, j, x):
        G, f, xi = s.G, s.T.f, s.xi(p)
        own = np.array([lv(s.k[k], s.rid, s.i, k, p)[2 * NK * (3 + j):2 * NK * (4 + j)].reshape(2, NK) for k in G])
        at = [mat(lagm((0,) + pts(G[:d]), (pt(s.i),) + pts(G[d:])), np.concatenate([xi[j, h][None], own[:d, h]])) for h, d in ((0, f), (1, 2 * f))]
        return cat([x], *[term(s.k[l], s.rid, l, s.i, p, j, x) for l in G], (mul(at[0][0], x) + at[1][0]) % P,
                   (at[0][1:] - own[f:, 0]) % P, (at[1][1:] - own[2 * f:, 1]) % P)
    def encresp(s, p, x, g):
        return encresp(g, s.chal_key(p, g), bytes(HD) + encQ((s.nonces[x['I'][g // 2] % 32][1] + mldsa.mul_c(x['c'][g], s.share[1])) % Q))
    def erase(s, p, x):
        s.seed.pop(p, None)
        for j in range(len(x['I'])): s.kits[3 * p + j] = None
    def finish(s, p, x, back=()):
        """The phase ends; all that it owns is erased but the nonces of the reclaimed items."""
        s.erase(p, x)
        for code in x['I']:
            if code not in back: s.nonces.pop(code % 32)
        x.clear()
        x['r'] = 0

    def do_free(s, inp, msg):
        """The attribute verdict is public: 1 for the true key, 0 for a false one (the process ends), None if no key was tested."""
        s.verdict = None
        p, x = s.phase_of(inp)
        if len(inp) != 3 + lenP(NK) or inp[2] > 1: return EMPTY
        g, v, out = inp[1], Reader(inp[3:]).body((NK, 0))[0], b''
        if g >= 2 * len(x['I']): s.finish(p, x)
        elif x['r'] == 3:
            s.verdict = int((v == s.chal_key(p, g)).all())
            need(s.verdict)
            out = s.encresp(p, x, g) if inp[2] else b''
            back = [c for c in x['I'][g // 2 + 1:] if c + 32 < 1024 and c + 32 not in s.used]
            s.unused |= {c + 32 for c in back}
            s.finish(p, x, back)
        return out, b''

    # ------------------------------------------------------------ packed batch (SPEC 7)
    def packed_deal(s):
        T, i = s.T, s.i
        give, s.own, at = [], [], []
        for n, (side, deg, lab, m, cnt) in enumerate(T.deals):
            p, nd, mask = Q if m else P, ceil(cnt, T.wd), T.corrected(n, i)
            v = np.array([s.stream(lab, i, j, nd, m) if j != i else np.zeros(nd, I64) for j in side])
            extra = T.sl if n == 0 else (0,)
            val = np.zeros((len(side) + len(extra), nd), I64)
            for u in range(min(len(side), nd)):
                fix = [x for x, j in enumerate(side) if j != i and not mask[x, u]]
                assert len(fix) == deg + 1
                val[:, u::len(side)] = mat(lagm(pts(side[x] for x in fix), pts(side) + extra, p), v[fix][:, u::len(side)], p)
            give.append(((val[:len(side)] - v) % p)[mask])
            s.own.append(val[side.index(i)] if i in side else None)
            at.append(val[len(side):])
        nz, others = T.nmx + T.nun + T.nzr, [j for j in T.S if j != i]
        tg = np.zeros((T.kappa, nz), I64)
        tg[:, :T.nmx] = T.units(at[0][:, :T.nmx].T, pow(256, -1, P)).T
        tg[:, T.nmx:T.nmx + T.nun] = at[1][0, :T.kappa * T.nun].reshape(T.nun, T.kappa).T
        Z = mat(lagm(pts(others) + (0,), T.sl[1:] + (pt(i),)), np.array([s.stream(2, i, j, nz, 0) for j in others] + [tg[0]]))
        s.Z = s.spread_rows(np.array([Z[-1] if j == i else s.stream(2, j, i, nz, 0) for j in T.S]), T.wd, T.wd * nz, P, T.S)
        return dict(give=vec(cat(give[0], give[1], ((Z[:-1] - tg[1:]) % P).T), give[2]))

    def packed_dealt(s, R):
        T, j, s.deals = s.T, s.i, []
        for n, ((side, deg, lab, m, cnt), got) in enumerate(zip(T.deals, (R['gS'], *R['gW']))):
            if j not in side: s.deals.append(None); continue
            p, nd = Q if m else P, ceil(cnt, T.wd)
            v = s.spread_rows(np.array([s.own[n] if i == j else s.stream(lab, i, j, nd, m) for i in T.S]), T.wd, cnt, p, T.S)
            v[T.given(n, j)] = (v[T.given(n, j)] + got) % p
            s.deals.append(v)
        s.own = None
        s.a, s.wptr = s.deals[0][T.wd * T.nmx:][:T.R], T.wd * T.nmx + T.R
        s.nrel, s.logx, s.logy, s.lognum, s.logl, s.retS = 0, [], [], [], [], []
        s.signer = j in T.W
        if s.signer:
            d, o = s.deals[1], T.wd * T.kappa * T.nun
            s.xh = d[T.un(*T.crd(np.arange(T.Kc)))]
            o2 = o + 2816 + 648 * T.K
            s.sh, s.umask, s.uni, s.el = d[o:o + 2816], d[o + 2816:o2], d[o2:o2 + T.X], d[o2 + T.X:].reshape(-1, DP)
            s.yh = s.deals[2][:-2 * DQ].reshape(-1, 2816)

    def log(s, x, y, idx, lin):
        s.logx.append(x); s.logy.append(y); s.lognum.append(idx + s.nrel + 1); s.logl.append(lin)
        s.nrel += len(lin)
    def give(s, r, *blocks):
        x, y, idx, lin, mask, masked, n = [], [], [], [], [], [], 0
        for b in blocks:
            k = np.zeros(b['n'], I64)
            if b['mask']: k = s.deals[0][s.wptr:s.wptr + b['n']]; s.wptr += b['n']
            x.append(b['x']); y.append(b['y']); idx.append(b['idx'] + n); lin.append(b['lin']); mask.append(k)
            masked.append(np.full(b['n'], bool(b['mask']))); n += b['n']
        s.pend = x, y, idx, lin, mask, masked = cat(*x), cat(*y), cat(*idx), cat(*lin), cat(*mask), np.concatenate(masked)
        return dict(give=vec((segsum(mul(x, y), idx, n, P) + lin - mask - s.Z[s.T.mask_at(r, getattr(s, 'live', None))]) % P))
    def returned(s, got, side, n):
        v = np.zeros(n, I64)
        v[s.T.rank(side, s.i, n) >= s.T.f] = got
        return v

    def emit_packed(s, r):
        T = s.T
        K, b, G, c, M1, M2 = T.K, T.b, T.G, T.c, T.M1, T.M2
        if r >= 19: return s.emit_load(r - 19)
        sg = lambda w, at: (mul(s.a[at], w), s.rinv[at])
        if r == 3:
            o = dict(give=vec((mul(s.a, s.a) - s.Z[T.mask_at(3, None)]) % P))
            if s.dealer: o['tell'] = s.rounding(s.xh.reshape(-1), s.yh.reshape(-1))
            return o
        coins = lambda: [rel(x, y, per, lin, 'W' if r < 11 else None, len(lin)) for x, y, per, lin in s.coins.relations(r)]
        if r == 4:
            o = s.give(r, rel(*sg(T.wr, T.src9), 9, mask='W'), rel(*sg(1, T.src4), 4, mask='W'), rel(*sg(1, T.src1), mask='W'),
                       rel(mul(s.a[4128 * c:], INV2), s.rinv[4128 * c:], 1, np.full(356 * G, INV2), 'W'))
            return s.audit_rows(o) if s.signer else o
        if r == 5:
            x, y = sg(T.wa, T.src9)
            return s.give(r, rel(np.concatenate([x, s.sm[0][:, None]], axis=1), np.concatenate([y, s.sm[1][:, None]], axis=1), 10), *coins())
        if r == 6:
            m, y = s.mixed.reshape(352, c), np.zeros((352, c), I64)
            y[U1], y[U2] = mat(H1, m[U1]), mat(H2, m[U2])
            return s.give(r, rel(s.sm[2], y), *coins())
        if r <= 11:
            o = s.give(r, *coins())
            if r == 7 and s.signer:
                s.x2l, s.y2l = map(arr, slot_products(s.xa, s.sh))
                if s.dealer: o.update(s.shown(7, (mul(s.x2l, s.y2l).reshape(-1, 11).sum(axis=1) - s.umask) % P))
            return o
        if r in (12, 14, 16):
            if not s.dealer: return {}
            return dict(entry=vec(s.el[:2], s.deals[2][-DQ:]) if r == 12 else vec(s.el[r // 2 - 5]))
        if r == 13:
            s.x, s.y, s.num, s.lin = cat(*s.logx), cat(*s.logy), cat(*s.lognum), cat(*s.logl)
            s.logx = s.logy = s.lognum = s.logl = None
            n1, n4, g = s.nrel, 2 * T.R + T.zr[4], s.g
            gp, sp = epows(g, n1 + 648 * K), epows(s.s, T.kappa)[1:].copy()
            Y = T.units(emul(gp[:c, None], sp[None]).transpose(2, 0, 1).reshape(DP * c, -1), pow(256, -1, P)).reshape(DP, c, -1).transpose(2, 1, 0)
            s.Y = mat(lagm(T.sl, (pt(s.i),)), emul(Y, epows(einv(s.s), T.kappa)[1:, None]))[0]
            gp = epows(g, n1 + 648 * K)
            X = -emul(mat(s.mixed.reshape(11 * K, c).T, gp[0:b:c]), gp[n4 - np.arange(c)]) % P
            segs = (2 * T.R, 1), (b, 9), (b, 4), (b + 356 * G, 1), (b, 10), (b + 346 * G, 1), (64 * G, 8), (766 * G, 1), (28 * G, 64), (82 * G, 1), (2 * G, 0), (246 * G, 2)
            s.fold = Fold(gp, segs, 0, s.num, s.x, s.y, M1, M2, (np.concatenate([comb(g, 0, s.lin)[None], X]), np.concatenate([gp[:1], s.Y])))
            assert s.fold.end == n1
            s.x = s.y = s.num = s.lin = None
            s.Ls = mat(lagm(pts(T.S), T.sl)[:, T.S.index(s.i)], sp)[0]
            v = emul(s.fold.h1(), s.Ls)
            if s.signer:
                s.fold2 = Fold(gp, [(648 * K, 11)], n1, n1 + 1 + np.arange(len(s.x2l)) // 11, s.x2l, s.y2l, M1, M2)
                s.z = comb(g, 0, s.u1.reshape(-1), P, n1 + 1)
                for h in range(T.kappa):
                    s.z = (s.z + emul(sp[h], (comb(g, 0, s.nc[:, h], P, n4 + b + 159 * G + 1) + comb(g, 0, s.td[:, h], P, n1 - 248 * G + 1)) % P)) % P
                if s.dealer: v = v + mul((s.fold2.h1() - s.el[4:2 * M1 + 2]) % P, s.L[0])
            return dict(sum=vec((arr(v) + s.pad(T.S, 4 + r, v.size, 0)) % P))
        if r == 15:
            e0 = s.deals[0][-3 * DP:].reshape(3, DP)
            v = emul(s.fold.h2(s.g1, e0[0], e0[1]), s.Ls)
            if s.signer: v = v + mul((s.fold2.h2(s.g1, s.el[2 * M1 + 2], s.el[2 * M1 + 3]) - s.el[2 * M1 + 4:-1]) % P, s.L[0])
            return dict(sum=vec((arr(v) + s.pad(T.S, 4 + r, v.size, 0)) % P))
        if r == 17:
            p, q = [*s.fold.ends(s.g2), comb(s.g, s.deals[0][-DP:], cat(s.deals[0][:-DP], *s.retS))], Z0
            if s.signer:
                p += [*s.fold2.ends(s.g2), s.z2, comb(s.g, s.el[-1], cat(s.deals[1][:-DP], s.retW))]
                q = comb(s.gq, s.deals[2][-2 * DQ:-DQ], s.deals[2][:-2 * DQ], Q)
            return dict(entry=vec(cat(*p), q))
        return {}

    def take_packed(s, r, R, F):
        T, e = s.T, R['e']
        K, b, G, c, M1, M2 = T.K, T.b, T.G, T.c, T.M1, T.M2
        if r == 2:
            s.salt = R['word']
            return s.packed_dealt(R)
        if r >= 19: return s.take_load(r - 19, R)
        if r <= 10:
            ret = s.returned(R['gS'], T.S, T.back(r))
            s.retS.append(ret)
        if r == 3:
            s.root, s.rinv = ret[:T.R], ret[T.R:]
            s.log(np.stack([(s.a - s.root) % P, s.rinv], 1).reshape(-1), np.stack([(s.a + s.root) % P, s.root], 1).reshape(-1),
                  np.arange(2 * T.R), np.tile(arr([0, P - 1]), T.R))
        if 4 <= r <= 11:
            x, y, idx, lin, mask, masked = s.pend
            v = (mask[masked] + (ret[len(ret) - masked.sum():] if r < 11 else Z0)) % P
            lin = lin.copy()
            lin[masked] = (lin[masked] - v) % P
            s.log(x, y, idx, lin)
        if r == 4: s.sm, s.coins = v[:3 * b].reshape(3, b), Coins(v[3 * b:].reshape(G, 356))
        if r == 5:
            s.mixed = (s.deals[0][T.mx()] + ret[:b]) % P
        if 5 <= r <= 10: s.coins.got(r, v)
        if r == 6 and s.signer:
            s.retW = s.returned(R['gW'][0], T.W, b * T.kappa)
            p = np.arange(b)
            at = 11 * c * arr(s.live)[p // (11 * c)] + p % (11 * c)
            s.nc = (s.deals[1][T.un(at[:, None], np.arange(T.kappa)[None])] + s.retW.reshape(b, T.kappa)) % P
            s.xa = s.nc[T.crd(np.arange(K))]
        if r == 7 and s.signer: s.u1, s.wpub = ((s.umask + R['sum'][0]) % P).reshape(K, 648), R['word'][1].reshape(K, 1536)
        if r == 11:
            o = R['word'][1].reshape(248 * G, T.kappa)
            need((o[:2 * G] <= 1).all())
            if s.signer:
                s.td = o.copy()
                s.td[2 * G:] = (o[2 * G:] + s.deals[1][T.un(11 * c * T.Kc + np.arange(246 * G)[:, None], np.arange(T.kappa)[None])]) % P
                a = np.arange(T.nt)
                s.choose(o[:2 * G].reshape(G, 2, -1)[a // T.kappa, :, a % T.kappa], s.td[2 * G:].reshape(G, 2, 123, -1)[a // T.kappa, :, :, a % T.kappa])
        if r == 12:
            v, s.gq = fit(e, T.D, T.f), fit(e, T.D, T.f, m=1)
            s.g, s.s = v[:DP], v[DP:]
            need(s.s.any())
        if r == 13 and s.signer: s.h1 = (s.el[4:2 * M1 + 2] + R['sum'][0].reshape(-1, DP)) % P
        if r == 14:
            s.g1 = fit(e, T.D, T.f)
            if s.signer: s.z1 = fold_z1(s.z, s.h1, s.g1, M1, s.g)
        if r == 15 and s.signer: s.h2 = (s.el[2 * M1 + 4:-1] + R['sum'][0].reshape(-1, DP)) % P
        if r == 16:
            s.g2 = fit(e, T.D, T.f)
            need(g2_ok(s.g2, M2))
            if s.signer: s.z2 = fold_z2(s.z1, s.h2, s.g2, M2)
        if r == 17:
            a, v = fit(e, T.S, T.fb, 0, 3 * DP, at=T.sl).reshape(-1, 3 * DP), fit(e, T.W, T.f, 3 * DP, 7 * DP)
            fit(e, T.W, T.f, m=1)
            t = vsum(emul(epows(s.s, T.kappa)[1:], emul(a[:, :DP], a[:, DP:2 * DP])))
            need(((t + emul(v[:DP], v[DP:2 * DP])) % P == v[2 * DP:3 * DP]).all())
            if s.signer: s.sh, s.uni, s.yh = s.sh.copy(), s.uni.copy(), s.yh.copy()
            for n in 'deals Z a root rinv retS retW fold fold2 coins sm mixed pend nc td xh umask el x2l y2l dither rows'.split(): setattr(s, n, None)


def omega(rid, sd):
    rho = le(32, sum(int(v) * P**k for k, v in enumerate(sd)) % 2**256)
    return rho, np.array([np.frombuffer(C(70, b'', rid + encP(sd) + bytes([l]), 2816), np.uint8) for l in range(ROWS)], dtype=I64) % 16 - 8

def key_tests(T, e, d, Vm):
    n = ceil(1536, T.f + 1)
    t, o, oq = unsymbols(e, T.S, T.f, 1536, 1, n), fit(e, T.S, T.f), fit(e, T.S, T.f, n, m=1)
    need((o[:2] == 1).all())
    need(((cen(o[2:] - d[0][2816:], P) - Vm @ cen(d[0][:2816], P) - oq - Vm @ d[1][:2816] - d[1][2816:]) % Q == 0).all())
    return t

Task.__deepcopy__ = lambda s, memo: s


# ---------------------------------------------------------------- the coordinator (SPEC 9)
class Coord:
    """round(messages by place) gives the replies by place; it raises Fail where it cannot go on."""
    def __init__(s, T, rnd): s.T, s.rnd, s.r, s.sums, s.words, s.texts = T, rnd, 1, {}, {}, {}
    def round(s, msgs):
        out = s.first(msgs) if s.r == 1 else s.later(msgs)
        s.r += 1
        return out
    def first(s, msgs):
        T = s.T
        need(all(len(msgs[i]) == 64 + 1088 * len(T.keyplaces(i)) for i in T.places))
        s.nonce = {i: msgs[i][:64] for i in T.places}
        ct = lambda i, j: msgs[i][64 + 1088 * T.keyplaces(i).index(j):][:1088]
        cts = {j: b''.join(ct(i, j) for i in T.keyplaces(j)) for j in T.places}
        nonces, lst = b''.join(s.nonce.values()), b''.join(C(84, b'', cts[j]) for j in T.places)
        s.rid = C(64, b'', T.bytes + nonces)
        s.th = C(65, b'', s.rid + nonces + lst)
        return {j: nonces + cts[j] + lst for j in T.places}
    @staticmethod
    def unseal(msgs, G, th, w, last):
        """The sums and the insides."""
        tag = {(i, j): msgs[i][VT * n:VT * n + VT] for i in G for n, j in enumerate(x for x in G if x != i)}
        need(all(len(t) == VT for t in tag.values()))
        sums, inside = {j: xors(tag[i, j] for i in G if i != j) for j in G}, {}
        for i in G:
            o = VT * (len(G) - 1)
            if i in last:
                need(msgs[i][o:o + 64 * (len(G) - 1)] == b''.join(C(83, tag[j, i], th + bytes([j, i])) for j in G if j != i))
                o += 64 * (len(G) - 1)
            m = msgs[i][o:]
            m = xor(m, C(82, sums[i], th + bytes([i, w]), len(m)))
            need(m[:VT] == bytes(VT))
            inside[i] = m[VT:]
        return sums, inside
    def later(s, msgs):
        T, r = s.T, s.r
        F = T.form(r)
        sums, inside = ({j: b'' for j in F.G}, msgs) if r == 2 else s.unseal(msgs, F.G, s.th, 0, F.last)
        t, seeds = {}, {}
        for i in F.G:
            rd = Reader(inside[i])
            seeds[i] = [rd.take(64) for _ in range(F.seeds.get(i, 0))]
            t[i] = F.read_text(rd, i)
            if r == 2 and T.kind == 2: t[i]['h78'], t[i]['h77'] = [rd.take(192) for _ in range(T.Kc if i in T.D else 0)], [rd.take(192) for _ in T.partners(i)]
            rd.end()
        if r == 2: s.texts[r] = {i: {'h78': x.get('h78')} for i, x in t.items()}
        x = dict(word=s.rnd.randbytes(64) if F.word == (1,) else None, gS={}, gW={})
        sm = s.sums[r] = add_sums(F, t)
        if T.kind == 2: s.batch(r, F, t, seeds, x)
        s.words[r] = x['word']
        Cs, Vs = parts(F, t, sm, x)
        sent = Cs
        if r == 3 and T.kind != 3 and not T.packed:
            roots = vsqrt(sm[0])
            need(roots is not None)
            sent = encV(vec(roots)) + Cs[8 + lenP(T.nsrc):]
        gets = [j for j in F.G if j not in F.last]
        none = bytes(24)
        lst = b''.join(C(85, b'', bytes([len(sums[j])]) + sums[j] + Vs[j]) if j in gets else C(85, b'', bytes([VT]) + sums.get(j, bytes(VT)) + none) for j in F.list)
        s.th = C(66, b'', s.th + Cs + b'\1' + lst)
        return {j: sent + Vs[j] + sums[j] + lst for j in gets}

def add_sums(F, t): return tuple(vsum([t[i]['sum'][m] for i in F.sum], p) if F.sum else Z0 for m, p in ((0, P), (1, Q)))
def parts(F, t, sm, x):
    Cs = encV(sm) + encE({i: t[i]['entry'] for i in F.shown()}) + encW(x.get('word'))
    Vs = {}
    for j in F.G:
        Vs[j] = (encE({i: t[i]['plain'][j] for i in F.G if j in t[i]['plain']}) + encE({i: t[i]['kept'][j] for i in F.G if j in t[i]['kept']})
                 + encE({i: symbols(t[i]['entry'], j, F.deg) for i in F.syms(j)}) + encV(vec(x.get('gS', {}).get(j, Z0)))
                 + encV(x.get('gW', {}).get(j, NONE)) + encT({i: t[i]['tags'][j] for i in F.tags_from(j)}))
    return Cs, Vs


# ---------------------------------------------------------------- the driver
class World:
    """Parties, stored shares and a trace. A committee is a dict with head, parties (ek, secret) and files."""
    def __init__(s, seed, path=None):
        s.rnd, s.n, s.per, s.calls, s.procs = random.Random(seed), 0, 0, [], {}
        s.f = open(path, 'wb') if path else None
    def record(s, party, n, entry, inp, msg, priv, coins, out):
        s.calls.append((party, entry, len(inp), len(out[0])))
        if s.f: s.f.write(struct.pack('<BI', 255 if entry == 'copy' else ENTRY.index(entry), n) + b''.join(struct.pack('<I', len(b)) + b for b in (inp, msg, priv, coins, *out)))
        return out
    def start(s, party, entry, inp, msg, priv, coins):
        p = Proc()
        p.number, p.party = s.n, party
        s.n += 1
        return p, s.record(party, p.number, entry, inp, msg, priv, coins, p.start(entry, inp, msg, priv, coins))
    def call(s, p, entry, inp=b'', msg=b''): return s.record(p.party, p.number, entry, inp, msg, b'', b'', p.call(entry, inp, msg))
    def copy(s, p, slot=0):
        """The clone takes the number of the last clone of this party in this slot, which is not called again."""
        q = p.copy()
        q.number = 1000000 + 256 * slot + p.party
        s.record(p.party, q.number, 'copy', le(4, p.number), b'', b'', b'', EMPTY)
        return q
    def coins(s):
        s.per += 1
        return s.rnd.randbytes(64) + le(8, s.per)
    def hear(s, party, inp, msg, priv): return s.record(party, 0xffffffff, 'hear', inp, msg, priv, b'', hear(inp, msg, priv))[0]
    def committee(s, d, T, f, N, b):
        return dict(head=(d, T, f, N, b), parties=[s.start(i, 'make', b'', b'', b'', s.rnd.randbytes(128))[1] for i in range(N)], files={})
    @staticmethod
    def description(c): return head(c['head']) + b''.join(m[0] for m in c['parties'])
    def drive(s, T, started, into=None, watch=None):
        """Runs all rounds; gives the processes and the coordinator, or None for the coordinator if the run failed."""
        ps, msgs, rl = {j: a for j, (a, _) in started.items()}, {j: o[0] for j, (_, o) in started.items()}, Coord(T, s.rnd)
        return s.rounds(ps, msgs, rl, into, watch)
    def rounds(s, ps, msgs, rl, into=None, watch=None):
        s.procs, T = ps, rl.T
        for r in range(rl.r, T.rounds + 1):
            if watch: watch(r, ps, msgs, rl)
            try: rep = rl.round(msgs)
            except (Fail, Bad): return ps, None
            msgs = {}
            for j in rep:
                out = s.call(ps[j], 'first' if r == 1 else 'step', rep[j])
                msgs[j] = out[0]
                if out[1]: into['files'][j % 128], msgs[j] = (out[0][:6637], out[1]), out[0][6637:]
            if r < T.rounds and any(len(m) < VT and r > 1 for m in msgs.values()):
                s.failed = r
                return ps, None
        s.reports = msgs
        return ps, rl
    def keygen(s, c, **k):
        while True:
            c['files'] = {}
            st = {i: s.start(i, 'keygen', b'', ek + bytes([i]) + s.description(c), sec, s.coins()) for i, (ek, sec) in enumerate(c['parties'])}
            ps, rl = s.drive(st[0][0].T, st, c, **k)
            if rl: return ps, rl
            assert s.failed == 27, 'key generation failed at round %d' % s.failed
    def batch(s, c, S, kappa, w, **k):
        inp = c['files'][S[0]][0][:64] + bytes([32, kappa, w, len(S)]) + bytes(S)
        st = {i: s.start(i, 'batch', inp, c['parties'][i][0] + c['files'][i][0], c['parties'][i][1] + c['files'][i][1], s.coins()) for i in S}
        return s.drive(st[S[0]][0].T, st, **k)
    def reshare(s, c, S, new, **k):
        f = c['files'][S[0]][0]
        inp = f[:64] + bytes([0, 0, 0, len(S)]) + bytes(S) + f[64:6624]
        st = {i: s.start(i, 'leave', inp, c['parties'][i][0] + c['files'][i][0] + s.description(new), c['parties'][i][1] + c['files'][i][1], s.coins()) for i in S}
        for i, (ek, sec) in enumerate(new['parties']):
            st[128 + i] = s.start(128 + i, 'join', inp, ek + bytes([i]) + s.description(new) + s.description(c), sec, s.coins())
        return s.drive(st[S[0]][0].T, st, new, **k)
    def close(s):
        if s.f: s.f.close()


# ---------------------------------------------------------------- public parts of batches and phases
def formF(c, u, G):
    """F(c; u, Gamma) for each row of u and of Gamma."""
    cc = auto2(c)[:128] * np.array([1] + [2] * 127)
    return (mat(u.reshape(-1, 256), (c % P)[:, None]) + mat(G.reshape(-1, 128), (cc % P)[:, None]))[:, 0] % P
six = lambda x: b''.join(le(5, v) for v in x)
enc_codes = lambda I: b''.join(le(2, c) for c in I)
def read_codes(inp):
    """The items of a begin, or None if they have not the form."""
    I = [num(inp[k:k + 2]) for k in range(0, len(inp), 2)]
    ok = (len(inp) % 2 == 0 and 2 <= len(I) <= 4 and all(a < b for a, b in zip(I, I[1:])) and I[-2] < 1024 <= I[-1] < 1056
          and len({c % 32 for c in I[:-1]}) == len(I) - 1)
    return I if ok else None
def phase_th(th, inp, msg):
    th1 = C(67, b'', th + bytes([len(inp) // 2 - 16]) + inp[32:] + inp[:32] + msg)
    return th1, C(66, b'', th1 + bytes(11) + b'\0')
mask = lambda L: le(16, sum(1 << k for k in set(L)))
unmask = lambda b: {k for k in range(128) if num(b) >> k & 1}
request = lambda U, A, I: mask(U) + mask(A) + enc_codes(I)
def gv_name(cs): return bytes([16, len(cs)]) + b''.join((c % 256).astype(np.uint8).tobytes() for c in cs)
def shift_d(psi, j):
    d = np.zeros(1280, I64)
    d[512:1024] = np.unpackbits(np.frombuffer(H(b'\xff' + six(psi) + bytes([j])), np.uint8), bitorder='little')
    return d
ENCRESP = HD + 3 * 1280
def encresp(g, key, b): return xor(b, b''.join(H(bytes([254 - g]) + six(key) + bytes([c])) for c in range(ceil(len(b), 64)))[:len(b)])
def shut(j, key, b): return xor(b, b''.join(H(bytes([250 - 2 * j - c // 256]) + six(key) + bytes([c % 256])) for c in range(ceil(len(b), 64)))[:len(b)])
def loaded_w(T, e, wpub): return (unsymbols(e, T.W, T.f, 1536 * T.K, 1, None).reshape(T.K, 1536) + wpub) % Q
WLO, WHI = 2657569003, 9000416779
def window(v): return [j for j in range(122) if WLO <= (v - min((j + 1) << 27, P) + 1) % P <= (v - (j << 27)) % P < WHI]

def auto2(c):
    """c c* for a short polynomial."""
    f = np.convolve(c, cat(c[:1], -c[:0:-1]))
    return f[:256] - cat(f[256:], [0])
def pairs(c, d):
    y = auto2(c + d)
    z = 13984475 - 114679 * int(y[0])
    return z >= 0 and 4 * 1045557020 * int((y[1:128] ** 2).sum()) <= z * z
@functools.lru_cache(64)
def _pick(rho, mu, wb):
    t0, t1 = mldsa.pick_tables(rho)
    base = np.frombuffer(wb, dtype=np.uint16)
    cost = scores(base, t0, t1, mldsa._COST)
    cand = []
    for k in np.argsort(cost, kind='stable')[:32]:
        k = int(k)
        w1 = (base.astype(I64) + t0[k % 512] + t1[k // 512] + 512) % 16384 // 1024
        ct = H(mu + mldsa.pack(4, w1))[:48]
        cand.append((k, w1, ct, arr(mldsa.sample_in_ball(ct))))
    if len({x[1].tobytes() for x in cand}) < 32: return None
    seen = []
    for x in cand:
        if np.count_nonzero(x[3]) != 49 or (auto2(x[3])[1:128] ** 2).sum() > 1450: continue
        for y in seen:
            if pairs(y[3], x[3]): return y, x
        seen.append(x)
def picks(rho, mu, w, psi):
    """(k, w1, c~, c, d) by challenge, or None if a place has no pair."""
    out = []
    for j, x in enumerate(w):
        d = shift_d(psi, j)
        p = _pick(rho, mu, mldsa.rd14((x + mldsa.mul_a(rho, d)) % Q).astype(np.uint16).tobytes())
        if p is None: return None
        out += [p[0] + (d,), p[1] + (d,)]
    return out

def coord_batch(s, r, F, t, seeds, x):
    T = s.T
    if r == 3: s.ybar = vsum([t[i]['tell'][1] for i in T.D], Q).reshape(-1, 2816)
    if r == 4:
        s.audited, s.live, rows = audit_draw(T, s.rid, s.words[3])
        h = s.texts[2]
        need(all(C(78, sd, s.nonce[i] + bytes([i, c]), 192) == h[i]['h78'][c] for i in T.D for c, sd in zip(s.audited, seeds[i])))
        e = {i: t[i]['tell'] for i in T.W}
        phi, phq = fit(e, T.W, T.f), fit(e, T.W, T.f, m=1)
        ds = [cat(*[dither(sd, s.rid, s.words[2], i, c, T.f) for c, sd in zip(s.audited, seeds[i])]) for i in T.D]
        hi, lo = rows @ sum(d >> 31 for d in ds), rows @ sum(d & (2**31 - 1) for d in ds)
        vy = rows @ s.ybar[s.audited].reshape(-1)
        s.audit = []
        for k in range(40):
            v = (P * (int(vy[k]) + int(phq[k])) - Q * int(phi[k]) - (int(hi[k]) << 31) - int(lo[k])) % (P * Q)
            s.audit.append(min(v, P * Q - v))
        need(all(500 * v * v <= 8027 * 2816 * T.Ka * (2 * T.f + 1) * P * P for v in s.audit))
    if r == T.rounds:
        s.w = loaded_w(T, {i: t[i]['entry'] for i in T.W}, s.wpub)
        s.nv = min(24, int(s.bits.all(axis=1).sum()) // 3)
        s.unused = set(range(T.K)) | {1024 + p for p in range(s.nv)}
        s.texts, s.off, s.ybar = None, None, None
    return s.packed(r, F, t, x)
Coord.batch = coord_batch

def coord_public(s, delta):
    s.ypub = (s.ybar[s.live[:s.T.K]] + rnd(delta).reshape(-1, 2816)) % Q
    s.wpub = abar(s.T.rho, s.ypub).reshape(-1, 1536)
Coord.public = coord_public

@functools.lru_cache(4096)
def lv(k, rid, l, peer, p):
    """lv(l, peer, 7680 + n), n < 120."""
    return values(75, k, rid + lohi(l, peer) + b'\0', 12 * NK, 0, (1 << 18) * (1 if l < peer else 2) + 8192 * p + 7680)
def term(k, rid, l, peer, p, j, x):
    a, z = lv(k, rid, l, peer, p)[2 * NK * (3 + j):2 * NK * (4 + j)].reshape(2, NK)
    return (mul(a, int(x)) + z) % P
def ticket(k, rid, i, peer, p, j, xy): return C(74, k, rid + bytes([i, i, 14]) + encV(vec(cat([peer, p, j], xy))), ET)


# ---------------------------------------------------------------- dispute (SPEC 9)
def prog_hash(k, y, a, b): return C(77, C(73, k, y + lohi(a, b)), y + lohi(a, b), 192)
def note(k, d, name, dg, a, b, who): return C(74, k, C(71, b'', b'\1' + le(8, d) + name + dg) + bytes([a, b, 14]) + encV(vec([who])), ET)
def read_claim(r, name, N):
    """The claim at the reader: st, i, j, fp, ty, tau, the routine for v and (ty 3) the one for the ticket."""
    o = r.o
    need(r.take(1) == bytes([ST]) and r.take(64) == name)
    (i, j), fp, ty, y, tk = r.take(2), r.take(64), r.take(1)[0], r.take(64), None
    need(i < N and j < N and ty <= 3)
    if ty == 0:
        w = r.take(1)
        need(w[0] <= 2)
        v = lambda k: C(83, C(81, k, y + bytes([j, i]) + w, VT), y + bytes([j, i]))
    if ty == 1:
        a, e = r.o, r.take(1)[0]
        need(e <= 16 and e != 14)
        if e == 16:
            n = r.take(1)[0]
            need(n <= 6 and set(r.take(256 * n)) <= {0, 1, 255})
        n = num(r.take(4)), num(r.take(4))
        need(max(n) <= 1 << 15)
        r.body(n)
        x = r.b[a:r.o]
        v = lambda k: C(74, k, y + bytes([j, i]) + x, ET)
    if ty == 2: v = lambda k: prog_hash(k, y, i, j)
    if ty == 3:
        (p, h), x = r.take(2), r.body((1, 0))[0]
        need(p < 24 and h < 3)
        v = lambda k: encP(term(k, y, i, j, p, h, x[0]))
    tau = r.take((64, ET, 192, lenP(NK))[ty])
    if ty == 3:
        vals = Reader(tau).body((NK, 0))[0]
        tk = lambda k: ticket(k, y, i, j, p, h, cat(x, vals))
    return r.b[o:r.o], i, j, fp, ty, tau, v, tk

def hear(inp, msg, priv):
    try: return _hear(inp, msg, priv), b''
    except (Bad, Fail): return EMPTY
def _hear(inp, msg, priv):
    need(len(msg) == 6637 and len(priv) == 25280)
    name, (d, _, f, N, _), me, r = msg[:64], read_head(Reader(msg[6624:6636])), msg[6636], Reader(inp)
    need(me < N and r.take(65) == name + bytes([me]))
    k = {l: priv[17088 + 64 * l:17152 + 64 * l] for l in range(N) if l != me}
    fp = lambda l: prog_hash(k[l], name, me, l)[:64]
    nt = lambda dg, a, b, who: note(k[b if a == me else a], d, name, dg, a, b, who)
    def passes(i, dg):
        ok = {l for l in range(N) if r.take(ET) == (nt(dg, l, me, i) if l != me else None)}
        r.end()
        return i in ok or len(ok) > f
    kind = r.take(1)[0]
    if kind == 0:
        r.end()
        fps = b''.join(fp(l) for l in k)
        dg = C(71, b'', b'\2' + name + bytes([me]) + fps)
        return fps + b''.join(nt(dg, me, l, me) for l in k)
    if kind in (1, 3):
        st, i, j, got, ty, tau, v, tk = read_claim(r, name, N)
        dg = C(71, b'', st)
    if kind == 1:
        x = r.take(ET if ty == 3 else 0)
        r.end()
        need(i == me != j and (ty != 3 or x == tk(k[j])) and tau != v(k[j]) and got == fp(j))
        return b''.join(nt(dg, me, l, me) for l in k)
    if kind == 2:
        (i, j), dg, x = r.take(2), r.take(64), r.take(ET)
        r.end()
        need(i < N and j < N and me != i != j)
        if x != nt(dg, i, me, i): return b'\0'
        return b'\1' + (nt(dg, me, j, i) if me != j else b'')
    if kind == 3:
        need(j == me != i and passes(i, dg) and got == fp(i) and tau == v(k[i]))
        return k[i]
    need(kind == 4)
    i, dg = r.take(1)[0], r.take(64)
    need(i < N and i != me)
    return bytes([passes(i, dg)])


# ---------------------------------------------------------------- the coordinator of a phase (SPEC 8); it decodes by trying subsets
def decode(e, d, W, least):
    """e: values by place. The values at 0 and at W of polynomials of degree d that meet least or more entries, and these places."""
    for sub in itertools.combinations(sorted(e), d + 1):
        v = mat(lagm(pts(sub), (0,) + pts(W)), np.array([e[j] for j in sub]))
        at = dict(zip(W, v[1:]))
        true = [j for j in e if (at[j] == e[j]).all()]
        if len(true) >= least: return v[0], at, true
    raise Fail()

class PhaseCoord:
    """round(messages that came, ask) gives the inputs of phase by place after messages 1 and 2, and those of free after message 3;
    ask(i, entry, inp) calls a holder (unseal, check, free with bit 1). Then j is the opened challenge or 6, sig the signature or None,
    back the items that holders with a key return, named the places with a false form, entry or encrypted response, pairs (owner, peer, kind, data)."""
    def __init__(s, rl, pk, I, M, U=None, A=None, lk=None):
        s.rl, s.T, s.pk, s.I, s.p, s.M, s.r = rl, rl.T, pk, list(I[:-1]), I[-1] - 1024, M, 1
        s.U, s.A = list(s.T.W if U is None else U), list(s.T.W if A is None else A)
        s.mu, s.picks, s.j, s.sig, s.back, s.lk, s.named, s.pairs, s.keys, s.freed = H(H(pk) + M), None, None, None, [], lk, set(), [], {}, set()
        s.inp = request(s.U, s.A, I)
        s.th1, s.th = phase_th(rl.th, s.inp, M)
    def G(s, i): return [j for j in s.T.W if j != i]
    def notice(s): return bytes([s.p, 6, 0]) + bytes(lenP(NK))
    def round(s, msgs, ask):
        s.r += 1
        return (s.one, s.two, s.three)[s.r - 2]({i: m for i, m in msgs.items() if m}, ask)
    def one(s, msgs, ask):
        o = VT * (len(s.T.W) - 1)
        s.named |= {i for i, m in msgs.items() if len(m) != o + VT + lenP(NK) + ET * (len(s.T.W) - 1)}
        msgs = {i: m for i, m in msgs.items() if i not in s.named}
        s.vt = {(i, j): m[VT * n:VT * n + VT] for i, m in msgs.items() for n, j in enumerate(s.G(i))}
        inside, s.sums = {}, {}
        for i, m in msgs.items():
            opened = lambda sm: xor(m[o:], C(82, sm, s.th1 + bytes([i, 2]), len(m) - o))
            sm = xors(s.vt.get((j, i), bytes(VT)) for j in s.G(i) if j in s.U)
            if opened(sm)[:VT] != bytes(VT):
                a = ask(i, 'phase', bytes([s.p, 0]) + b''.join(s.vt.get((j, i), bytes(VT)) for j in s.G(i)))
                s.pairs += [(i, j, 'view', None) for j in msgs if a and j != i and j not in unmask(a[:16])]
                if len(a) != 16 + VT: continue
                sm = a[16:]
                if opened(sm)[:VT] != bytes(VT): s.named.add(i); continue
            inside[i], s.sums[i] = opened(sm)[VT:], sm
        s.psi, rep = s.echo(inside, NK, 'wListed')
        s.picks = picks(s.T.rho, s.mu, [s.rl.w[c % 32] for c in s.I], s.psi)
        return {i: bytes([s.p, 1]) + x + s.sums[i] for i, x in rep.items()}
    def echo(s, msgs, n, name):
        T, F, t = s.T, s.T.phase_form(n, name), {}
        for i, m in msgs.items():
            try: rd = Reader(m); t[i] = F.read_text(rd, i); rd.end()
            except Bad: t.pop(i, None); s.named.add(i)
        v, s.at, true = decode({i: x['entry'][0] for i, x in t.items()}, T.f, T.W, 2 * T.f + 1)
        s.named |= set(t) - set(true)
        s.F, s.thE, s.C = F, s.th, encV(NONE) + encE({i: vec(x) for i, x in s.at.items()}) + b'\0'
        s.th = C(66, b'', s.th + s.C + b'\0')
        return v, {i: s.C + bytes(22) + encT({j: t[j]['tags'][i] if j in true else bytes(ET) for j in s.G(i)}) for i in true}
    def two(s, msgs, ask):
        n = 2 * len(s.I)
        s.v, rep = s.echo(msgs, n, gv_name([x[3] for x in s.picks]))
        L = sorted(rep)                                     # f + 1 whole encrypted responses for each challenge, in turn
        s.lks = {i: sum(1 << g for g in range(n) if (x - g) % len(L) <= s.T.f) if s.lk is None else s.lk(i) for x, i in enumerate(L)}
        return {i: bytes([s.p, 2, s.lks[i]]) + x for i, x in rep.items()}
    def three(s, msgs, ask):
        T, n = s.T, len(s.I)
        f, w = T.f, len(T.W)
        cnt, raw, s.encresps = 1 + NK * (3 * w - 3 * f - 2), {}, {}
        for i, m in msgs.items():
            try:
                rd = Reader(m)
                raw[i] = [rd.take(lenP(cnt) + HD * (j > 0)) for j in range(n)]
                s.encresps[i] = [rd.take(ENCRESP if s.lks[i] >> g & 1 else HD) for g in range(2 * n)]
                rd.end()
            except Bad: raw.pop(i, None); s.named.add(i)
        text, prev, s.parts, s.b = {i: x[0] for i, x in raw.items()}, {i: np.zeros(NK, I64) for i in raw}, [], []
        for j in range(n):
            part = {i: decP(x, cnt) for i, x in text.items()}
            s.named |= {i for i, x in part.items() if x is None}
            part = {i: x for i, x in part.items() if x is not None}
            s.parts.append(part)
            b, _, true = decode({i: x[:1] for i, x in part.items()}, f, T.W, 2 * f + 1)
            s.named |= set(part) - set(true)
            b = int(cen(b, P)[0])
            s.b.append(b)
            need(abs(b) <= 1)
            if b == 0 and j == n - 1: break
            g, key = 2 * j + (b < 0), {}
            opens = lambda l, K: (encresp(g, K, s.encresps[l][g][:HD]) if b else shut(j + 1, K, raw[l][j + 1][:HD])) == bytes(HD)
            for l in true:
                K = s.row(l, j, part, true, ask, lambda K: opens(l, (K + prev[l]) % P))
                if K is not None: key[l] = (K + prev[l]) % P
            if b: return s.chal(g, key, ask)
            text, prev = {l: shut(j + 1, K, raw[l][j + 1])[HD:] for l, K in key.items()}, key
        s.j = 6
        return {}
    def terms(s, l, part): return {k: x[1 + NK * s.G(k).index(l):][:NK] for k, x in part.items() if k != l}
    def check_inp(s, l, j, part):
        y = s.terms(l, part)
        return bytes([s.p, 3, j]) + encP(cat(*[cat(part[k][:1], y[k]) if k in y else np.zeros(NK + 1, I64) for k in s.G(l)]))
    def row(s, l, j, part, true, ask, opens):
        """F(0) for owner l, or None."""
        f, G = s.T.f, s.G(l)
        own = part[l][1 + NK * len(G):].reshape(-1, NK)
        rA, rZ = dict(zip(G[f:], own[1:])), dict(zip(G[2 * f:], own[1 + len(G) - f:]))
        part = {k: part[k] for k in true}
        F = {k: (y + (mul(rA[k], int(part[k][0])) if k in rA else 0) + rZ.get(k, 0)) % P for k, y in s.terms(l, part).items()}
        F[l] = own[0]
        for again in (0, 1):
            try:
                K = decode(F, 2 * f, [*F], len(F))[0]
                if opens(K): return K
            except Fail: pass
            if again: break
            a = ask(l, 'phase', s.check_inp(l, j, part))
            if len(a) != ET * len(G): return None
            for x, k in enumerate(G):
                if k in F and a[ET * x:ET * x + ET] != bytes(ET):
                    s.pairs.append((l, k, 'term', (j, cat(part[k][:1], s.terms(l, part)[k]), a[ET * x:ET * x + ET])))
                    del F[k]
        if len(F) > 2 * f: s.named.add(l)
    def chal(s, g, key, ask):
        s.j, s.keys, s.back, z = g, key, [c + 32 for c in s.I[g // 2 + 1:] if c + 32 < 1024], {}
        inp = lambda l, bit: bytes([s.p, g, bit]) + encP(key[l])
        for l in sorted(key, key=lambda l: -len(s.encresps[l][g])):
            x = s.encresps[l][g]
            if len(x) == HD: x = ask(l, 'free', inp(l, 1)); s.freed.add(l)
            x = decQ(encresp(g, key[l], x)[HD:], 1280) if len(x) == ENCRESP else None
            if x is None: continue
            for sub in itertools.combinations(sorted(z), s.T.f):
                s.assemble(g, fit({i: vec(q=z.get(i, x)) for i in (*sub, l)}, sorted((*sub, l)), s.T.f, m=1))
                if s.sig or s.hints < 200: break            # a true z with too many hints gives no signature
            else:
                z[l] = x
                continue
            break
        return {l: inp(l, 0) for l in key if l not in s.freed}
    def assemble(s, j, z):
        rho, t1 = s.pk[:32], mldsa.unpack(10, s.pk[32:])
        k, w1, ct, c, d = s.picks[j]
        z = cen(z + s.rl.ypub[s.I[j // 2] % 32][:1280] + d + mldsa.offset(k), Q)
        h = mldsa.decompose((mldsa.mul_a(rho, z) - mldsa.mul_c(c, t1 << 13)) % Q)[0] != w1
        s.hints = int(h.sum())
        if h.sum() <= 55 and (np.abs(z) < (1 << 19) - 196).all():
            sig = mldsa.sig_encode(ct, z, h)
            if verify(s.pk, s.mu, sig): s.sig = sig

def verify(pk, mu, sig):
    if len(sig) != 3309: return False
    ct, z, y = sig[:48], (1 << 19) - mldsa.unpack(20, sig[48:3248]), sig[3248:]
    if sorted(y[55:]) != list(y[55:]) or y[-1] > 55: return False
    h, o = np.zeros(1536, bool), 0
    for i in range(6):
        for n in range(o, y[55 + i]): h[256 * i + y[n]] = True
        o = y[55 + i]
    if mldsa.sig_encode(ct, z, h) != sig: return False      # one encoding for each hint
    w = (mldsa.mul_a(pk[:32], z) - mldsa.mul_c(mldsa.sample_in_ball(ct), mldsa.unpack(10, pk[32:]) << 13)) % Q
    return bool((np.abs(z) < (1 << 19) - 196).all()) and H(mu + mldsa.pack(4, mldsa.use_hint(h, w)))[:48] == ct

def online(s, ps, rl, I, M, U=None, A=None, lk=None, silent={}, tamper=None, watch=None):
    """One phase on the items I; gives the coordinator of the phase. silent[i] = r: holder i is not called for message r and later ones.
    tamper(r, messages, coord) and watch(r, replies, coord) may change messages r and their replies in place.
    All that began and hold no key get the notice; items return at the coordinator only if all holders took a key."""
    pr = PhaseCoord(rl, ps[rl.T.W[0]].pk, I, M, U, A, lk)
    rl.unused -= set(I)
    on = lambda r, G: [i for i in G if silent.get(i, 9) > r]
    ask = lambda i, e, x: s.call(ps[i], e, x)[0] if on(pr.r - (pr.r == 4), [i]) else b''
    msgs = {i: s.call(ps[i], 'begin' if i in pr.A else 'assist', pr.inp, M)[0] for i in on(1, rl.T.W)}
    began, rep = [i for i in msgs if msgs[i]], {}
    for r in (1, 2, 3):
        if tamper: tamper(r, msgs, pr)
        try: rep = pr.round(msgs, ask)
        except (Fail, Bad): rep = {}; break
        if watch: watch(r, rep, pr)
        if r < 3: msgs = {i: s.call(ps[i], 'phase', rep[i])[0] for i in on(r + 1, rep)}
        if pr.picks is None: rep = {}; break
    for i in began:
        if i not in pr.freed: s.call(ps[i], 'free', rep.get(i, pr.notice()))
    if set(rep) | pr.freed == set(rl.T.W): rl.unused |= set(pr.back)
    return pr
def next_codes(rl, n):
    """Up to n items, the most often reclaimed first, and the least phase number; None if the batch is spent."""
    a, p = sorted((c for c in rl.unused if c < 1024), reverse=True)[:n], sorted(c for c in rl.unused if c >= 1024)
    return sorted(a) + p[:1] if a and p else None
World.online = online


# ---------------------------------------------------------------- sizes, forms and the coordinator of a packed batch (SPEC 7)
def packed_sizes(s):
    K, kp, f, m = s.K, s.kappa, s.f, len(s.S)
    s.sl, s.fb, s.c, s.G, s.wd = (0,) + tuple(128 + h for h in range(1, kp)), f + kp - 1, ceil(256, kp), ceil(s.nt, kp), m - f
    c, G, wd = s.c, s.G, s.wd
    s.b = b = 11 * c * K
    s.R, s.Ka, s.Kc = 4128 * c + 356 * G, 8, 40
    s.nmx, s.nun = c * ceil(352, wd), ceil(440 * c + 246 * G, wd)
    s.zr = dict(zip(range(3, 12), [s.R, 3 * b + 356 * G] + [n * G for n in (159, 187, 830, 66, 30, 14, 2)]))
    s.st = {n: sum(s.zr[k] for k in range(3, n)) for n in range(3, 13)}
    s.nzr, s.M, s.rounds = ceil(s.st[12], wd), max(17056 * c + 5058 * G + 99043, 235224), 20
    s.M1, s.M2 = folds(s.M)
    s.deals = [(s.S, s.fb, 0, 0, wd * s.nmx + s.R + 3 * b + 1642 * G + 3 * DP),
               (s.W, f, 1, 0, wd * kp * s.nun + 2816 + 648 * K + s.X + DP * (5 + 2 * s.M1 + 2 * s.M2)), (s.W, f, 1, 1, 2816 * s.Kc + 2 * DQ)]
    p = np.arange(b)
    v, t = p // c // 11, p // c % 11
    n = np.where(t < 5, 4, 9)[:, None]
    src = lambda e: c * ((129 * v + np.where(t < 5, 9 * t, 45 + 14 * (t - 5)))[:, None] + e) + (p % c)[:, None]
    e9 = np.arange(9)[None]
    s.src9, s.src4, s.src1 = src(np.where(e9 < n, e9, 0)), src(n + np.arange(4)[None]), src(n + 4)[:, 0]
    s.wa, s.wr = (np.array([quarter(x), quarter(y)], dtype=I64)[(t >= 5).astype(int)] for x, y in ((A1, A2), (R1, R2)))
def rank(s, side, j, n): return np.resize((side.index(j) - np.arange(len(side))) % len(side), n)
@functools.lru_cache(128)
def corrected(s, n, i):
    """Rows by place of the side, columns by dealing: does i correct?"""
    side, deg, _, _, cnt = s.deals[n]
    nd, op = ceil(cnt, s.wd), len(side) - deg - 1
    rk = np.array([s.rank(side, j, nd) for j in side])
    m = rk < op
    if i in side:
        x = side.index(i)
        m &= ~((rk == 0) & (rk[x] >= op)[None])
        m[x] = False
    return m
def given(s, n, j):
    side, deg, _, _, cnt = s.deals[n]
    return np.repeat(s.rank(side, j, ceil(cnt, s.wd)) < len(side) - deg - 1, s.wd)[:cnt]
def crd(s, v):
    n = np.arange(2816)[None]
    return s.c * (11 * v[:, None] + n // 256) + n % 256 % s.c, np.broadcast_to(n % 256 // s.c, (len(v), 2816))
def un(s, n, h): return s.wd * (s.kappa * (n // s.wd) + h) + n % s.wd
def mx(s):
    p = np.arange(s.b)
    u = p // s.c
    return s.wd * (s.c * (u // s.wd) + p % s.c) + u % s.wd
def units(s, o, scale):
    """o holds rows c u + r and columns h; H256 times scale on the first 256 of the entries c h + r of each unit u."""
    e = o.reshape(-1, s.c, s.kappa).transpose(0, 2, 1).reshape(-1, s.c * s.kappa).copy()
    e[:, :256] = mul(hadamard(np.ascontiguousarray(e[:, :256]), P), scale)
    return e.reshape(-1, s.kappa, s.c).transpose(0, 2, 1).reshape(-1, s.kappa)
def mask_at(s, r, live):
    rest, c11 = s.wd * (s.nmx + s.nun) + s.st[r] + np.arange(s.zr[r]), 11 * s.c
    if r == 5: return cat(s.mx(), rest)
    if r == 6: return cat(s.wd * s.nmx + c11 * arr(live)[np.arange(s.b) // c11] + np.arange(s.b) % c11, rest)
    if r == 11: return cat(rest, s.wd * s.nmx + c11 * s.Kc + np.arange(246 * s.G))
    return rest
def back(s, r): return {3: 2 * s.R, 5: s.b + s.zr[5]}.get(r, s.zr[r])
def packed_form(s, r, F):
    S, W, D, f = s.S, s.W, s.D, s.f
    if r == 2:
        cn = lambda n, i: int(s.corrected(n, i).sum())
        F.give = {i: (cn(0, i) + cn(1, i) + (s.nmx + s.nun + s.nzr) * (s.kappa - 1), cn(2, i)) for i in S}
        F.gS = {j: int(s.given(0, j).sum()) for j in S}
        F.gW = {j: (int(s.given(1, j).sum()), int(s.given(2, j).sum())) for j in W}
    if 3 <= r <= 11: F.give = {i: (s.zr[r] + {5: s.b, 6: s.b, 11: 246 * s.G}.get(r, 0), 0) for i in S}
    if 3 <= r <= 10: F.gS = {j: int((s.rank(S, j, s.back(r)) >= f).sum()) for j in S}
    if r in (2, 3): F.word = (1,)
    if r == 3: F.put('echo', 'dealt', S, W); F.tell = {i: (0, 2816 * s.Kc) for i in D}
    if r == 4: F.tell, F.seeds = {i: (40, 40) for i in W}, {i: s.Ka for i in D}
    if r == 6: F.gW = {j: (int((s.rank(W, j, s.b * s.kappa) >= f).sum()), 0) for j in W}
    if r == 7: F.sum, F.word = {i: (648 * s.K, 0) for i in D}, (2, 1536 * s.K)
    if r == 11: F.put('echo', 'held', S, W); F.word = (3, 248 * s.G * s.kappa)
    if r in (12, 14, 16): F.put('list', None, D, S, (2 * DP, DQ) if r == 12 else (DP, 0))
    if r in (13, 15): F.sum = {i: (2 * DP * (s.M1 - 1) if r == 13 else 2 * DP * s.M2, 0) for i in S}
    if r == 17: F.put('echo', 'gate', S, W, lambda j: (7 * DP, DQ) if j in W else (3 * DP, 0))
    if r == 18: F.put('echo', 'locked', S, W); F.last = S[s.w:]
    if r >= 19:
        F.G = F.list = W
        s.load_form(r - 19, F)
    return F
for _f in (packed_sizes, rank, corrected, given, crd, un, mx, units, mask_at, back, packed_form): setattr(Task, _f.__name__, _f)

def give_back(T, side, at, o):
    """o holds a row of values at the points at for each polynomial u; its values at the places of rank f and above."""
    n, m = len(o), len(side)
    val = np.zeros((m, n), I64)
    for u in range(min(m, n)):
        zero = tuple(pt(side[(u + k) % m]) for k in range(T.f))
        val[:, u::m] = mat(lagm(at + zero, pts(side))[:, :len(at)], o[u::m].T)
    return {j: val[x][T.rank(side, j, n) >= T.f] for x, j in enumerate(side)}

def coord_packed(s, r, F, t, x):
    T = s.T
    S, W, b = T.S, T.W, T.b
    if r == 2:
        o, got = {i: [0, 0] for i in S}, []
        for n, (side, deg, lab, m, cnt) in enumerate(T.deals):
            p, cor = Q if m else P, np.zeros((len(side), len(S), ceil(cnt, T.wd)), I64)
            for y, i in enumerate(S):
                mask = T.corrected(n, i)
                k = int(mask.sum())
                a = np.zeros(mask.shape, I64)
                a[mask] = t[i]['give'][m][o[i][m]:o[i][m] + k]
                cor[:, y], o[i][m] = a, o[i][m] + k
            got.append({j: Proc.spread_rows(None, cor[y], T.wd, cnt, p, S)[T.given(n, j)] for y, j in enumerate(side)})
        x['gS'], x['gW'] = got[0], {j: (got[1][j], got[2][j]) for j in W}
        z = np.array([t[i]['give'][0][o[i][0]:].reshape(T.nmx + T.nun + T.nzr, T.kappa - 1) for i in S])
        n = T.wd * z.shape[1]
        s.off = np.array([np.zeros(n, I64)] + [Proc.spread_rows(None, z[:, :, h], T.wd, n, P, S) for h in range(T.kappa - 1)])
    if not 3 <= r <= 11: return
    o = ((mat(lagm(pts(S), T.sl), np.array([t[i]['give'][0] for i in S])) + s.off[:, T.mask_at(r, getattr(s, 'live', None))]) % P).T
    if r == 3:
        roots = vsqrt(arr(o))
        need(roots is not None)
        o = cat(roots, vinv(roots, P)).reshape(-1, T.kappa)
    if r == 5: o = np.concatenate([T.units(o[:b], 1), o[b:]])
    if r == 6:
        x['gW'] = {j: vec(v) for j, v in give_back(T, W, (0,), o[:b].reshape(-1, 1)).items()}
        s.public(o[:b][T.crd(np.arange(T.K))])
        o = o[b:]
    if r == 7: x['word'] = (2, arr(s.wpub))
    if r == 11:
        x['word'] = (3, arr(o))
        a = np.arange(T.nt)
        s.bits = o[:2 * T.G].reshape(T.G, 2, -1)[a // T.kappa, :, a % T.kappa]
    else: x['gS'] = give_back(T, S, T.sl, np.ascontiguousarray(o))
Coord.packed = coord_packed

class Backend:
    def proc(s): return Proc()


def run(kind, par, seed):
    """kind: keygen, plain, packed (each with online phases until nonces or kits run out) or reshare.
    par: T, f, N, b; kappa, w, S; new = (T, f, N, b); committee (else a key is made first); messages; path of the trace.
    Gives a dict with the committee, the processes, the coordinator and the signatures as (pk, M', sig)."""
    w = World(seed, par.get('path'))
    c, out = par.get('committee'), dict(sigs=[], ends=[])
    if c is None:
        c = w.committee(par.get('d', 1), par['T'], par['f'], par['N'], par['b'])
        out['procs'], out['coord'] = w.keygen(c)
    S = list(par.get('S') or range(c['head'][3]))
    if kind == 'reshare':
        new = w.committee(c['head'][0] + 1, *par['new'])
        out['procs'], out['coord'] = w.reshare(c, S, new)
        c = new
    if kind == 'packed':
        ps, rl = out['procs'], out['coord'] = w.batch(c, S, par['kappa'], par['w'])
        assert rl, 'batch failed at round %s' % getattr(w, 'failed', None)
        p = ps[rl.T.W[0]]
        sizes = par.get('sizes', (3, 3, 2, 3, 1))
        for n in range(32):
            I = next_codes(rl, sizes[n % len(sizes)])
            if I is None: break
            M = par.get('messages', [b'\0\0first', b'\0\3ctxsecond', b'\0\0'])[n % 3]
            pr = w.online(ps, rl, I, M)
            end = pr.r
            assert all(ps[i].unused == rl.unused for i in rl.T.W)
            out['ends'].append((I, end, pr.j, pr.sig is not None, getattr(pr, 'hints', None)))
            if pr.sig: out['sigs'].append((p.pk, M, pr.sig))
    w.close()
    out.update(committee=c, world=w)
    return out
