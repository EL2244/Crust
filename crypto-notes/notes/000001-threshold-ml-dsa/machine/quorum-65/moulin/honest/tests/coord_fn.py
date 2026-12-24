"""A port of Honest/Eng.lean and Coordinator.lean, definition by definition. Names are those of Lean.
Only arithmetic, hashes and encoders of vectors come from ref/; nothing of its tasks, forms or coordinator is used."""
import os, sys, functools, collections
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'ref'))
from moulin import C, H, le, num, xor, mldsa
from num import P, Q, I64, mul, mat, vsum, lagm, powers, vsqrt, vinv, hadamard, encP, decP, encQ, decQ, lenP
Z = np.zeros(0, I64); NIL = (Z, Z); cdiv = lambda a, b: (a + b - 1) // b; pt = lambda j: j % 128 + 1
sl = lambda h: 0 if h == 0 else 128 + h
groups = lambda f, n: (n + f) // (f + 1)
cut = lambda b, o, n: b[o:o + n]
def xorB(a, b): n = min(len(a), len(b)); return xor(a[:n], b[:n])
def sumOf(l): return functools.reduce(lambda a, x: xorB(x, a), reversed(l), bytes(64))
def getD(a, n): o = np.zeros(n, I64); k = min(n, len(a)); o[:k] = a[:k]; return o          # the first n values of (a.getD . 0)
def interp(xs, rows, ys, p): return mat(lagm(tuple(xs), tuple(ys), p), np.array(rows, dtype=I64).reshape(len(xs), -1), p)
# ---- Enc
body = lambda v: encP(v[0]) + encQ(v[1])
encV = lambda v: le(4, len(v[0])) + le(4, len(v[1])) + body(v)
def encE(e): l = [j for j in range(256) if len(e(j)[0]) or len(e(j)[1])]; return le(2, len(l)) + b''.join(bytes([j]) + encV(e(j)) for j in l)
def encW(w):
    if w[0] == 'salt': return b'\1' + w[1]
    if w[0] == 'wrnd': return b'\2' + le(4, len(w[1])) + encQ(w[1])
    if w[0] == 'vals': return b'\3' + le(4, len(w[1])) + encP(w[1])
    return b'\0'
encC = lambda c: encV(c['sum']) + encE(c['ents']) + encW(c['word'])
def encT(t): l = [j for j in range(256) if t(j)]; return le(2, len(l)) + b''.join(bytes([j]) + t(j) for j in l)
encR = lambda v, t: encE(v['plain']) + encE(v['kept']) + encE(v['sym']) + encV((v['gS'], Z)) + encV(v['gW']) + encT(t)
def wire(roots, c, v, t, s, rc):
    if roots: c = dict(c, sum=(lowRoot(c['sum'][0]), c['sum'][1]))
    return encC(c) + encR(v, t) + s + b''.join(rc)
def lowRoot(y):
    r = vsqrt(y)
    if r is not None: return r
    return np.array([(lambda x: 0 if x is None else x[0])(vsqrt(np.array([v], I64))) if v else 0 for v in y], I64)
# ---- V_Index, Types, Pack, Pre, RParty
class Task:
    def __init__(T, m, f, kap, w):
        T.m, T.f, T.kap, T.w, T.K = m, f, kap, w, 32
        T.fb, T.c, T.G, T.wd = f + kap - 1, cdiv(256, kap), cdiv(80, kap), m - f
        T.b, T.R, T.Ka = 11 * T.c * T.K, 4128 * T.c + 356 * T.G, max(4, T.K // 4); T.Kc = T.K + T.Ka
        T.nmx, T.nun = T.c * cdiv(11 * T.K, T.wd), cdiv(11 * T.c * T.Kc + 246 * T.G, T.wd)
        T.nzr = cdiv(T.st(12), T.wd); T.nD = T.nmx + T.nun + T.nzr
        T.M = max(17056 * T.c + 5058 * T.G + 99043, 235224); T.M1 = 972; T.M2 = cdiv(T.M, 972)
        T.n0 = T.wd * T.nmx + T.R + (3 * T.b + 1642 * T.G) + 36
        T.n1 = T.wd * kap * T.nun + 2816 + 648 * T.K + 24 * 10 + 12 * (4 + (2 * T.M1 - 2) + 2 + 2 * T.M2 + 1)
        T.n2 = 2816 * T.Kc + 64
    def zr(T, n): return {3: T.R, 4: 3 * T.b + 356 * T.G, 5: 159 * T.G, 6: 187 * T.G, 7: 830 * T.G, 8: 66 * T.G, 9: 30 * T.G, 10: 14 * T.G, 11: 2 * T.G}.get(n, 0)
    def st(T, n): return sum(T.zr(k) for k in range(n))
    def cnt(T, n): return {3: T.R, 4: T.zr(4), 5: T.b + 159 * T.G, 6: T.b + 187 * T.G, 7: 830 * T.G, 8: 66 * T.G, 9: 30 * T.G, 10: 14 * T.G, 11: 248 * T.G}.get(n, 0)
    def crd(T, v, g): return T.c * (11 * v + g // 256) + g % 256 % T.c, g % 256 // T.c
    def mx(T, p): return T.wd * (T.c * (p // T.c // T.wd) + p % T.c) + p // T.c % T.wd
    def maskNo(T, live, n, j):
        rest = T.wd * (T.nmx + T.nun) + T.st(n) + (np.maximum(j - T.b, 0) if n in (5, 6) else j)
        if n == 5: return np.where(j < T.b, T.mx(j), rest)
        if n == 6: return np.where(j < T.b, T.wd * T.nmx + 11 * T.c * live[np.minimum(j // (11 * T.c), 31)] + j % (11 * T.c), rest)
        if n == 11: return np.where(2 * T.G <= j, T.wd * T.nmx + 11 * T.c * T.Kc + j - 2 * T.G, rest)
        return rest
rank = lambda m, j, i: (j + (m - i % m)) % m
def openSet(G, dg, i): return [G[(i + t) % len(G)] for t in range(len(G) - dg - 1)]
def corrSet(G, B, i): return ([j for j in B if j != i] if i in B else B[1:]) if i in G else B
class Par:
    def __init__(R, kind, K, f, f2, S, N, kap):
        R.kind, R.K, R.f, R.f2, R.S, R.N, R.kap = kind, K, f, f2, S, N, kap
        R.places = S + N; R.pk = kind == 'batch' and kap != 0
        R.D = S if kind == 'reshare' else S[:2 * f + 1]; R.wd = len(R.D) - f
        R.task = Task(len(R.places), f, kap, len(S)) if R.pk else None
        R.lens = [18728, 9364, 4938, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2]
        R.k = 10 if R.pk else len(R.lens) + 1; R.M2 = 329; R.c1 = 18728 + 9186 + 12 * (4 + 2 * 972 + 2 * R.M2)
    def cntP(R, kept): return (2960 if kept else 32) if R.kind == 'reshare' else 3241 + 12 if kept else R.c1
    def cntQ(R, kept): return (1312 if kept else 64) if R.kind == 'reshare' else 2902 + 32 if kept else 32
    def recv(R, kept): return (R.N if kept else R.S) if R.kind == 'reshare' else R.S if kept else R.D
    def seeded(R, kept, i):
        nw = R.kind == 'reshare' and kept; L = R.N if nw else R.D; d = R.D.index(i)
        return [L[(d + 1 + t) % len(L)] for t in range((R.f2 if nw else R.f) + 1)]
    def Sends(R, kept, i, j): return i in R.D and j in R.recv(kept) and j != i and j not in R.seeded(kept, i)
    def lst(R, r):
        c = lambda n: (lambda i: n)
        if R.pk:
            if r in (1, 9, 16): return (True, R.places, R.S, c((0, 0)))
            if r == 10: return (False, R.D, [], c((24, 32)))
            if r in (12, 14): return (False, R.D, [], c((12, 0)))
            if r == 15: return (True, R.places, R.S, lambda i: (84, 32) if i in R.S else (36, 0))
            return None
        if r == 1: return (True, R.places, R.places, c((0, 0)))
        if R.kind == 'reshare': return (True, R.S, R.places, c((16, 32))) if r == 3 else (True, R.places, R.N, c((16, 32))) if r == 4 else None
        if r == R.k: return (False, R.D, [], c((12, 32)))
        if r in (R.k + 2, R.k + 4): return (False, R.D, [], c((12, 0)))
        if r == R.k + 5: return (True, R.S, R.S, lambda i: (60 if i in R.D else 12, 32))
        if r == R.k + 6: return (True, R.S, R.S, c((0, 0)))
        return None
    def sumLen(R, r):
        if R.kind == 'reshare': return (2960, 1312) if r == 2 else (0, 0)
        if R.pk: T = R.task; return (648 * T.K if r == 5 else 12 * (2 * T.M1 - 2) if r == 11 else 24 * T.M2 if r == 13 else 0, 0)
        if 1 <= r < R.k: return (R.lens[r - 1], 0)
        return (12 * (2 * 972 - 2), 0) if r == R.k + 1 else (24 * R.M2, 0) if r == R.k + 3 else (0, 0)
    def stop(R, i): return (4 if i in R.S else 5) if R.kind == 'reshare' else R.k + 6 if R.pk and i not in R.S else R.k + 7
    def keeps(R, i): return (R.kind != 'reshare' or i not in R.S) and not (R.pk and i not in R.S)
    def toS(R, n): T = R.task; return 2 * T.R if n == 3 else T.cnt(6) - T.b if n == 6 else T.cnt(n) if 4 <= n <= 10 else 0
    def toW(R, n): return R.kap * R.task.b if n == 6 else 0
    def live(R, cs):
        w = cs[1]['word'] if len(cs) > 1 else ('none',); aud = w[2] if w[0] == 'draw' and len(w[2]) == R.task.Ka else []
        return getD(np.array([c for c in range(R.task.Kc) if c not in aud], I64), 32)
    def valid(R, cs):                                                           # cand, candP, valid
        o = getD(cs[9]['word'][1], R.kap * (2 * (80 // R.kap) + 2)); return [a for a in range(80) if o[R.kap * 2 * (a // R.kap) + a % R.kap] == 1 == o[R.kap * (2 * (a // R.kap) + 1) + a % R.kap]]
def keyPlaces(R, i): return [] if R.kind == 'batch' else [j for j in R.S if j != i] if R.kind == 'keygen' else R.N if i in R.S else [j for j in R.places if j != i]
def listed(R, n): return R.S if R.kind == 'batch' and R.k + 8 < n else R.places
def peers(R, i, n): return [j for j in (R.N if R.kind == 'reshare' and n == 7 else listed(R, n)) if j != i]
def piecePlan(R, i, r, kept, j): return (cdiv(R.cntP(kept), R.wd), cdiv(R.cntQ(kept), R.wd)) if r == 0 and not R.pk and R.Sends(kept, j, i) else (0, 0)
def auditOf(Ka, n, salt, b):
    left, pos = list(range(n)), 0
    for _ in range(Ka):
        for fuel in range(1026):
            v = b[pos] % 2 ** len(left).bit_length(); pos += 1
            if v < len(left): break
        else: return ('none',)
        del left[v]
    return ('draw', salt, [c for c in range(n) if c not in left])
def syms(f, v, j):
    def one(x, p): g = groups(f, len(x)); return mat(powers(pt(j), f + 1, p), getD(x, g * (f + 1)).reshape(g, f + 1).T, p)[0] if g else Z
    return one(v[0], P), one(v[1], Q)
def roundL(x): return np.array([(2 * (Q * ((486 if n % 2816 < 1280 else 108) * int(v) % P)) + P) // (2 * P) % Q for n, v in enumerate(x)], I64)
# ---- Eng
MNIL = dict(sum=NIL, ent=NIL, tell=NIL, give=NIL, plain={}, kept={})
def sumV(G, ln, x): return tuple(vsum([getD(x(i)[m], ln[m]) for i in G], p) if ln[m] else Z for m, p in ((0, P), (1, Q)))
@functools.lru_cache(None)
def corrIx(G, dg, wd, cnt, i):
    """By place j of G: which dealings i corrects, and the place of (j, dealing) in the list."""
    G = list(G); nd = cdiv(cnt, wd); out, o = {}, 0
    for j in G:
        on = np.resize(np.array([j in corrSet(G, openSet(G, dg, u), i) for u in range(len(G))]), nd)
        out[j] = (on, o + np.cumsum(on) - on); o += int(on.sum())
    return out, o
def sums(p, S, G, dg, wd, cnt, x, j):
    if j not in G: return Z
    nd = cdiv(cnt, wd); rows = []
    for i in S: on, ix = corrIx(tuple(G), dg, wd, cnt, i)[0][j]; xi = np.append(x(i), 0); rows.append(np.where(on, xi[np.minimum(ix, len(xi) - 1)], 0))
    full = mat(np.array([powers(pt(i), wd, p) for i in S]).T, np.array(rows), p).T.reshape(-1)[:cnt]
    summed = np.repeat(np.resize(np.array([j in openSet(G, dg, u) for u in range(len(G))]), nd), wd)[:cnt]
    return full[summed]
def back(G, f, k, cnt, val, j):
    m, out, me = len(G), np.zeros(cnt, I64), G.index(j)
    for u in range(min(m, cnt)):
        zs = [pt(i) for i in G if rank(m, G.index(i), u) < f]
        if f <= rank(m, me, u): out[u::m] = mat(lagm(tuple(zs + [sl(h) for h in range(k)]), (pt(j),))[:, len(zs):], val[u:cnt:m].T)[0]
    return out[f <= rank(m, me, np.arange(cnt))]
len0 = lambda R, i: corrIx(tuple(R.places), R.task.fb, R.task.wd, R.task.n0, i)[1]
len1 = lambda R, i: corrIx(tuple(R.S), R.f, R.task.wd, R.task.n1, i)[1]
class Eng:
    """com and prv on cs and h; off and opened are kept once computed."""
    def __init__(s, R, rho): s.R, s.rho, s.offs, s.op = R, rho, None, {}
    def off(s, h):
        if s.offs is None:
            R, T = s.R, s.R.task; n = (R.kap - 1) * T.nD
            a = np.zeros((T.wd, 0), I64) if n == 0 else mat(np.array([powers(pt(i), T.wd) for i in R.places]).T, np.array([getD(h[0][i]['give'][0][len0(R, i) + len1(R, i):], n) for i in R.places]))
            s.offs = np.zeros((T.nD * T.wd, R.kap), I64); s.offs[:, 1:] = a.reshape(T.wd, T.nD, R.kap - 1).transpose(1, 0, 2).reshape(T.nD * T.wd, R.kap - 1)
        return s.offs
    def opened(s, cs, h, n):
        if n not in s.op:
            R, T = s.R, s.R.task; c = T.cnt(n)
            v = interp([pt(i) for i in R.places], [getD(h[n - 2][i]['give'][0], c) for i in R.places], [sl(g) for g in range(R.kap)], P).T
            s.op[n] = (v + s.off(h)[T.maskNo(R.live(cs), n, np.arange(c))]) % P
        return s.op[n]
    def valS(s, cs, h, n):
        R, T = s.R, s.R.task; o = s.opened(cs, h, n)
        if n == 3: r = lowRoot(o.reshape(-1)); return np.concatenate([r, vinv(r, P)]).reshape(-1, R.kap)
        if n == 5:
            e = np.arange(T.c * R.kap); a = o[T.c * np.arange(T.b // T.c)[:, None] + e % T.c, e // T.c].copy()
            a[:, :256] = hadamard(np.ascontiguousarray(a[:, :256]), P); u = np.arange(T.b)[:, None]
            return np.concatenate([a[u // T.c, T.c * np.arange(R.kap)[None] + u % T.c], o[T.b:]])
        return o[T.b:] if n == 6 else o
    def ypub(s, cs, h):
        if 'y' not in s.op:
            R, T = s.R, s.R.task; t = vsum([getD(h[1][i]['tell'][1], 2816 * T.Kc) for i in R.D], Q).reshape(-1, 2816)
            a, b = T.crd(np.arange(32)[:, None], np.arange(2816)[None])
            s.op['y'] = (t[R.live(cs)] + roundL(s.opened(cs, h, 6)[a, np.broadcast_to(b, a.shape)].reshape(-1)).reshape(32, 2816)) % Q
        return s.op['y']
    def wpubs(s, cs, h): return np.concatenate([mldsa.img(s.rho, y) for y in s.ypub(cs, h)])
    def com(s, cs, h, wd):
        R, r, m = s.R, len(h) - 1, h[-1]; L = R.lst(r)
        word = ('none',) if not R.pk else wd(r) if r <= 1 else ('wrnd', s.wpubs(cs, h)) if r == 5 else ('vals', s.opened(cs, h, 11).reshape(-1)) if r == 9 else ('none',)
        return dict(sum=sumV(R.places, R.sumLen(r), lambda i: m[i]['sum']), ents=lambda i: m[i]['ent'] if L and i in L[1] else NIL, word=word)
    def prv(s, cs, h, j):
        R, r, m, T = s.R, len(h) - 1, h[-1], s.R.task; gS, gW = Z, NIL
        if R.pk and r == 0:
            gS = sums(P, R.places, R.places, T.fb, T.wd, T.n0, lambda i: h[0][i]['give'][0], j)
            gW = (sums(P, R.places, R.S, R.f, T.wd, T.n1, lambda i: h[0][i]['give'][0][len0(R, i):], j), sums(Q, R.places, R.S, R.f, T.wd, T.n2, lambda i: h[0][i]['give'][1], j))
        elif R.pk:
            if R.toS(r + 2):
                if ('v', r) not in s.op: s.op['v', r] = s.valS(cs, h, r + 2)
                gS = back(R.places, R.f, R.kap, R.toS(r + 2), s.op['v', r], j)
            if j in R.S and R.toW(r + 2): gW = (back(R.S, R.f, 1, R.toW(r + 2), s.opened(cs, h, 6)[:T.b].reshape(-1, 1), j), Z)
        return dict(plain=lambda i: m[i]['plain'].get(j, NIL), kept=lambda i: m[i]['kept'].get(j, NIL), sym=lambda i: NIL, gS=gS, gW=gW)
def Sends(R, r, i): return i in R.places and (r < R.stop(i) or (r == R.stop(i) and not R.keeps(i)))
# ---- Coordinator
O = (0, 0)
def Form(**k): return dict(dict(keys=0, sum=O, ent=O, tell=O, give=O, plain=lambda j: O, kept=lambda j: O, to=[]), **k)
TNIL = dict(keys=[], m=MNIL, tags={})
def read(F, b):
    o = 64 * F['keys']; keys = [cut(b, 64 * k, 64) for k in range(F['keys'])]; m = dict(plain={}, kept={})
    def vec(n):
        nonlocal o
        e = o + lenP(n[0]) + 3 * n[1]
        if e > len(b): raise ValueError
        v = (decP(b[o:o + lenP(n[0])], n[0]) if n[0] else Z, decQ(b[o + lenP(n[0]):e], n[1]) if n[1] else Z); 
        if v[0] is None or v[1] is None or body(v) != b[o:e]: raise ValueError
        o = e; return v
    try:
        for k in ('sum', 'ent', 'tell', 'give'): m[k] = vec(F[k])
        for j in range(256):
            for k in ('plain', 'kept'):
                if F[k](j) != O: m[k][j] = vec(F[k](j))
        if o + 32 * len(F['to']) > len(b): raise ValueError
    except ValueError: return TNIL
    return dict(keys=keys, m=m, tags={j: cut(b, o + 32 * n, 32) for n, j in enumerate(F['to'])})
def runForm(R, r, i):
    T, L = R.task, R.lst(r)
    return Form(keys=T.Ka if R.pk and r == 2 and i in R.D else 0,
        sum=R.sumLen(r) if i in (R.places if R.pk and r != 5 else R.D) else O,
        ent=L[3](i) if L and i in L[1] else O,
        tell=(0, 2816 * T.Kc) if R.pk and r == 1 and i in R.D else (40, 40) if R.pk and r == 2 and i in R.S else O,
        give=O if not R.pk or 9 < r else (T.cnt(r + 2), 0) if r != 0 else
            (len0(R, i) + len1(R, i) + T.nD * (R.kap - 1), corrIx(tuple(R.S), R.f, T.wd, T.n2, i)[1]),
        plain=lambda j: piecePlan(R, j, r, False, i), kept=lambda j: piecePlan(R, j, r, True, i),
        to=[j for j in L[2] if j != i] if L and L[0] and i in L[1] else [])
inner = lambda R: 5 if R.kind == 'reshare' else R.k + 7
rounds = lambda R: dict(keygen=28, batch=20, reshare=7)[R.kind]
grp = lambda R: R.N if R.kind == 'reshare' else R.S
dg = lambda R: R.f2 if R.kind == 'reshare' else R.f
def post(R, e):
    if R.kind == 'keygen' and e < 4: return [('sum', 2902, 2902), ('echo', 12, 0), ('spread', 0, 1536), ('echo', 88, groups(R.f, 1536) + 86)][e]
    if R.kind == 'batch': return ('spread', 2816, 1536 * R.K) if e == 0 else ('echo', groups(R.f, 2816), groups(R.f, 1536 * R.K))
    return ('echo', 0, 0)
def postForm(G, x, i): return Form(sum=x[1:]) if x[0] == 'sum' else Form(ent=x[1:], to=[j for j in G if j != i])
noPriv = dict(plain=lambda i: NIL, kept=lambda i: NIL, sym=lambda i: NIL, gS=Z, gW=NIL)
def postCom(G, x, m): return dict(sum=sumV(G, x[1:], lambda i: m[i]['sum']) if x[0] == 'sum' else NIL, ents=lambda i: m[i]['ent'] if x[0] == 'echo' and i in G else NIL, word=('none',))
def postPrv(G, f, x, m, j):
    d = {i: syms(f, m[i]['ent'], j) for i in G if x[0] == 'spread' and i != j}; return dict(noPriv, sym=lambda i: d.get(i, NIL))
def Speaks(R, n, i): return Sends(R, max(n - 2, 0), i) if n < inner(R) + 2 else i in grp(R)
def Goes(R, n, i): return (R.kind == 'reshare' and n == 6 and i in R.S) or (R.kind == 'batch' and n == 18 and i not in R.S)
def Hears(R, n, i): return Speaks(R, n, i) and not Goes(R, n, i)
def sumFor(G, b, j): return sumOf([cut(b[i], 64 * G(i).index(j), 64) for i in G(j)])
def inside(G, b, th, w, skip, i):
    c = b[i][64 * len(G(i)) + skip:]; return xorB(c, C(82, sumFor(G, b, i), th + bytes([i, w]), len(c)))[64:]
class Dflt(dict):
    def __init__(s, d, z): dict.__init__(s, d); s.z = z
    def __missing__(s, k): return s.z
class RS:
    def __init__(s, R, task, rho, salt): s.R, s.task, s.salt, s.E, s.cs, s.h, s.last = R, task, salt, Eng(R, rho), [], [], None
    def coord(s, n, b): return s.first(b) if n == 1 else s.later(n, b)
    def first(s, b):
        R = s.R; ns = b''.join(b[i][:64] for i in R.places)
        cts = {j: b''.join(cut(b[i], 64 + 1088 * keyPlaces(R, i).index(j), 1088) for i in keyPlaces(R, j)) for j in R.places}
        s.rc = [C(84, b'', cts[j]) for j in R.places]; s.rid = C(64, b'', s.task + ns); s.th = C(65, b'', s.rid + ns + b''.join(s.rc))
        return {j: ns + cts[j] + b''.join(s.rc) for j in R.places}
    def side(s, r): T = s.R.task; return ('salt', s.salt[0]) if r == 0 else auditOf(T.Ka, T.Kc, s.salt[1], C(69, b'', s.rid + s.salt[1], 1026 * T.Ka))
    def later(s, n, b):
        R = s.R; r = n - 2; G = lambda i: peers(R, i, n); run = r < inner(R); x = post(R, max(r - inner(R), 0))
        sm = lambda j: b'' if n == 2 else sumFor(G, b, j) if Speaks(R, n, j) else bytes(64)
        t = Dflt({i: read(runForm(R, r, i) if run else postForm(grp(R), x, i),
                          b[i] if n == 2 else inside(G, b, s.th, 0, 64 * len(G(i)) if Goes(R, n, i) else 0, i)) for i in range(256) if Speaks(R, n, i)}, TNIL)
        assert all(v is not TNIL for v in t.values()), 'a text does not read in round %d' % n
        m = Dflt({i: t[i]['m'] for i in t}, MNIL); s.last = m
        if run: s.h.append(m)
        c = s.E.com(s.cs, s.h, s.side) if run else postCom(grp(R), x, m)
        c1 = dict(c, word=('salt', s.salt[1])) if run and R.pk and r == 1 else c
        v = {j: noPriv if not Hears(R, n, j) else s.E.prv(s.cs, s.h, j) if run else postPrv(grp(R), dg(R), x, m, j) for j in R.places}
        tg = lambda j: (lambda i: t[i]['tags'].get(j, b'') if Hears(R, n, j) else b'')
        rc = [C(85, b'', bytes([len(sm(j))]) + sm(j) + encR(v[j], tg(j))) for j in listed(R, n)]
        s.th = C(66, b'', s.th + encC(c1) + b'\1' + b''.join(rc))
        if run: s.cs.append(c)
        return {j: wire(r == 1 and R.kind == 'keygen', c1, v[j], tg(j), sm(j), rc) for j in R.places if Hears(R, n, j)}
    def ready(s, pk): R = s.R; s.key, s.wh = pk, readLongQ(R.f, R.S, {i: s.last[i]['ent'][1] for i in R.S}, 1536 * R.K)      # loaded
# ---- phases (with readLong, picksOf of Ctrl and Vault, which the statements use beside the coordinator)
def readLongQ(f, G, e, n):
    xs = [pt(j) for j in G[:f + 1]]; g = groups(f, n)
    V = np.array([powers(x, f + 1, Q) for x in xs]); inv = np.array(solve(V.tolist(), Q), I64)
    return mat(inv, np.array([getD(e[j], g) for j in G[:f + 1]]), Q).T.reshape(-1)[:n]
def solve(a, p):
    n = len(a); a = [[int(x) for x in r] + [int(i == k) for k in range(n)] for i, r in enumerate(a)]
    for c in range(n):
        r = next(r for r in range(c, n) if a[r][c] % p); a[c], a[r] = a[r], a[c]; iv = pow(a[c][c], -1, p); a[c] = [x * iv % p for x in a[c]]
        for r in range(n):
            if r != c: k = a[r][c]; a[r] = [(x - k * y) % p for x, y in zip(a[r], a[c])]
    return [r[n:] for r in a]
auto = lambda c: mldsa.mul_c(c, np.concatenate([c[:1], -c[:0:-1]]))
six = lambda x: b''.join(le(5, v) for v in x)
rd = lambda w: (2 ** 15 * w + Q) // (2 * Q) % 2 ** 14
def offs(y): o = np.zeros(1280, I64); o[512:1024] = [y[k // 8] >> (k % 8) & 1 for k in range(512)]; return o
sum127 = lambda a: int((a[1:128] ** 2).sum())
Passes = lambda c: np.count_nonzero(c) == 49 and np.abs(c).max() <= 1 and sum127(auto(c)) <= 1450
def Pairs(c, d): x = auto(c + d); r = 13984475 - int(x[0]) * 114679; return 0 <= r and 4 * 1045557020 * sum127(x) <= r * r
@functools.lru_cache(4)
def tables(rho):
    def col(l, e): v = np.zeros(1280, I64); v[256 * l + e % 256] = 1 if e < 256 else Q - 1; return rd(mldsa.mul_a(rho, v) % Q)
    return np.array([col(0, e) for e in range(512)]), np.array([col(1, e) for e in range(16)])
inMask = lambda b, o: [j for j in range(128) if b[o + j // 8] >> j % 8 & 1]
def valsRead(n, b): x = decP(b, n) if len(b) == lenP(n) else None; return None if x is None or encP(x) != b else [int(v) for v in x]
at = lambda l, n: l[n] if n < len(l) else 0
encRespPt = lambda g, x, c: bytes([254 - g]) + six(x) + bytes([c])
partPt = lambda j, x, c: bytes([250 - 2 * j - c // 256]) + six(x) + bytes([c % 256])
Req = collections.namedtuple('Req', 'ms I M X1 X2 X3 lk bit')
Said = collections.namedtuple('Said', 'm1 m0 m2 m3 m4')      # each gives b'' at places that did not answer
class Phase:
    """Parts and keys are kept once computed, so one object reads one list of messages 3."""
    def __init__(s, rs, q):
        s.rs, s.R, s.pk, s.wh, s.q, s.I, s.M = rs, rs.R, rs.key, rs.wh, q, q.I, q.M
        s.nonces, s.p, s.rho = [c % 32 for c in q.I[:-1]], q.I[-1] - 1024, s.pk[:32]; s.mu = H(H(s.pk) + q.M); s.b32, s.keys, s.parts = {}, {}, {}
    def others(s, i): return [j for j in s.R.S if j != i]
    def Whole(s): return all(j in s.q.X1 for j in s.R.S if j in inMask(s.q.ms, 0))
    def vtIn(s, b, i, j): return cut(b[i], 64 * s.others(i).index(j), 64) if i in s.q.X1 else bytes(64)
    def unsealIn(s, b, j): return bytes([s.p, 0]) + b''.join(s.vtIn(b, i, j) for i in s.others(j))
    def sumAt(s, b, u, j): return sumOf([s.vtIn(b, i, j) for i in s.others(j) if i in inMask(s.q.ms, 0)]) if s.Whole() else u[j][16:]
    def opened1(s, b, u, i):
        c = b[i][64 * len(s.others(i)):]; th = C(67, b'', s.rs.th + bytes([len(s.I)]) + b''.join(le(2, x) for x in s.I) + s.q.ms + s.M)
        return xorB(c, C(82, s.sumAt(b, u, i), th + bytes([i, 2]), len(c)))[64:]
    def echoed(s, ln, b, i): return read(postForm(s.R.S, ('echo', ln, 0), i), b(i))
    def through(s, X, ln, b, y): return interp([pt(i) for i in X], [getD(s.echoed(ln, b, i)['m']['ent'][0], ln) for i in X], [y], P)[0]
    def echoReply(s, X, ln, b, sm, j):
        S = s.R.S; e = {i: (s.through(X, ln, b, pt(i)), Z) for i in S}
        t = {i: s.echoed(ln, b, i)['tags'].get(j, b'') if i in X else bytes(32) for i in S if i != j}
        return wire(False, dict(sum=NIL, ents=lambda i: e.get(i, NIL), word=('none',)), noPriv, lambda i: t.get(i, b''), sm, [])
    def reply1(s, b, u, j): return bytes([s.p, 1]) + s.echoReply(s.q.X2, 10, lambda i: s.opened1(b, u, i), s.sumAt(b, u, j), j)
    def reply2(s, b, j): return bytes([s.p, 2, s.q.lk[j]]) + s.echoReply(s.q.X2, 2 * len(s.nonces), lambda i: b[i], b'', j)
    def psiOf(s, m): return s.through(s.q.X2, 10, lambda i: s.opened1(m.m1, m.m0, i), 0)
    def partLen(s): g, f = len(s.R.S) - 1, s.R.f; return 11 + 10 * (g + (g - f) + (g - 2 * f))
    def partIn(s, b, j, k):
        n = lenP(s.partLen())
        return valsRead(s.partLen(), b[:n] if j == 0 else
            xorB(cut(b, n + (64 + n) * (j - 1), 64 + n), b''.join(H(partPt(j, k, c)) for c in range((64 + n + 63) // 64)))[64:]) or []
    def pointAt(s, pi, l, e, i):
        g, f = len(s.R.S) - 1, s.R.f
        if i == l: return at(pi(l), 1 + 10 * g + e)
        u = s.others(l).index(i)
        return (at(pi(i), 1 + 10 * s.others(i).index(l) + e) + (at(pi(l), 11 + 10 * g + 10 * (u - f) + e) if f <= u else 0) * at(pi(i), 0) +
                (at(pi(l), 11 + 10 * g + 10 * (g - f) + 10 * (u - 2 * f) + e) if 2 * f <= u else 0)) % P
    def part(s, b, j, i):                                                       # partIn under keyUp
        if (j, i) not in s.parts: s.parts[j, i] = s.partIn(b[i], j, s.keyUp(b, j, i))
        return s.parts[j, i]
    def keyUp(s, b, j, l):
        if j == 0: return [0] * 10
        if (j, l) not in s.keys:
            X = s.q.X3; F = interp([pt(i) for i in X], [[s.pointAt(lambda k: s.part(b, j - 1, k), l, e, i) for e in range(10)] for i in X], [0], P)[0]
            s.keys[j, l] = [(x + int(y)) % P for x, y in zip(s.keyUp(b, j - 1, l), F)]
        return s.keys[j, l]
    def bitAt(s, b, j): X = s.q.X3; return int(interp([pt(i) for i in X], [[at(s.part(b, j, i), 0)] for i in X], [0], P)[0][0])
    def chalIxOf(s, b): return next((2 * j + (0 if s.bitAt(b, j) == 1 else 1) for j in range(len(s.nonces)) if s.bitAt(b, j) != 0), None)
    def freeIn(s, b, i):
        g = s.chalIxOf(b); return bytes([s.p, 6, 0]) + encP(np.zeros(10, I64)) if g is None else bytes([s.p, g, s.q.bit]) + encP(np.array(s.keyUp(b, g // 2 + 1, i), I64))
    def lockers(s, g): return [i for i in s.q.X3 if s.q.lk[i] >> g & 1 or s.q.bit]
    def unlock(s, m, i, g):
        n, lk = lenP(s.partLen()), s.q.lk[i]; k = s.keyUp(m.m3, g // 2 + 1, i)
        return xorB(cut(m.m3[i], n + (64 + n) * (len(s.nonces) - 1) + sum(3904 if lk >> u & 1 else 64 for u in range(g)), 3904) if lk >> g & 1 else m.m4[i],
                    b''.join(H(encRespPt(g, k, c)) for c in range(61)))
    def shiftAt(s, psi, g): return H(b'\xff' + six(psi) + bytes([g // 2]))
    def response(s, m, g):
        L = s.lockers(g); u = {i: s.unlock(m, i, g) for i in L}
        z = interp([pt(i) for i in L], [[num(cut(u[i], 64 + 3 * n, 3)) % Q for n in range(1280)] for i in L], [0], Q)[0]
        return (z + s.rs.E.ypub(s.rs.cs, s.rs.h)[s.nonces[g // 2]][:1280] + offs(s.shiftAt(s.psiOf(m), g))) % Q
    def drive(s, act):
        """act(i, entry, inp, msg) calls the process at place i and gives its answer"""
        q = s.q; on = lambda X, f: Dflt({i: act(i, *f(i)) for i in X}, b'')
        r1 = on(q.X1, lambda i: ('begin' if i in inMask(q.ms, 16) else 'assist', q.ms + b''.join(le(2, c) for c in q.I), q.M))
        r0 = on([] if s.Whole() else q.X2, lambda i: ('phase', s.unsealIn(r1, i), b''))
        r2 = on(q.X2, lambda i: ('phase', s.reply1(r1, r0, i), b''))
        r3 = on(q.X3, lambda i: ('phase', s.reply2(r2, i), b''))
        r4 = on(q.X3, lambda i: ('free', s.freeIn(r3, i), b''))
        return Said(r1, r0, r2, r3, r4)
    def wtAt(s, psi, g):
        a = s.nonces[g // 2]; w = s.wh[1536 * a:1536 * a + 1536] + s.rs.cs[5]['word'][1][1536 * a:1536 * a + 1536]
        return rd((w + mldsa.mul_a(s.rho, offs(s.shiftAt(psi, g)))) % Q)
    def pkv(s, wt, k): t0, t1 = tables(s.rho); return (wt + t0[k % 512] + t1[k // 512]) % 2 ** 14
    def best32(s, wt):
        key = wt.tobytes()
        if key not in s.b32:
            t0, t1 = tables(s.rho); r = np.arange(1024); cost = np.maximum(0, np.abs(np.where(r > 512, r - 1024, r)) - 390) ** 2
            sc = np.concatenate([cost[(wt + t0 + t1[e]) % 1024].sum(axis=1) for e in range(16)]); s.b32[key] = [int(k) for k in np.argsort(sc, kind='stable')[:32]]
        return s.b32[key]
    def point(s, wt, k): return s.mu + mldsa.pack(4, (s.pkv(wt, k) + 512) % 2 ** 14 // 1024)
    def chalAt(s, wt, k): return np.array(mldsa.sample_in_ball(H(s.point(wt, k))[:48]), I64)
    def picksOf(s, psi):
        out = []
        for j in range(len(s.nonces)):
            wt = s.wtAt(psi, 2 * j); ks = s.best32(wt); seen, got = [], None
            if len({s.point(wt, k) for k in ks}) == 32:
                for c in [c for c in (s.chalAt(wt, k) for k in ks) if Passes(c)]:
                    got = next(((d, c) for d in seen if Pairs(d, c)), None)
                    if got: break
                    seen.append(c)
            if got is None: return None
            out += got
        return out
    def offsetOf(s, wt, c): return next((k for k in s.best32(wt) if (s.chalAt(wt, k) == c).all()), 0)
    def asmIn(s, m, g, c):
        wt = s.wtAt(s.psiOf(m), g); return s.pk + le(2, s.offsetOf(wt, c)) + b''.join(le(2, x) for x in wt) + encQ(s.response(m, g))
