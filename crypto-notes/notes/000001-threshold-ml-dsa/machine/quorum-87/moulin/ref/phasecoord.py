"""The coordinator of a phase and of a dispute, written after lean/Coordinator/PhaseCoord.lean and DisputeCoord.lean; positions stand for places."""
import itertools, math
import numpy as np
import moulin as R
P, Q, le, num, C, H = R.P, R.Q, R.le, R.num, R.C, R.H
lenP = lambda n: 9 * (n // 2) + 5 * (n % 2)
xor = lambda a, b: R.xor(a[:len(b)], b[:len(a)])
def encP(v): return b''.join(le(9, v[k] + (v[k + 1] << 34)) if k + 1 < len(v) else le(5, v[k]) for k in range(0, len(v), 2))
def vals(n, b):
    v = [num(b[9 * (k // 2):][:9]) >> 34 * (k % 2) & (1 << 34) - 1 for k in range(n)]
    return v if max(v) < P and encP(v) == b else None
def at(x, e, y, m):
    s = 0
    for a, v in zip(x, e): s = (s + math.prod((y - b) * pow(a - b, -1, m) % m for b in x if b != a) % m * v) % m
    return s
def solve(x, y, d, m):
    "Berlekamp-Welch: the places at which the locator is not 0"
    n = len(x); e = (n - d - 1) // 2; A = [[pow(a, k, m) for k in range(e + d + 1)] + [-b * pow(a, k, m) % m for k in range(e)] + [b * pow(a, e, m) % m] for a, b in zip(x, y)]; r, col = 0, {}
    for c in range(2 * e + d + 1):
        p = next((i for i in range(r, n) if A[i][c]), None)
        if p is None: continue
        A[p], A[r] = A[r], A[p]; z = pow(A[r][c], -1, m); A[r] = [u * z % m for u in A[r]]
        for i in range(n):
            if i != r and A[i][c]: z = A[i][c]; A[i] = [(u - z * v) % m for u, v in zip(A[i], A[r])]
        col[c] = r; r += 1
    E = [A[col[c]][-1] if c in col else 0 for c in range(e + d + 1, 2 * e + d + 1)] + [1]
    return [i for i in range(n) if sum(u * pow(x[i], k, m) for k, u in enumerate(E)) % m]
def decode(x, e, d, need, m=P):
    "the polynomials that agree with need entries and with more than (len(x) + d) / 2, as a function"
    n = len(x); e = [np.array(v, dtype=object) for v in e]
    if n <= d: return None
    mix = lambda: solve(x, [int(sum(v * np.array([pow(7 + t, 3 * t + 1, m) for t in range(len(v))], dtype=object)) % m) for v in e], d, m)[:d + 1]
    for sub in itertools.combinations(range(n), d + 1) if math.comb(n, d + 1) < 200 else (f() for f in (lambda: range(d + 1), mix)):
        a, v = [x[i] for i in sub], [e[i] for i in sub]; c = sum(i in sub or (at(a, [u[0] for u in v], x[i], m) == e[i][0] and (at(a, v, x[i], m) == e[i]).all()) for i in range(n))
        if n + d < 2 * c and need <= c: return lambda y: [int(u) for u in at(a, v, y, m)]
class Place:
    def __init__(h):
        h.opn, h.out, h.last, h.lk, h.chk = 1, 0, 0, 0, 0; h.named = h.late = h.ended = h.sent = False; h.m1 = h.sum = h.z = None
        h.ent, h.tags, h.m3, h.keys, h.gave, h.said, h.pas, h.tick = {}, {}, b'', [], set(), [set() for _ in range(6)], [set() for _ in range(3)], [{}, {}, {}]
class PhaseCoord:
    def __init__(s, req, M, pub, yp):
        s.ok = False; I = s.I = R.read_codes(req[32:]) if len(req) > 32 else None
        if not I or not M or I[-1] >= 1048 or len(pub) < 2732 + 8192 * (len(I) - 1) or len(yp) != 16128: return
        s.n = n = len(I) - 1; s.p = I[-1] - 1024; s.pk = pub[:2592]; s.T, f, N, b = pub[2600:2604]; s.f = f = f - 192; s.S = S = list(pub[2732 + 8192 * n:]); s.w = w = len(S)
        s.wv = np.frombuffer(pub[2732:2732 + 8192 * n], '<u4').astype(np.int64).reshape(n, 2048); s.yp = np.array([num(yp[3 * u:3 * u + 3]) for u in range(5376)]).reshape(3, 1792)
        if not (1 <= f and 2 * f < w and N <= 128 and all(a < b for a, b in zip(S, S[1:])) and S[-1] < N and s.wv.max() < Q and s.yp.max() < Q): return
        s.ok = True; s.need = max(s.T, 2 * f + 1, (w + b + 1) // 2); s.rid = pub[2604:2668]; s.th1, s.th2 = R.phase_th(pub[2668:2732], req, M); s.mu = H(H(s.pk) + M)
        s.U, s.A = R.unmask(req[:16]), R.unmask(req[16:32]); s.L = 11 + 30 * (w - 1 - f); s.h = [Place() for _ in S]; s.C = {}; s.picks = []; s.chal = 8; s.lates = 0
        s.done = s.void = s.refused = s.over = False; s.sig = b''; s.all = range(w)
    def peers(s, i): return [j for j in s.all if j != i]
    def bound(s, i): return [j for j in s.peers(i) if s.S[j] in s.U]
    def slot(s, j, i): return i - (i > j)
    def wide(s, i, L): X = [j for j in s.all if j == i or j in L]; return s.need <= len(X) and s.T <= sum(s.S[j] in s.A for j in X)
    def len(s, k): return (10, 2 * s.n, 1, 1, 1)[k]
    def partAt(s, j): return lenP(s.L) + (64 + lenP(s.L)) * (j - 1)
    def encRespAt(s, lk, g): return s.partAt(s.n) + sum(5440 if lk >> u & 1 else 64 for u in range(g))
    def keyed(s, h): return s.chal < 6 and len(h.keys) == s.chal // 2 + 1
    def vtag(s, j, i): return s.h[j].m1[64 * s.slot(j, i):][:64]
    def sumU(s, i): return R.xors([s.vtag(j, i) for j in s.bound(i)])
    def unlock(s, i, x):
        h = s.h[i]; c = h.m1[64 * (s.w - 1):]; t = xor(c, C(82, x, s.th1 + bytes([s.S[i], 2]), len(c)))
        if any(t[:64]): return False
        h.sum = x; e = vals(10, t[64:109])
        if e: h.ent[0], h.tags[0] = e, t[109:]
        else: h.named = True
        return True
    def content(s, h, c):
        t = R.encresp(s.chal, h.keys[-1], c)[64:]; z = [num(t[3 * u:3 * u + 3]) for u in range(1792)]
        if max(z) < Q: h.z = z
        else: h.named = True
    def unsealed(s, i, a):
        h = s.h[i]; V = R.unmask(a[:16]); x = a[16:]; pos = {j for j in s.peers(i) if s.S[j] in V}
        if not (len(a) in (16, 80) and len(pos) == len(V) and (len(a) == 80) == s.wide(i, pos)): return False
        if x and (all(j in pos and j in h.gave for j in s.bound(i)) and x != s.sumU(i) or (x != h.sum if h.sum else not s.unlock(i, x))): return False
        h.said[0] |= h.gave - pos; return True
    def take(s, i, a):
        if not s.ok or s.over or i >= s.w or s.h[i].opn == 0 or s.h[i].named: return
        h = s.h[i]; k, h.opn, g, n = h.opn, 0, s.w - 1, s.n; ok = True
        if not a:
            if k in (3, 4): h.said[k - 2] = set(h.gave)
            else: h.late = True; h.ended |= k == 1
        elif k == 1:
            if ok := len(a) == 96 * g + 109: h.m1 = a
        elif k == 2: ok = s.unsealed(i, a)
        elif k == 3:
            if ok := (e := vals(2 * n, a[:9 * n])) and len(a) == 9 * n + 32 * g: h.ent[1], h.tags[1] = e, a[9 * n:]
        elif k == 4:
            if ok := (e := vals(s.L, a[:lenP(s.L)])) and len(a) == s.encRespAt(h.lk, 2 * n): h.ent[2], h.m3 = e, a
        elif k == 5:
            if ok := len(a) == 32 * g:
                for u in h.gave: t = h.tick[h.chk][u] = a[32 * s.slot(i, u):][:32]; (h.said[3 + h.chk] if any(t) else h.pas[h.chk]).add(u)
        elif ok := len(a) == 5440 and a[:64] == h.m3[s.encRespAt(h.lk, s.chal):][:64]: s.content(h, a)
        if not ok: h.named = True
    def has(s, k, i): return not s.h[i].named and k in s.h[i].ent
    def sift(s, k):
        X = [i for i in s.all if s.has(k, i)]; e = lambda i: s.h[i].ent[k][:s.len(k)]
        if k not in s.C and (c := decode([s.S[i] + 1 for i in X], [e(i) for i in X], s.f, 2 * s.f + 1)): s.C[k] = [c(j + 1) for j in s.S] + [c(0)]
        for i in X if k in s.C else []: s.h[i].named |= e(i) != s.C[k][i]
    def gives(s, l, j, u): return u != l and s.has(2 + j, u) and u not in s.h[l].said[3 + j]
    def term(s, l, j, u): return s.h[u].ent[2 + j][1 + 10 * s.slot(u, l):][:10]
    def point(s, l, j, u):
        y, g, v, f = s.h[l].ent[2 + j], s.w - 1, s.slot(l, u), s.f
        return y[1 + 10 * g:][:10] if u == l else [(t + (y[11 + 10 * (g + v - f) + e] * s.C[2 + j][u][0] if f <= v else 0) + (y[11 + 10 * (2 * g - 3 * f + v) + e] if 2 * f <= v else 0)) % P
                                                   for e, t in enumerate(s.term(l, j, u))]
    def points(s, l, j): return [u for u in s.all if u == l or u in s.h[l].pas[j] or s.gives(l, j, u)]
    def tryKey(s, h, j, F):
        x = [(a + b) % P for a, b in zip(h.keys[-1] if h.keys else [0] * 10, F)]
        if s.C[2 + j][-1][0] == 0:
            t = R.shut(j + 1, x, h.m3[s.partAt(j + 1):][:64 + lenP(s.L)])
            if any(t[:64]): return False
            h.keys.append(x)
            if e := vals(s.L, t[64:]): h.ent[3 + j] = e
            else: h.named = True
            return True
        c = h.m3[s.encRespAt(h.lk, s.chal):]
        if any(R.encresp(s.chal, x, c[:64])): return False
        h.keys.append(x)
        if h.lk >> s.chal & 1: s.content(h, c[:5440])
        return True
    def row(s, j, l):
        h = s.h[l]
        if not (s.has(2 + j, l) and len(h.keys) == j): return
        def go(X, need): c = decode([s.S[u] + 1 for u in X], [s.point(l, j, u) for u in X], 2 * s.f, need); return c and s.tryKey(h, j, c(0))
        Z = [u for u in s.all if u == l or u in h.pas[j]]; X = s.points(l, j)
        if len(Z) <= 2 * s.f: go(X[:2 * s.f + 1], 0) or go(X, 0)
        elif not go(Z, len(Z)): h.named = True
    def level(s, j):
        if s.void or not (j < s.n and 1 + j in s.C and (j == 0 or s.C[1 + j][-1] == [0])): return
        s.sift(2 + j)
        if 2 + j not in s.C: return
        b = s.C[2 + j][-1][0]
        if b not in (0, 1, P - 1): s.void = True
        elif b == 0 and j + 1 == s.n: s.chal, s.done = 6, True
        else:
            if b: s.chal = 2 * j + (b != 1)
            for l in s.all: s.row(j, l)
    def asm(s, z): return assemble(s.pk, s.mu, s.picks[s.chal], np.array(z) + s.yp[s.chal // 2])
    def gather(s):
        if 6 <= s.chal or s.done or s.void: return
        X = [i for i in s.all if not s.h[i].named and s.h[i].z]; dec = lambda X, need: decode([s.S[i] + 1 for i in X], [s.h[i].z for i in X], s.f, need, Q)
        if c := dec(X, 2 * s.f + 1):
            for i in X: s.h[i].named |= s.h[i].z != c(s.S[i] + 1)
            s.sig, s.done = s.asm(c(0)), True
        elif c := dec(X[:s.f + 1], 0): s.sig = s.asm(c(0)); s.done, s.refused = s.sig != b'', True
    def think(s):
        for i, h in enumerate(s.h):
            if h.m1 and h.sum is None and not h.named and all(s.h[j].m1 for j in s.bound(i)): s.unlock(i, s.sumU(i))
        had = 0 in s.C; s.sift(0)
        if not had: return
        if not s.picks:
            s.picks = R.picks(s.pk[:32], s.mu, s.wv, s.C[0][-1]) or []
            if not s.picks: s.chal, s.done = 7, True
        s.sift(1); [s.level(j) for j in range(3)]; s.gather()
    def stage(s, h): return 2 if h.sum is None else 3 if 1 not in h.ent else 4 if 2 not in h.ent else 5
    def offer(s, i):
        h = s.h[i]; k, j = s.stage(h), len(h.keys)
        return {u for u in s.peers(i) if (s.h[u].m1 if k == 2 else s.gives(i, j, u) and u not in h.pas[j] if k == 5 else s.has(k - 3, u))}
    def due(s, i):
        h = s.h[i]
        if h.opn or h.named or h.late or h.ended or s.keyed(h): return False
        k, j, o = s.stage(h), len(h.keys), s.offer(i)
        if k == 5: return 2 + j in s.C and o and 2 * s.f < len(s.points(i, j))
        return (h.last != k or o - h.gave) and (s.wide(i, o) if k == 2 else k - 3 in s.C and 2 * s.f <= len(o))
    def waits(s, h): return h.opn != 0 and not h.named and not (s.done and h.ended)
    def close(s):
        for h in s.h:
            if not (h.ended or h.named): h.out, h.ended, h.sent = 7 if s.keyed(h) else 8, True, s.keyed(h)
        s.over = True
    def busy(s): return any(2 <= h.out <= 6 for h in s.h)
    def back(s, g): return [c + 32 for c in s.I[:-1][g // 2 + 1:] if c + 32 < 1024]
    def wave(s, late):
        s.think()
        if s.void or s.done and not s.back(s.chal): return s.close()
        for h in s.h: h.late |= late and s.waits(h)
        s.lates += late
        if 9 <= s.lates: return s.close()
        for i in [i for i in s.all if s.due(i)]: h = s.h[i]; h.gave = s.offer(i); h.opn = h.out = h.last = s.stage(h); h.chk = len(h.keys)
        if s.done or s.refused or 2 * s.f < sum(s.keyed(h) and not h.named for h in s.h) or not s.busy():
            for h in s.h:
                if s.keyed(h) and not (h.named or h.late or h.ended or h.opn) and (s.done or not h.z): h.opn, h.out, h.ended, h.sent = 0 if s.done else 6, 7 if s.done else 6, True, True
        if not (s.busy() or not late and any(map(s.waits, s.h))): s.close()
    def next(s, b):
        if not s.ok: return b'\0\0\1'
        if not s.over: s.wave(b == 1)
        by = lambda g: bytes(map(g, s.h)).ljust(128, b'\0')
        return bytes([s.chal, s.done, s.over, s.void]) + by(lambda h: h.named) + by(lambda h: h.late) + by(lambda h: h.out) + by(lambda h: h.sent) + s.sig
    def encV(s, v): return le(4, len(v)) + bytes(4) + encP(v)
    def common(s, k): return bytes(8) + le(2, s.w) + b''.join(bytes([s.S[u]]) + s.encV(s.C[k][u]) for u in s.all) + b'\0'
    def etag(s, k, u, i): return s.h[u].tags[k][32 * s.slot(u, i):][:32]
    def echo(s, k, i): return s.common(k) + bytes(22) + le(2, s.w - 1) + b''.join(bytes([s.S[u]]) + (s.etag(k, u, i) if u in s.h[i].gave else bytes(32)) for u in s.peers(i))
    def call(s, i, lk):
        if not s.ok or i >= s.w: return b''
        h = s.h[i]; k, h.out, lk, p = h.out, 0, lk % 4 ** s.n, s.p
        if k == 2: return bytes([8, p, 0]) + b''.join(s.vtag(u, i) if u in h.gave else bytes(64) for u in s.peers(i))
        if k == 3: return bytes([8, p, 1]) + s.echo(0, i) + h.sum
        if k == 4: h.lk = lk; return bytes([8, p, 2, lk]) + s.echo(1, i)
        if k == 5: return bytes([8, p, 3, h.chk]) + encP(sum((s.C[2 + h.chk][u] + (s.term(i, h.chk, u) if u in h.gave else [0] * 10) for u in s.peers(i)), []))
        return bytes([11, p, s.chal, 7 - k]) + encP(h.keys[-1]) if k in (6, 7) else bytes([11, p, 6]) + bytes(46) if k == 8 else b''
    def claim(s, i, u, k):
        if not (s.ok and i < s.w and u < s.w and i != u and k < 6 and u in s.h[i].said[k] and (k == 0 or s.picks)): return b''
        if k == 0: return b'\0' + s.th1 + b'\2' + C(83, s.vtag(u, i), s.th1 + bytes([s.S[u], s.S[i]]))
        if k == 1: return b'\1' + s.th2 + b'\15' + s.encV(s.C[0][u]) + s.etag(0, u, i)
        if k == 2: return b'\1' + C(66, b'', s.th2 + s.common(0) + b'\0') + R.gv_name([x[3] for x in s.picks]) + s.encV(s.C[1][u]) + s.etag(1, u, i)
        return b'\3' + s.rid + bytes([s.p, k - 3]) + encP(s.C[k - 1][u]) + encP(s.term(i, k - 3, u)) + s.h[i].tick[k - 3][u]
def assemble(pk, mu, pick, z):
    "the signature, if the tests of Assemble hold for z plus shift and offset"
    k, w1, ct, c, d = pick; z = R.cen(np.array(z, dtype=np.int64) + d + R.mldsa.offset(k), Q); w = (R.mldsa.mul_a(pk[:32], z) - R.mldsa.mul_c(c, R.mldsa.unpack(10, pk[32:]) << 13)) % Q
    h = R.mldsa.decompose(w)[0] != w1
    return R.mldsa.sig_encode(ct, z, h) if h.sum() <= 75 and (np.abs(z) < (1 << 19) - 120).all() and (R.mldsa.use_hint(h, w) == w1).all() else b''
class DisputeCoord:
    def __init__(s, inp, file):
        s.ok = False; s.st = None
        if len(file) != 8813 or file[8809] < 192 or file[8810] > 128: return
        s.name, s.f, s.N = file[:64], file[8809] - 192, file[8810]
        if len(inp) == 1: s.i = inp[0]
        else:
            try: r = R.Reader(inp); s.st, s.i, s.j, s.fp, ty, s.tau, s.v, _ = R.read_claim(r, s.name, s.N); s.tk = r.take(32 * (ty == 3)); r.end()
            except (R.Bad, R.Fail): return
            if s.i == s.j: return
        s.ok = s.i < s.N; s.step = 0; s.opn, s.out, s.named, s.late, s.notes, s.said, s.pas = set(), set(), set(), set(), None, {}, {}
    def aim(s, l): return s.j if s.st else l
    def take(s, l, a):
        if not s.ok or l not in s.opn: return
        s.opn.remove(l); g = s.N - 1
        if not a: return
        if s.step == 1 and len(a) == (32 if s.st else 96) * g: s.notes = a[-32 * g:]; s.dg = C(71, b'', s.st or b'\2' + s.name + bytes([s.i]) + a[:64 * g])
        elif s.step == 2 and a == b'\0': s.said[l] = 1
        elif s.step == 2 and a[0] == 1 and len(a) == (1 if s.aim(l) == l else 33): s.said[l] = 2; s.pas[l] = a[1:]
        elif s.step == 3 and len(a) == 64:
            if R.prog_hash(a, s.name, s.i, s.j)[:64] == s.fp and s.v(a) == s.tau: s.named.add(s.i)
        else: s.named.add(l)
    def ask(s, n, l): s.step, s.opn, s.out = n, set(l), set(l)
    def next(s, b):
        if not s.ok: return b'\0\0\1'
        j, n, count = s.aim(s.i), s.step, lambda v: sum(x == v for x in s.said.values())
        if n == 0: s.ask(1, [s.i])
        elif n == 4 or b != 1 and s.opn: pass
        elif n == 1 and s.notes: s.ask(2, set(range(s.N)) - {s.i})
        elif n == 2 and s.f >= count(1) and s.st and j not in s.opn: s.ask(3, [j])
        else:
            s.ask(4, [])
            if n == 2 and s.f < count(1): s.named.add(s.i)
            if n > 1 and s.st and not {s.i, j} & s.named: s.late = {j} | ({s.i} if s.said.get(j) != 2 and count(2) < 2 * s.f else set())
        by = lambda l: bytes(u in l for u in range(128))
        return bytes([bool(s.notes), 0, s.step == 4, 0]) + by(s.named) + by(s.late) + by(s.out) + bytes(s.said.get(u, 0) for u in range(128))
    def call(s, l, lk):
        if not s.ok or l not in s.out: return b''
        s.out.remove(l); h = b'\15' + s.name + bytes([l])
        if s.step == 1: return h + (b'\1' + s.st + s.tk if s.st else b'\0')
        note = s.notes[32 * (l - (s.i < l)):][:32]
        if s.step == 2: return h + bytes([2, s.i, s.aim(l)]) + s.dg + note
        return h + b'\3' + s.st + b''.join(note if u == s.i else s.pas.get(u) or bytes(32) for u in range(s.N))
