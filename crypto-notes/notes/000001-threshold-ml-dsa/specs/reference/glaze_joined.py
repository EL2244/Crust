#!/usr/bin/env python3
"""Glaze in its joined form: a second program, written from specs/glaze-joined.md.

Run: python3 glaze_joined.py VECTORS   forms each line that the text fixes, verifies one call from its bytes, and runs
controls, each with one changed byte. It exits 0 if all lines agree and all controls fail. It takes Sample, SampleInBall
and the programs of sections G4 and C4 from glaze_centred.py, and the commitment follows code/glaze/proof/src/pcs.rs.
A file whose first line names level 228 is read by specs/glaze-joined-forms.md, sections 1 and 2.
The sponge under cSHAKE256 comes from OpenSSL 3 if hashlib offers it.
"""
import base64, hashlib, os, re, sys
from math import isqrt
import mpmath as mp
import numpy as np
import glaze_centred as C
from glaze_centred import P, q, FM, le, num, left, string, quot, units, fmul

HERE = os.path.dirname(os.path.abspath(__file__))
class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)

# ---- hashes: Raw takes bytes as they are, H takes parts with their lengths
class Raw(C.H):
    def __init__(s, label, data):
        head = left(136) + string(b'') + string(label.encode()); m = head + bytes(-len(head) % 136) + data
        try: s.x, s.out, s.at = hashlib.new('KECCAK-KMAC-256', m), b'', 0
        except ValueError:
            s.x = None; m = bytearray(m + b'\x04'); m += bytes(-len(m) % 136); m[-1] |= 0x80; st = [0] * 25
            for o in range(0, len(m), 136): st = C.keccak([v ^ num(m[o + 8 * i:o + 8 * i + 8]) if i < 17 else v for i, v in enumerate(st)])
            s.st, s.buf, s.first = st, b'', True
    def read(s, n):
        if s.x is None: return C.H.read(s, n)
        s.at += n
        if s.at > len(s.out): s.out = s.x.digest(2 * s.at)
        return s.out[s.at - n:s.at]
    def fp(s):
        while (v := num(s.read(6)) % 2**44) >= P: pass
        return v
    def fps(s, n): return [s.fp() for _ in range(n)]
G = lambda label, *parts: Raw('glaze/' + label, b''.join(map(string, parts)))
H = lambda name, *parts: Raw('glaze-joined/' + name, b''.join(map(string, parts)))
R = lambda name, *raw: Raw('glaze-joined/' + name, b''.join(raw))
D = lambda name, *parts: H(name, *parts).read(64)
el = lambda v: b''.join(le(x % P, 8) for x in v)
put = lambda v, bits=44: le(sum(x << (bits * i) for i, x in enumerate(v)), (bits * len(v) + 7) // 8)
class Bits:  # reads a message as one stream of bits
    def __init__(s, b): s.x, s.left = num(b), 8 * len(b)
    def take(s, n, bits, top=None):
        need(s.left >= n * bits, 'too short'); v = [s.x >> (bits * i) & (1 << bits) - 1 for i in range(n)]
        s.x >>= n * bits; s.left -= n * bits; need(top is None or max(v) < top, 'a value is too large'); return v
    def fps(s, n): return s.take(n, 44, P)
    def bytes(s, n): return bytes(s.take(n, 8))
    def end(s, spare=8): need(s.x == 0 and s.left < spare, 'unused bits')
def get(b, n, bits=44, top=P): r = Bits(b); v = r.take(n, bits, top); r.end(); return v
cut = lambda b, n: [b[i:i + n] for i in range(0, len(b), n)]
def vectors(path):  # the lines of a file, by name
    lines = [l.rstrip('\n').split(' = ') for l in open(path) if not l.startswith('#')]
    if len(dict(lines)) < len(lines): sys.exit('FAIL a name stands twice in the file')
    return dict(lines)

class LV:  # the numbers of a level: digest, points and combinations, positions, tests, rows of G, bound, key proof, secret
    level, dg, pt, pos, eta, m, bound, key, sec = 192, 48, 5, 21, 17, 70, 5251282789294080, 26453, 32
def wide(): LV.level, LV.dg, LV.pt, LV.pos, LV.eta, LV.m, LV.bound, LV.key, LV.sec = 228, 64, 6, 26, 19, 82, 6151502696030208, 36684, 64
deg = lambda: 2 * (16 + LV.pt) + 16
low = lambda: 68 + LV.pt - deg() - 1  # the rows by which the last column of a mask lies lower
tested = lambda rows, layers: -(-(rows + 1 + 4 * LV.pt) // layers) + LV.pos

# ---- section 2: rows, read from Tables 1 and 2 of the text
TEXT = open(HERE + '/../glaze-joined.md').read(); TABLE, FOLLOWS = {}, {}
for cells in (l.replace(',', '').split('|')[1:-1] for l in TEXT.split('**Table 1.**')[0].split('\n') if re.match(r'\| 2\d\d \|', l)):
    kind = [round(float(v) * (1000 if i else 1)) for i, v in enumerate(re.findall(r'[\d.]+', cells[1]))] or kind
    TABLE[int(cells[0])] = [int(cells[0]), *kind, *map(int, cells[2].split(' of ')), *map(int, cells[3:])]
for l in TEXT.split('**Table 1.**')[1].split('**Table 2.**')[0].split('\n'):
    if re.match(r'\| (row|\$)', l): FOLLOWS[l.split('|')[1].strip(' $`')] = [int(v.replace(',', '')) for v in l.split('|')[2:-1]]
LN2, LN2W = 12786308645202655660, 58966440806378323534486035691038621100
ms = lambda a, b, s: (a * b + (1 << s - 1)) >> s
down = lambda x, s: (x + (1 << s - 1)) >> s
class Row:
    def __init__(r, number, form=None):
        (r.number, r.fm, r.w1, r.w2, r.T, r.N, r.size, r.dev1, r.dev2, r.dev0, B, r.m1, D0, slack, lam, n, r.Kb, comb, bar) = TABLE[number]
        r.k, r.l, r.tau, r.beta, r.omega, r.hb, r.spread, r.smooth = FM[r.fm]
        r.m0 = -(-4017 * B // 10**6); S = 6 * 2**21 * 2**128 // (r.m0 * LN2); invS = LN2W * r.m0 // (6 * 2**21)
        r.b = (S * B // 10**5) >> 64; r.N1 = -(-25998000 * r.b // 2**20); one = 2**120; r.slack = slack * 10**6
        t = LN2W * r.m1 // (3 * 2**22); root = isqrt((one + t) * one); Bq = (r.b * invS) >> 6; B2 = ms(Bq, Bq, 120); L, p = 0, t
        for i in range(1, 17): L += (-1)**(i + 1) * (p // i); p = ms(p, t, 120)
        Ct = 257 * (L // 2) - B2 * one // (one + t) // 2; room = quot((B2 - one * D0**2 // 10**8) * one, one + t) >> 56
        r.C = units(down(Ct, 56)); r.half_t, r.root, r.lift = down(t, 25), down(root, 24), down(B2 // 2 + Ct, 40)
        r.S, r.half = ms(S, root, 120), quot(room + 2**72 // 10**6, 2)
        r.level, r.window = units(lam * 2**64 // 1000), units(350 * 2**64 // 100); r.far = (r.level + r.window // 2 + P // 2) % P
        r.record = b''.join(le(v % 2**64, 8) for v in (number, r.fm, r.w1, r.w2, r.T, r.N, r.size, 11, r.dev1, r.dev2, r.dev0, B, r.m1, D0,
                                                      r.slack, lam, n, r.Kb, comb, 5, 10, bar, r.m0, r.b, r.C, r.N1, r.far))
        form = form or (1, LV.level)
        if form != (1, 192): r.record += le(form[0], 8) + le(form[1], 8)

# ---- section 3: deal for N = T, key check, and what the toss gives
def mul(a, b):  # in Z[X]/(X^256 + 1), for sums below 2^63
    f = np.convolve(np.asarray(a, dtype=np.int64), np.asarray(b, dtype=np.int64)); f[:255] -= f[256:]; return f[:256]
def key_check(r, x, scale=1):
    g = lambda d: (12 * d * d - r.size * 4092**2, 12 * r.size); v1, v2, v0 = map(C.less, ((r.dev1**2, r.size), g(r.dev2), g(r.dev0)))
    om = max(1200**2 * v2[1] * 2**64 // v2[0], 32 * r.smooth**2 * v1[1] * 2**64 // v1[0]); inv = 2**128 // (2**64 - om)
    x = [[int(v) for v in p] for p in x]; a = [C.mul(p, C.adjoint(p)) for p in x]  # on integers of any size, since these sums can pass 2^63
    parts = ((a[:r.l], v1), (a[r.l:r.l + 1], v0), (a[r.l + 1:], v2))
    Gt = [sum(quot(sum(p[t] for p in ps) * 2**64 * v[1], scale**2 * v[0]) for ps, v in parts) for t in range(128)]
    room = 2 * r.half - 2**72 // 10**6 - 2**12 - r.tau * Gt[0]
    if room < 0 or r.spread * isqrt(2 * sum(v * v for v in Gt[1:])) > 100 * room: return None
    target = [((r.S >> 20) * isqrt(max(fmul(v >> 48, inv), 2**44) << 64)) >> 76 for v in C.at(Gt)]
    ka = [(sum(target[z] * C.COS[t * (2 * z + 1) % 512] for z in range(128)) + 2**86) >> 87 for t in range(128)]
    ka = ka[:1] + [max(-364, min(364, v)) for v in ka[1:]]; ka[0] += 1 - (min(v - 2**16 * t for t, v in zip(target, C.at(ka))) >> 48)
    full = ka + [0] + [-v for v in ka[:0:-1]]; M2 = sum(v * v for v in full); V = sum(int(v)**2 for v in mul(full, full)) - M2 * M2
    rest = r.b**2 - r.tau * M2
    return None if abs(ka[0]) > 29524 or rest < 0 or r.spread**2 * V > (100 * rest)**2 else ka
def deal(r, fresh):
    d = H('deal', D('deal-list', fresh, r.record, le(2**r.N - 1, 4)))
    pieces = [C.sample(d, (r.w1**2, 10**6), (r.w2**2, 10**6), r.l, r.k) for _ in range(r.N)]; rho = d.read(32)
    keys = {(i, j): d.read(32) for i in range(r.N) for j in range(i, r.N)}
    return pieces, rho, keys, [key_check(r, x) for x in pieces]
def matrix(r, rho): return [[np.array(C.entry(rho, i, j)) for j in range(r.l)] for i in range(r.k)]
def times(A, y): return [sum(mul(a, v) % q for a, v in zip(row, y)) % q for row in A]
lambdas = lambda toss: cut([d.below(P) for d in [H('link', toss)] for _ in range(16)], 4)
upsilon = lambda toss, i: cut([d.below(P) for d in [H('tie', toss, le(i, 2))] for _ in range(512)], 128)
shifts = lambda toss, i, a: [v % 32 for v in H('shifts', toss, le(i, 2), le(a, 4)).read(2)]
def rotation(toss, i, b):
    d = G('rotation', D('rotations', toss), le(i, 8), le(b, 8)); w, sign = [], []
    for t in range(257):
        while True:
            x = [(v + 2**19) >> 20 for _ in range((258 - t) // 2) for v in C.pair(d)][:257 - t]; n = 4 * sum(v * v for v in x)
            if n >= (257 - t) << 56: break
        sign.append(1 if x[0] >= 0 else -1); x[0] += sign[t] * ((isqrt(n) + 1) // 2); w.append([(v + 4) >> 3 for v in x])
    M = np.zeros((257, 257), dtype=object)
    for t in range(256, -1, -1):
        M[t, t] = -sign[t] << 40; v = np.array(w[t], dtype=object); qt = int(v @ v)
        a = np.array([quot(2 * s << 20, qt) for s in v @ M[t:, t:]], dtype=object); M[t:, t:] -= (np.outer(v, a) + 2**19) >> 20
    u = np.frombuffer(H('rotation-round', toss, le(i, 2), le(b, 4)).read(4 * 257**2), '<u4').reshape(257, 257) % 2**27
    return ((M + u.astype(object)) >> 27).astype(np.int64)

# ---- section 4: SteerJ
class File:
    def __init__(f, raw, A):
        Du, Mu, Y, v0 = C.parse(raw); f.D, f.Mu, f.Y, f.v0 = np.array(Du), [np.array(m) for m in Mu], np.array(Y), v0
        p = np.array([phase(mul(row[0], v0) % q) for row in A]); p = np.concatenate([p, -p, p], 1)
        f.c0 = np.array([(((p[:, 512 - e:768 - e] % 2**16) + 8) >> 4).ravel() % 256 for e in range(512)]).astype(np.uint8)
    def centre(f, w):
        g = (f.D @ (((phase(w) + 128) >> 8) % 16) + 8) % 16 - 8
        for j in range(191, -1, -1): g[j] = C.sgn(g[j] - 16 * (C.sgn(512 * g[j] + int(f.Mu[j] @ g[j + 1:]) + 4096, 32) >> 13), 16)
        return C.sgn(g @ f.Y, 24) >> 4
phase = lambda v: ((v << 16) + q // 2) // q % 2**16
def decompose(v):
    lo = (v + C.G2 - 1) % (2 * C.G2) - C.G2 + 1; top = v - lo == q - 1
    return np.where(top, 0, (v - lo) // (2 * C.G2)), lo - top
def admissible(r, c): u = mul(c, C.adjoint(c)); return 10**4 * (int(u @ u) - r.tau**2) <= r.spread**2
def steer(r, F, A, t0, mu, x):
    W = (4092 * np.array(x) + 2046 * r.size) % q; r0 = (((isqrt(r.dev2**2 + r.tau * 2**26 // 12) * 24 // 10) << 16) // q) >> 4
    cost = np.array([max(r0 - min(u, 256 - u), 0)**2 for u in range(256)], dtype=np.int32); best = None
    r1 = (r.dev2 * 24 // 10) >> 6; tp = (np.array(t0) + 32) >> 6
    for b in range(32):
        V = np.array([(W[i] + C.rot(list(A[i][1]), b)) % q for i in range(r.k)]); y = F.centre(V[0])
        c1 = np.array([C.coarse(phase((V[i] + mul(A[i][0], y)) % q) + 2048) for i in range(r.k)]).ravel().astype(np.uint8)
        s = cost[F.c0 + c1].sum(1); e = int(s.argmin())
        if best is None or s[e] < best[0]: best = (s[e], b, e, y)
    _, b, e, y = best; U = np.zeros((r.l, 256), dtype=np.int64); U[1][b] = 1
    U[0] = (y + (1 if e < 256 else -1) * np.array(C.rot(F.v0, e % 256)) + (q - 1) // 2) % q - (q - 1) // 2
    hi, lo = decompose(((W + times(A, U)) % q).ravel()); near = sorted(range(256 * r.k), key=lambda p: (-abs(lo[p]), p))[:10]; win = None
    for choice in range(1024):
        m = np.zeros(256 * r.k, dtype=np.int64)
        for n in range(10):
            if choice >> n & 1: m[near[n]] = 1 if lo[near[n]] >= 0 else -1
        w1 = (hi + m) % 16; ct = hashlib.shake_256(mu + bytes((w1[::2] + 16 * w1[1::2]).tolist())).digest(r.hb); c = C.ball(ct, r.tau)
        if not admissible(r, c): continue
        g = 4092 - abs((lo >> 6) - 8184 * m + np.concatenate([mul(c, p) for p in tp])); a = np.maximum(r1 - abs(g), 0)
        s = int(np.where(g >= 0, a * a, 2 * r1 * r1 - a * a).sum())
        if win is None or s < win[0]: win = (s, ct, U, w1)
        if x[0][0] % 256 == 0: break
    return win

# ---- section 5: the commitment of pcs.rs
W17 = 148483674554; inv = lambda x: pow(x, -1, P)
ev = lambda c, x: sum(v * pow(x, i, P) for i, v in enumerate(c)) % P
def basis(n, x):  # the Lagrange basis on the points 1..n, at x
    out = []
    for i in range(1, n + 1):
        a = b = 1
        for j in range(1, n + 1):
            if j != i: a, b = a * (x - j) % P, b * (i - j) % P
        out.append(a * inv(b) % P)
    return out
def point(p): return pow(7, 1000003, P) * pow(W17, 8 * (p % 32 * 512 + p // 32), P) % P
def solve(m):  # the inverse of a matrix
    n = len(m); a = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(m)]
    for c in range(n):
        k = next(i for i in range(c, n) if a[i][c]); a[c], a[k] = a[k], a[c]; s = inv(a[c][c]); a[c] = [v * s % P for v in a[c]]
        a = [r if i == c else [(v - r[c] * u) % P for v, u in zip(r, a[c])] for i, r in enumerate(a)]
    return [r[n:] for r in a]
padded = lambda ctx: string((bytes([len(ctx)]) + ctx).ljust(137, b'\0'))
tree_leaf = lambda ctx, p, values: R('tree-leaf', padded(ctx), le(p, 4), values).read(LV.dg)
tree_node = lambda a, b: R('tree-node', a, b).read(LV.dg)
def degree_test(ctx, root, layers): d = R('degree-test', string(ctx), string(root)); return [d.fps((17 + LV.pt) * layers) for _ in range(LV.eta)]
block_digest = lambda ctx, root, test: R('block-digest', string(ctx), root, el(test)).read(LV.dg)
def climb(places, known, node):  # one pass to the root, where node() gives the next node of the proof
    for _ in range(14):
        up, i = [], 0
        while i < len(places):
            if places[i] % 2 == 0 and places[i + 1:i + 2] == [places[i] + 1]: up.append(tree_node(known[i], known[i + 1])); i += 2
            else: s = node(); up.append(tree_node(s, known[i]) if places[i] % 2 else tree_node(known[i], s)); i += 1
        places, known = sorted({p >> 1 for p in places}), up
    return known[0]
FIRST, HOLD = {}, []  # a control holds all challenges at those of the first run, so that the opening alone must refuse
class Transcript:
    def __init__(t, label): t.label, t.m, t.n = label, b'', 0
    def bytes(t, tag, b): t.m += string(tag.encode()) + string(b)
    def fps(t, tag, v): t.m += string(tag.encode()) + left(len(v)) + el(v)
    def number(t, tag, n): t.m += string(tag.encode()) + left(n)
    def stream(t, tag):
        t.n += 1; first = FIRST.setdefault((t.label, t.n), t.m); return R(t.label, first if HOLD else t.m, string(b'challenge'), string(tag.encode()))
def work(t, name, counter, bits):
    d = R(name, t.stream('work').read(64), le(counter, 8)); need(num(d.read(4)) % 2**bits == 0, 'work'); return d
def distinct(n, draw):
    out = []
    while len(out) < n:
        if (v := draw()) is not None and v not in out: out.append(v)
    return out
def finish(t, w, ctx, root, test, rows, layers, system, sent={}):
    """Steps 4 to 7 from "combinations". system gives the weights of places and of pairs, and the right side. sent maps places to differences."""
    d = t.stream('combinations'); n, q_ = LV.pt, LV.pos; sums = [system(d) for _ in range(n)]
    Q = cut(w.fps(n * deg()), deg())
    for Qk in Q: t.fps('polynomial', Qk)
    counter = w.take(1, 32)[0]; d = work(t, 'points', counter, 8)
    points = distinct(n, lambda: v if (v := d.fp()) >= 2**20 else None); values = []
    for Qk, (_, _, right) in zip(Q, sums): Qk.insert(0, (right - sum(ev([0] + Qk, x) for x in range(1, 18))) * inv(17) % P)
    for e in points:
        v = w.fps(1 + rows); L = basis(17, e); em = pow(e, 17, P); row = v[1:]; at = lambda p: row[p // 17]; far = basis(17 + n, e)
        for p, x in sent.items(): row[p // 17] = (row[p // 17] + x * far[p % 17]) % P
        for Qk, (one, two, _) in zip(Q, sums):
            s = sum(x * L[p % 17] * at(p) for p, x in one.items()) + sum(x * L[p % 17] * at(p) * at(o) for (p, o), x in two.items())
            c = w.fps(3); v += [(ev(Qk, e) - s - c[0] * em - c[1] * em**2 - c[2] * em**3 * inv(pow(e, low(), P))) % P] + c
        values.append(v)
    masked = w.fps(n * layers * q_); t.number('counter', counter); t.fps('values', sum(values, [])); t.fps('masked values', masked)
    d = work(t, 'positions', w.take(1, 32)[0], 14); places = sorted(distinct(q_, lambda: num(d.read(4)) % 2**14))
    nc = tested(rows, layers) - q_; gamma = degree_test(ctx, root, layers); back = solve([[pow(e, 17 + j, P) for j in range(n)] for e in points]); leaves = []
    for p in places:
        x = point(p); L = basis(nc + q_, x); all_rows = []
        for k in range(layers):
            top = w.fps(17)
            side = [sum(a * b for a, b in zip(L, (values[i][k * nc:(k + 1) * nc] + [0] * nc)[:nc] + masked[(i * layers + k) * q_:][:q_])) - ev(top, e) for i, e in enumerate(points)]
            all_rows += top + [sum(a * b for a, b in zip(row, side)) % P for row in back]
        masks = [ev(c, x) - sum(a * b for a, b in zip(g, all_rows)) for c, g in zip(cut(test, nc + q_), gamma)]
        leaves.append(tree_leaf(ctx, p, el(all_rows + masks)))
    need(climb(places, leaves, lambda: w.bytes(LV.dg)) == root, 'the opening misses the root')

# ---- section 5: the constraints; a form maps places to weights, and None to its constant
PSI = [pow(W17, 256 * i, P) for i in range(512)]
weights = lambda R, n: [(R + 2**i) // 2**(i + 1) for i in range(n)]
TABLES = open(HERE + '/../../code/calc/variants/glaze_tables.out').read()
LOW, HIGH = ([int(v) for v in re.search(n + r': \[u32; 63\] = \[(.*?)\]', TABLES)[1].split(',')] for n in ('LOW', 'HIGH'))
class Sum:
    def __init__(s): s.one, s.two, s.right = {}, {}, 0
    def add(s, x, f, g={None: 1}):  # adds x f g
        for p, a in f.items():
            for o, b in g.items():
                if p is None and o is None: s.right -= x * a * b
                elif p is None or o is None: k = o if p is None else p; s.one[k] = (s.one.get(k, 0) + x * a * b) % P
                else: assert p % 17 == o % 17; s.two[p, o] = (s.two.get((p, o), 0) + x * a * b) % P
    def bits(s, gamma, places):
        for x, p in zip(gamma, places): s.add(x, {p: 1}, {p: 1}); s.add(-x, {p: 1})
ONE, DROP = {None: 1}, []
coefficients = lambda d, n: [0 if i in DROP else v for i, v in enumerate(d.fps(n))]  # DROP serves a control
LEAF = [*range(272, 529), 271, 134, *range(264, 268), *range(529, 533)]; LATER = [*range(136, 264), 132, 133, 268, 269, 270]
def block_system(st, O, Gm, z, bits):
    r, c = st['row'], st['c']; m = LV.m; e = [{p: 1} for p in range(533 + m)]
    bit = [{533 + m + i: 1 - 2 * d, None: d} for i, d in enumerate(bits)]; ranges, at = [], 0
    for n, R in ((17, 0), (63, 0), (13, 0), (13, 0), (17, 0), (17, 0), (22, 2 * r.N1), (20, 0), (33, 2 * r.slack)):
        ranges.append(list(zip(weights(R or 2**n - 1, n), bit[at:at + n]))); at += n
    gap, _, low, high, x, x2, n1b, n0, slack = ranges; Hs = bit[17:80]; a = [e[272 + i] for i in range(257)]
    j, j2, vs, rad, fp, n1, top = (e[p] for p in (271, 134, 132, 133, 268, 269, 270)); back = lambda s, i: (s - st['shifts'][i]) % 32
    cz = [sum(v * PSI[i * (2 * n + 1) % 512] for i, v in enumerate(c) if v) % P for n in range(256)]
    T = np.array([[cz[n] * PSI[-i * (2 * n + 1) % 512] + cz[255 - n] * PSI[i * (2 * n + 1) % 512] for i in range(256)] for n in range(128)], dtype=object) * inv(256) % P
    O, Gm = O.astype(object), np.array(Gm, dtype=object)
    def system(d):
        g = coefficients(d, 364 + m); s = Sum(); s.bits(g, range(533 + m, 748 + m))
        def val(x, rng):
            for w, b in rng: s.add(x * w, b)
        for f in a: s.add(g[215], f, f)
        val(g[215], gap); s.add(-g[215] * 4101**2, ONE)
        for h in Hs: s.add(g[216], h)
        s.add(-g[216], ONE); s.add(g[217], top)
        for u in range(32): s.add(g[219] * back(u, 1) - g[217], Hs[31 + u])
        for n in range(31): s.add(g[218] * back(n, 0), Hs[n])
        s.add(g[218] * back(31, 0), top); s.add(-g[218], j); s.add(-g[219], j2, top); s.add(g[220] - g[221], rad)
        for n in range(63): s.add(g[221] * HIGH[n] - g[220] * LOW[n], Hs[n])
        val(-g[220], low); val(-g[221], high)
        for n in range(128):
            s.add(g[222] * cz[n] * cz[255 - n] * inv(128), e[n], e[n]); s.add(g[224 + n], e[136 + n]); s.add(g[353], e[n], e[136 + n])
        s.add(g[222], vs, vs); val(g[222] - g[223], x); s.add(-g[222] * r.b**2, ONE); s.add(2 * g[223], vs); val(-g[223], x2)
        on_f = np.append(np.array(g[224:352], dtype=object) @ T % P, g[352]); on_a = np.array(g[364:], dtype=object) @ Gm - on_f @ O
        for f, w in zip(a, on_a): s.add(w % P, f)
        s.add(g[352], fp); s.add(g[353], vs, fp); s.add(g[354] - 2**20 * g[353], n1); val(-g[353], n0); s.add(2**19 * g[353], ONE)
        val(-g[354], n1b); s.add(g[354] * r.N1, ONE)
        s.add(g[355] * (st['o'] - r.C + r.slack), ONE); s.add(-g[355], e[264 + st['a'] % 4]); s.add(g[355] * r.m0, rad, n1)
        s.add(g[355] * r.m1, rad, rad); val(-g[355], slack)
        for n in range(4):
            s.add(g[356 + n], e[529 + n]); s.add(g[360 + n], e[128 + n]); s.add(-g[356 + n] * st['l'][n] - g[360 + n] * st['t'][n], ONE)
            for p in range(4): s.add(g[356 + n] * st['lambda'][p][n], e[264 + p])
            for i in range(128): s.add(g[360 + n] * st['upsilon'][n][i], e[i])
        for n in range(m): s.add(g[364 + n], e[533 + n]); s.add(-g[364 + n] * z[n], ONE)
        return s.one, s.two, s.right
    return system
def sizes():
    mp.mp.dps = 60; m = [mp.exp(-mp.mpf(x * x) / 2048) for x in range(800)]; total = 2 * sum(m) - 1
    return np.cumsum([int(2**31 * m[0] / total)] + [int(2**32 * v / total) for v in m[1:190]])
SIZES = sizes()
def test_matrix(d):
    out = []
    for _ in range(LV.m):
        w = [num(d.read(4)) for _ in range(257)]
        for i in range(257):
            while w[i] >> 1 >= 2147483548: w[i] = num(d.read(4))
        out.append([int(np.searchsorted(SIZES, v >> 1, 'right')) * (-1 if v & 1 else 1) for v in w])
    return out
def verify_block(st, O, proof):
    """Gives the block digest, the leaf digest, and what was sent for the leaf."""
    r, ctx, w = st['row'], st['ctx'], Bits(proof)
    root, test, leaf, salt, y = w.bytes(LV.dg), w.fps(LV.eta * tested(49, 2)), w.fps(267), w.bytes(32), w.fps(LV.m)
    z, later, bits = [v - 2**25 for v in w.take(LV.m, 26)], w.fps(133), w.take(215, 1); block = block_digest(ctx, root, test)
    need(sum(v * v for v in z) <= LV.bound, 'z is too long')
    t = Transcript('proof'); t.bytes('context', ctx); t.bytes('block', block); t.bytes('binding', st['binding']); t.number('attempt', st['a'])
    t.fps('row', [r.m0, r.m1, r.b, r.C, r.slack, r.N1]); t.bytes('challenge', bytes(v % 256 for v in st['c']))
    t.bytes('rotation', O.astype('<i2').tobytes()); t.bytes('shifts', bytes(st['shifts']))
    for j in range(4): t.fps('lambda', st['lambda'][j]); t.fps('upsilon', st['upsilon'][j])
    t.fps('tie', st['t']); t.fps('score', [st['o']]); t.fps('link', st['l']); t.fps('leaf', leaf); t.bytes('salt', salt)
    t.fps('masked y', y); Gm = test_matrix(t.stream('matrix')); t.fps('z', z); t.fps('later', later); t.bytes('bits', bytes(bits))
    sent = dict(zip(LEAF + [*range(533, 533 + LV.m)] + LATER, leaf + y + later))
    finish(t, w, ctx, root, test, 49, 2, block_system(st, O, Gm, z, bits), sent); w.end()
    return block, R('leaf', string(ctx), le(st['a'], 8), salt, el(leaf)).read(LV.dg), leaf, salt
def key_bits():  # the weight of kappa_t in kappa^_i, and the weights of both ranges
    w0, w = weights(59048, 16), weights(728, 10); cs = [[(PSI[t * (2 * i + 1) % 512] + PSI[-t * (2 * i + 1) % 512]) % P for t in range(128)] for i in range(128)]
    return np.array([[1] + c[1:] for c in cs], dtype=object), w0, w
def verify_key(ctx, binding, ups, tie, proof):
    need(len(proof) == LV.key, 'length'); w = Bits(proof); root, test = w.bytes(LV.dg), w.fps(LV.eta * tested(76, 3)); block = block_digest(ctx, root, test)
    t = Transcript('key-proof'); t.bytes('context', ctx); t.bytes('block', block); t.bytes('binding', binding)
    for row in ups: t.fps('upsilon', row)
    t.fps('tie', tie); cs, w0, wt = key_bits(); on = np.array(ups, dtype=object) @ cs % P
    def system(d):
        g = coefficients(d, 1290); s = Sum(); s.bits(g, range(4, 1290)); x = np.array(g[1286:], dtype=object) @ on % P
        for n in range(4): s.add(g[1286 + n], {n: 1, None: -tie[n]})
        s.add(x[0], {**{4 + i: v for i, v in enumerate(w0)}, None: -29524})
        for u in range(1, 128): s.add(x[u], {**{10 + 10 * u + i: v for i, v in enumerate(wt)}, None: -364})
        return s.one, s.two, s.right
    finish(t, w, ctx, root, test, 76, 3, system); w.end(8 * len(proof)); return block

# ---- section 5: the prover's draws and its commitment
def interpolate(values):  # coefficients of the polynomials with these values at 1, 2, ...
    n = len(values[0]); m = np.array(solve([[pow(x, i, P) for i in range(n)] for x in range(1, n + 1)]), dtype=object)
    return (np.array(values, dtype=object) @ m.T % P).tolist()
def commit(ctx, seed, held, rows, layers):
    """held maps places to values. Gives the block digest and the values at all places."""
    d = R('block-coins', string(ctx), string(seed)); u = dict(held); n, q_, eta = LV.pt, LV.pos, LV.eta
    if rows == 49: b = num(d.read(27)); u.update({533 + LV.m + i: b >> i & 1 for i in range(215)})
    for p in range(17 * rows):
        if p not in u: u[p] = d.fp()
    polys = [d.fps(17 + n)] + interpolate([[u[17 * i + c] for c in range(17)] + d.fps(n) for i in range(rows)]); cols = polys[:]; masks = []
    for _ in range(n): m = d.fps(deg() + 1); m[0] = (m[0] - sum(ev(m, x) for x in range(1, 18)) * inv(17)) % P; masks.append(m)
    for m in masks:
        four = [m[17 * c:17 * c + 17] + [0] * n for c in range(3)] + [[0] * low() + m[51:]]
        for c in (1, 2, 3):
            for i in range(n): x = d.fp(); four[c - 1][17 + i] += x; four[c][i + (low() if c == 3 else 0)] -= x
        cols += four
    nc = -(-len(cols) // layers); cols += [[0] * (17 + n)] * (nc * layers - len(cols))
    lines = interpolate([[cols[k * nc + c][i] % P for c in range(nc)] + d.fps(q_) for k in range(layers) for i in range(17 + n)])
    lines += [d.fps(nc + q_) for _ in range(eta)]; x = np.array([point(p) for p in range(2**14)], dtype=np.uint64); c = np.array(lines, dtype=np.uint64)
    x2, x1, x0, acc = x >> 30, x >> 15 & 32767, x & 32767, np.zeros((len(lines), 2**14), dtype=np.uint64)
    for i in range(nc + q_ - 1, -1, -1): acc = (((acc * x2 % P << 15) + acc * x1) % P * 32768 + acc * x0 + c[:, i:i + 1]) % P
    level = [tree_leaf(ctx, p, v.tobytes()) for p, v in enumerate(acc.T.astype('<u8'))]
    while len(level) > 1: level = [tree_node(*level[i:i + 2]) for i in range(0, len(level), 2)]
    test = (np.array(degree_test(ctx, level[0], layers), dtype=object) @ np.array(lines[:-eta], dtype=object) + np.array(lines[-eta:], dtype=object)) % P
    return block_digest(ctx, level[0], test.ravel().tolist()), u
def split(x, w):
    out = []
    for v in w: out.append(int(0 < v <= x)); x -= v * out[-1]
    need(x == 0, 'out of range'); return out
hat = lambda ka: (key_bits()[0] @ np.array(ka, dtype=object) % P).tolist()
def key_places(ka, nu): return dict(enumerate(nu + split(ka[0] + 29524, weights(59048, 16)) + sum((split(v + 364, weights(728, 10)) for v in ka[1:]), [])))

# ---- sections 4, 6 and 7: Rate, trees and the steps of a call
def trial(r, F, A, bd, n):
    d = H('rate', bd, r.record, le(n, 2)); mu = d.read(64); two = lambda m: (np.frombuffer(d.read(512 * r.k), '<u2') % m).astype(np.int64).reshape(r.k, 256)
    x = two(2048); t0 = two(8192) - 4095; _, ct, U, w1 = steer(r, F, A, t0, mu, x)
    if max(abs(C.noise(d, r.dev1) + U[0])) >= C.G1 - r.beta: return 0, ct
    V = (4092 * x + 2046 * r.size + times(A, U)) % q; c = C.ball(ct, r.tau)
    return int(hints(r, np.array([V[i] - C.noise(d, r.dev2 if i else r.dev0) + mul(c, t0[i]) for i in range(r.k)]) % q, w1) is not None), ct
def hints(r, v, w1):
    hi, lo = decompose(v.ravel()); h = hi != w1
    return h if h.sum() <= r.omega and all(np.where(h, (hi + np.where(lo > 0, 1, -1)) % 16, hi) == w1) else None
def root_of(leaves, node, zero):
    level = leaves + [zero] * (-len(leaves) % 2**(len(leaves) - 1).bit_length())
    while len(level) > 1: level = [node(*level[i:i + 2]) for i in range(0, len(level), 2)]
    return level[0]
def up(leaf, k, path, node):
    for s in path: leaf = node(s, leaf) if k % 2 else node(leaf, s); k //= 2
    return leaf
def layout(coins, n, w):
    """Gives the count of ciphertexts, the pairs, and for each sign of the last coin the places of its source and twins."""
    at, pairs, k, where = -(-coins // 16384), [], coins - 1, {}
    kinds = [(1, 1, [[i] for i in range(n - 2)] + [['s3']]), (2, 0, [[n - 2, n - 1]]), (3, 1, [['s0', 's1', 's2']]), (1, 3 + 2 * w, [['s4'], ['s5']])]
    for sources, twins, units_ in kinds + [(1, 4, [['s6']])] * w:
        for r, names in enumerate(units_):
            group, slot = divmod(k * len(units_) + r, 16384); first = at + group * (sources + twins)
            for i, s in enumerate(names): where[s] = [16384 * c + slot for c in [first + i] + [first + sources + j for j in range(twins)] * (i == sources - 1)]
        for _ in range(-(-coins * len(units_) // 16384)):
            pairs += [(at + i, at + i) for i in range(sources)] + [(at + i, at + j) for i in range(sources) for j in range(i + 1, sources)]
            pairs += [(at + sources - 1, at + sources + j) for j in range(twins)]; at += sources + twins
    return at, pairs, sum((where[s] for s in [*range(n)] + [f's{i}' for i in range(6 + w)]), [])
def program(comb, J):
    """The table's part of the program on the signs of J. Gives the value and the twins that it used."""
    w = len(comb) // 128; s = [2 * (J >> i & 1) - 1 for i in range(6 + w)]; used = []; cf = once(walsh, tuple(comb))
    F = lambda A: sum(cf[A | U] * (s[0] if U & 1 else 1) * (s[1] if U & 2 else 1) * (s[2] if U & 4 else 1) for U in range(8))
    def merge(a, b, sign, twin): used.append((sign, twin)); return (a + s[sign] * b) % P
    v = [merge(F(A), F(A | 1 << 5 - b), 5 - b, j) for b in (0, 1) for j in range(2 << w) for A in [b << 3 | (j >> w) << 4 + b | (j & w) << 6]]
    if w: v = [merge(v[2 * j], v[2 * j + 1], 6, j) for j in range(4)]
    return merge(merge(v[0], v[1], 4, 2 + 2 * w), merge(v[2], v[3], 5, 2 + 2 * w), 3, 0), used
walsh = lambda comb: [sum(c * (-1)**bin(S & ~J).count('1') for J, c in enumerate(comb)) * inv(len(comb)) % P for S in range(len(comb))]
sum_node = lambda a, b: R('sum-tree', a, b).read(64)
leaf_node = lambda ctx: lambda a, b: R('leaf-tree', string(ctx), a, b).read(LV.dg)
context = lambda sid, i, b: sid + le(i, 2) + le(b, 4)
hedge = lambda keys, g, i, step, request, fresh: D('hedge', keys[i, i], g, le(i, 2), bytes([step]), request, fresh)
KEPT = {}
def once(f, *key, more=()):
    if (f, key) not in KEPT: KEPT[f, key] = f(*more, *key)
    return KEPT[f, key]
def pick_of(r, F, A, mu, x, t0):
    return steer(r, F, A, 4096 - np.array(get(t0, 256 * r.k, 13, None)).reshape(-1, 256), mu, np.frombuffer(x, np.int64).reshape(-1, 256))
def open_call(r, F, A, X):
    """The tests of Prove on public bytes. Gives block, place, content, pick and scores."""
    rq, T, cb, d, sec = X['prove'], r.size, 352 * r.k, (r.Kb - 1).bit_length(), LV.sec
    need(len(rq) == 14 + cb + 64 * d + sec * T + (11 * T + 1) // 2 and rq[:8] == X['sid'][:8], 'head or length'); b, k = num(rq[8:12]), num(rq[12:14])
    sent, path, seeds, scores = rq[14:14 + cb], cut(rq[14 + cb:][:64 * d], 64), cut(rq[14 + cb + 64 * d:][:sec * T], sec), rq[14 + cb + 64 * d + sec * T:]
    ctx = [context(X['sid'], i, b) for i in X['set']]; need(k < r.Kb and b == X['block'], 'place')
    root = up(D('sum-leaf', X['sid'], le(b, 4), le(k, 2), sent), k, path, sum_node)
    need(D('bound', D('pads-listed', *[D('pad-commit', c, s) for c, s in zip(ctx, seeds)]), root) == X['bound'], 'the bound digest')
    o = get(scores, T); need(r.level <= sum(o) % P < r.level + r.window, 'the window'); x = np.array(get(sent, 256 * r.k, 11, None))
    for c, s in zip(ctx, seeds): x -= np.frombuffer(H('cell-pad', c, s, le(k, 2)).read(512 * r.k), '<u2') % 2048
    mu = hashlib.shake_256(hashlib.shake_256(X['pk']).digest(64) + b'\0\0' + X['message']).digest(64)
    pick = once(pick_of, mu, (x % 2048).tobytes(), X['t0'], more=(r, F, A))
    need(pick[1] == X['challenges'][r.hb * k:][:r.hb], 'the pick')
    return b, k, D('content', X['last'], X['toss'], le(b, 4), b''.join(le(i, 2) for i in X['set']), mu, X['bound']), pick, scores
def answer(r, F, A, X, i):
    """The tests of Answer on the reply of party i."""
    b, k, content, pick, scores = open_call(r, F, A, X); ls, d, a, toss = cut(X['all l'], 22), (r.Kb - 1).bit_length(), b * r.Kb + k, X['toss']
    need([sum(v) % P for v in zip(*[get(x, 4) for x in ls])] == get(X['links'][22 * (a // 4):][:22], 4), 'the link')
    need(0 < r.m0 < 2**7 and 0 <= r.m1 < 2**11 and 0 < r.b <= 45200 and abs(r.C) < 2**40 and 0 < r.slack < 2**32 and 0 < r.N1 <= 1120700, 'the row')
    st = dict(row=r, ctx=context(X['sid'], i, b), a=a, c=C.ball(pick[1], r.tau), shifts=shifts(toss, i, a), o=get(scores, r.size)[X['set'].index(i)],
              l=get(ls[X['set'].index(i)], 4), t=get(X['tie'], 4), upsilon=upsilon(toss, i))
    st['lambda'] = lambdas(toss); st['binding'] = D('statement', content, le(i, 2), le(k, 2), pick[1], put([st['o']] + st['l'] + st['t']), r.record)
    block, leaf, sent, salt = verify_block(st, once(rotation, toss, i, b), X['reply'][LV.dg * d:])
    need(R('block', string(st['ctx']), block, up(leaf, k, cut(X['reply'][:LV.dg * d], LV.dg), leaf_node(st['ctx']))).read(LV.dg) == X['node'], 'the kept node')
    return D('label', content, le(k, 2), scores, X['all l']), pick, block, sent, salt
def key_holds(X, i):
    binding = D('key-statement', X['toss'], le(i, 2), X['tie'])
    need(verify_key(context(X['sid'], i, 2**32 - 1), binding, upsilon(X['toss'], i), get(X['tie'], 4), X['key proof']) == X['key digest'], 'the listed digest')
PP = 2**20 - 3
def combine(r, A, pk, pick, total):
    _, ct, U, w1 = pick; z = (np.array(get(total, 256 * r.l, 20, PP)).reshape(-1, 256) + U + PP // 2) % PP - PP // 2; c = C.ball(ct, r.tau)
    t1 = np.array(get(pk[32:], 256 * r.k, 10, None)).reshape(-1, 256); h = hints(r, (np.array(times(A, z)) - [mul(c, p << 13) for p in t1]) % q, w1)
    need(h is not None and abs(z).max() < C.G1 - r.beta, 'the format'); at = [np.flatnonzero(p).tolist() for p in h.reshape(-1, 256)]
    return ct + put((C.G1 - z).ravel().tolist(), 20) + bytes(sum(at, [])).ljust(r.omega, b'\0') + bytes(np.cumsum([len(p) for p in at]).tolist())

LEFT = '''direction of attempt 9, indices of attempt 9, replies to Commit, request for Reveal, request for Score, replies to Score, request for Prove,
replies to Prove, replies to Answer, signature of the block: secret draws, whose byte order section G6 leaves to the build
sid: the dealer of coins of the tests
public key at row 211, kappa of party 0 at row 211: the deal for N > T, which stands in the tests
signature of a run at row 207, transcript of a run at row 207, signature of a run at row 211, transcript of a run at row 211: the engine and secret draws'''
UNREAD = '''Of the call, no test reads the nodes, challenges and scores of other blocks, parties and attempts.
At level 192 the reply to Answer must only be short once masks and share are taken off, and t0 at row 211 is read only as (t0 + 32) >> 6.'''
LEFT_WIDE = '''signature of a run at row 207, transcript of a run at row 207: the engine and secret draws
call: digest of the proof on the key block of party 1: this program verifies and does not prove'''
def first_lines(line, say, dg):
    for n in TABLE:
        r = Row(n); line(f'record {n}', dg(r.record))
        line(f'row {n}', f'm0 {r.m0} m1 {r.m1} b {r.b} constant {r.C} slack {r.slack} n1 {r.N1} level {r.level} far {r.far} half_t {r.half_t} lift {r.lift} root {r.root}')
    say('Table 2', [[r.number, r.m0, r.b, r.N1] for r in map(Row, TABLE)] == [list(v) for v in zip(*FOLLOWS.values())])
    seed = bytes([3]) * 64; line('lambda', dg(put(sum(lambdas(seed), [])))); line('upsilon of party 2', dg(put(sum(upsilon(seed, 2), []))))
    line('shifts of party 2, attempts 0 to 7', bytes(v for a in range(8) for v in shifts(seed, 2, a)).hex())
    line('rotation of party 2, block 5', dg(rotation(seed, 2, 5).astype('<i2').tobytes()))
    line('seed of a deal for rows 202 and 204', D('deal-list', bytes([7]) * 32, Row(202).record + Row(204).record, le(2**13 - 1, 4) + le(2**19 - 1, 4)).hex())
    three = lambda n: [bytes([i]) * n for i in (1, 2, 3)]; node = leaf_node(context(seed, 2, 5))
    line('root of three leaves and the path of leaf 2', dg(root_of(three(48), node, bytes(48)) + bytes(48) + node(*three(48)[:2])))
    line('root from sum 2 and the path 04, 05', dg(up(bytes([3]) * 64, 2, [bytes([4]) * 64, bytes([5]) * 64], sum_node)))
    line('root of three sums', dg(root_of(three(64), sum_node, bytes(64))))
    lean = open(HERE + '/../../proofs/glaze-lean.md').read().split('*A comb of 64 points.*')[1].split('```')[1]
    for n, w, text in ((8, 1, open(HERE + '/../../code/calc/variants/comb-128.txt').read()), (18, 0, lean)):
        comb = [int(v) for v in re.findall(r'\d+', text)]; name = f'5000 quartets, chain {n}, {len(comb)} points'; count, pairs, places = layout(20000, n, w)
        line(f'comb of {len(comb)} points', dg(b''.join(le(v, 8) for v in comb))); line('layout of ' + name, f'{count} {len(pairs)}')
        line('pairs of ' + name, dg(bytes(sum(pairs, ())))); line('places of the last coin of ' + name, dg(b''.join(le(v, 4) for v in [19999] + places)))
        runs = [program(comb, J) for J in range(len(comb))]
        say(f'the program gives each of {len(comb)} points, on each twin once', [v for v, _ in runs] == comb and len(set(runs[0][1])) == len(runs[0][1]) == 7 + 8 * w)
def plain_lines(line, say, given, dg, raw, rho, keys, pieces, kappa, g, T0):
    T0[211] = 4096 - np.array(get(given('4096 less t0 at row 211'), 1536, 13, None)).reshape(6, 256)
    r = Row(207); line('kappa of party 0 at row 207', dg(np.array(kappa[0], '<i4').tobytes())); x = np.array(pieces[3], '<i8').tobytes()
    line('entry of party 3 at row 207', dg(D('entry', g, b'\1', b'\3', r.record, le(31, 4), le(1, 4), x, x, np.array(kappa[3], '<i4').tobytes(),
                                             b''.join(keys[min(3, j), max(3, j)] for j in range(5)))))
    for n in (211, 207):
        r = Row(n); A = matrix(r, rho); F = File(raw, A); sn = bytes([n]) + D('steer-name', r.record, G('basis', rho, raw).read(64), bytes(64))
        line(f'steering name at row {n}', sn.hex()); d = H('test', bytes([n]))
        for i in range(3):
            p = steer(r, F, A, T0[n], bytes([i]) * 64, [[d.below(2048) for _ in range(256)] for _ in range(r.k)])
            line(f'pick {i} at row {n}', p[1].hex()); line(f'score of pick {i} at row {n}', str(p[0]))
    d = H('test-first'); x = [[d.below(2048) for _ in range(256)] for _ in range(8)]; x[0][0] = 768; p = steer(r, F, A, T0[207], bytes([9]) * 64, x)
    line('pick with the first cell 768 at row 207', p[1].hex()); line('score of this pick', str(p[0]))
    for name, b in (('reduced', raw), ('unit', bytes(618304) + b'\1' + bytes(767))):
        out = [trial(r, f, A, G('basis', rho, b).read(64), n) for f in [File(b, A)] for n in range(6)]
        line(f'verdicts of trials 0 to 5 of Rate at row 207, file {name}', bytes(v for v, _ in out).hex())
        line(f'picks of these trials, file {name}', dg(b''.join(c for _, c in out)))
    # A session of one block at the count 3: the fields of the task, and the secrets that follow from the fresh bytes of the tests.
    task, sid = given('pool: task'), given('pool: sid'); name = D('pool-task', b''.join(le(v, 4) for v in (1, 2, 8, 128)), le(r.far, 8), sn)
    say('the task holds design, committee and name', all(v in task for v in (b'glaze/jn', g, name)))
    fresh = [hashlib.shake_256(b'harness/seed' + le(3, 8) + b'glaze-joined/vectors/pool/%d' % i).digest(64) for i in range(5)]
    start = [H('pool-coins', hedge(keys, g, i, 0, task + le(3, 8), fresh[i])).read(192)[128:] for i in range(5)]
    line('pool: secrets', b''.join(H('list', start[i], sid, le(i, 2)).read(32) for i in range(5)).hex())
def main(path):
    V = vectors(path); seen, bad, why = set(), [], []
    dg = lambda b: hashlib.shake_256(b).hexdigest(32)
    def say(name, ok): print('pass' if ok else 'FAIL', name, flush=True); bad.extend([] if ok else [name])
    def line(name, value): seen.add(name); say(name, V[name] == value)
    def given(name):  # two long values of level 228 stand in base 64
        seen.add(name); return base64.b64decode(V[name] + '==') if LV.level > 192 and 'Prove' in name else bytes.fromhex(V[name])
    def holds(f, *x):
        try: return f(*x) or True
        except Refused as e: why[:] = [str(e)]; return False
    def control(name, f, *x, modes=([], [1])):
        for HOLD[:] in modes: ok = not holds(f, *x); say(f'control, {name}{", challenges held" * len(HOLD)} ({why[0] if ok else "accepted"})', ok)
        HOLD[:] = []
    if 'level 228' in open(path).readline(): wide()
    plain, left_out, g_, sec = LV.level == 192, LEFT if LV.level == 192 else LEFT_WIDE, LV.dg, LV.sec
    for form in () if plain else ((1, 228), (2, 192), (2, 228), (3, 192), (3, 228)):
        line('record 207 of kind %d at level %d' % form, dg(Row(207, form).record))
    if plain: first_lines(line, say, dg)
    # The key of the tests: the first deal at row 207, under the seed of A that the file reduced was made for.
    raw = open(HERE + '/glaze-centred-reduced.bin', 'rb').read(); rho = bytes([1]) * 32; r = Row(207); A = matrix(r, rho)
    pieces, _, keys, kappa = deal(r, bytes(32)); s = np.array(pieces).sum(0); t = (np.array(times(A, s[:r.l])) + s[r.l:]) % q
    pk = rho + put(((t + 4095) >> 13).ravel().tolist(), 10); g = G('pool-group', pk).read(64); T0 = {207: (t + 4095) % 8192 - 4095}
    sn = b'\xcf' + D('steer-name', r.record, G('basis', rho, raw).read(64), bytes(64)); F = File(raw, A); line('public key at row 207', dg(pk))
    if plain: plain_lines(line, say, given, dg, raw, rho, keys, pieces, kappa, g, T0)
    else: line('steering name at row 207', sn.hex())
    # One call, first from its public bytes. Party 1 proves, and party 2 answers.
    c = lambda name: given('call: ' + name); sid = b'\x11' * 64; listed, secrets, ties, reply = dict(enumerate(cut(c('list'), 304))) if plain else {1: c('entry of party 1')}, c('secrets'), cut(c('ties'), 22), c('reply to Prove of party 1')
    say('five secrets, and each listed commitment opens on its secret', len(listed) == (5 if plain else 1) and len(secrets) == 5 * sec and all(D('toss-commit', sid, le(i, 2), secrets[i * sec:(i + 1) * sec]) == x[5 * g_:] for i, x in listed.items()))
    toss = D('toss', g, sn, b'\x12' * 64, secrets); line('call: toss', toss.hex()); head = sid[:8] + le(3, 4)
    reveal, score, first = c('request for Reveal'), c('request for Score'), c('request for Answer, head and links')
    X = {'sid': sid, 'last': b'\x13' * 64, 'toss': toss, 'set': [0, 1, 2, 3, 4], 'block': 3, 'message': b'm', 'pk': pk, 't0': put((4096 - T0[207]).ravel().tolist(), 13),
         'bound': reveal[12:], 'challenges': score[12:], 'prove': c('request for Prove'), 'all l': first[12:], 'links': c('links'), 'reply': reply[22:],
         'node': listed[1][3 * g_:4 * g_], 'tie': ties[1], 'key proof': c('proof on the key block of party 1') if plain else b'', 'key digest': listed[1][4 * g_:5 * g_]}
    say('heads and lengths', [(len(m), m[:12]) for m in (reveal, score, first)] == [(76, head), (140, head), (122, head)] and reply[:22] == first[34:56])
    say('the scores stand in the request for Prove', [get(x, 2)[1] for x in cut(c('replies to Score'), 11)] == get(X['prove'][-28:], 5))
    if plain: say('the proof on the key block holds', holds(key_holds, X, 1))
    out = holds(answer, r, F, A, X, 1); say('the call and the proof on the block hold', out)
    if not out: return 1
    label, pick, block, sent, salt = out; line('call: request for Answer to party 2, first proof', dg(le(len(X['reply']), 2) + X['reply']))
    if plain: line('call: signature', dg(holds(combine, r, A, pk, pick, c('sum of the replies to Answer')) or b''))
    # The same call from the coins that the test names.
    d = H('test-coins'); sh = [[d.below(P) for _ in range(16)] for _ in range(5)]; lam = lambdas(toss)
    for a in range(8): sh[0][a] = r.level + r.window // 2 - sum(x[a] for x in sh[1:])
    for (i, j), key in keys.items():
        d = H('pads', key, sid, le(i, 2), le(j, 2))
        for at in (0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15) * (i < j): v = d.below(P); sh[i][at] += v; sh[j][at] -= v
    link = [[(x[8 + n] + sum(lam[p][n % 4] * x[n // 4 * 4 + p] for p in range(4))) % P for n in range(8)] for x in sh]
    line('call: links', put([sum(v) % P for v in zip(*link)]).hex()); say('each l follows from the padded shares', X['all l'] == b''.join(put(x[4:]) for x in link))
    draws = [(d.read(sec), d.read(32), [d.below(P) for _ in range(4)], cut(d.read(128), 32)) for i in range(5) for d in [H('list', bytes([32 + i]) * 64, sid, le(i, 2))]]
    line('call: secrets', b''.join(x[0] for x in draws).hex())
    line('call: ties', b''.join(put(((np.array(upsilon(toss, i), dtype=object) @ hat(kappa[i]) + draws[i][2]) % P).tolist()) for i in range(5)).hex())
    say('the seeds of the pads follow from the hedge', cut(X['prove'][2894:2894 + 5 * sec], sec) == [
        H('commit', x, hedge(keys, g, i, 2, x + head, b'\7' * 32)[:sec]).read(sec) for i in range(5) for x in [context(sid, i, 3)]])
    say('each listed digest of a key block follows from its seed', all(commit(context(sid, i, 2**32 - 1), draws[i][1], key_places(kappa[i], draws[i][2]), 76, 3)[0] == x[4 * g_:5 * g_] for i, x in listed.items()))
    ctx, seed = context(sid, 1, 3), draws[1][3][3]; made, u = commit(ctx, seed, dict(enumerate(hat(kappa[1]) + draws[1][2])), 49, 2)
    say('the digest of the block and the salt follow from its seed', (made, R('leaf-salt', string(ctx), string(seed), string(le(7, 8))).read(32)) == (block, salt))
    say('the leaf holds the padded shares', [(u[p] + v) % P for p, v in zip(LEAF, sent)][259:] == [v % P for v in sh[1][4:8] + sh[1][12:]])
    def nonce(label):  # the response less its masks and c times the share is the first part of a nonce, of deviation 42,500
        y = np.array(get(c('reply to Answer of party 2'), 1792, 20, PP)) - np.concatenate([mul(C.ball(pick[1], r.tau), p) for p in pieces[2][:7]])
        for j in (0, 1, 3, 4): y -= np.array([num(v) % PP for v in cut(H('mask', keys[min(2, j), max(2, j)], label).read(17920), 10)]) * (1 if j > 2 else -1)
        return abs((y + PP // 2) % PP - PP // 2).max() < 2**18
    if plain: say('the response less its masks is short', nonce(label))
    # Controls: one changed byte in each part, and one constraint left out, at the ends of each group.
    HOLD[:] = [1]; say('both proofs hold with their challenges held', holds(answer, r, F, A, X, 1) and (not plain or holds(key_holds, X, 1))); HOLD[:] = []
    flip = lambda b, at: b[:at] + bytes([b[at] ^ (128 if at == len(b) - 1 else 1)]) + b[at + 1:]
    def fields(names, bits, start=0):
        for n, size in zip(names.split(','), bits): yield n, start // 8 + 1; start += size
    after = lambda rows, layers, n=LV.pt: (44 * n * deg(), 32, 44 * n * (rows + 1 + 3 * n), 44 * n * layers * LV.pos, 32, 748 * layers * LV.pos, 0)
    parts = [(n, 0, n) for n in ('sid', 'last', 'toss', 'message', 'pk', 'bound', 'node', 'tie', 'all l')] + [('sid', 63, 'sid, last byte'), ('links', 22, 'links'), ('challenges', 64, 'challenge')]
    parts += [('prove', at, n) for n, at in (('head', 0), ('block', 8), ('k', 12), ('sum', 14), ('path', 2830), ('seeds', 2894), ('last byte of a seed', 2893 + sec), ('score of the prover', 2900 + 5 * sec), ('unused bits', 2921 + 5 * sec))]
    parts += [('reply', at, n) for n, at in fields('path,root,test,leaf,salt,masked y,z,later,bits,Q,counter,values,masked values,counter,columns,nodes',
              (8 * g_, 8 * g_, 44 * LV.eta * tested(49, 2), 11748, 256, 44 * LV.m, 26 * LV.m, 5852, 215, *after(49, 2)))] + [('reply', len(X['reply']) - 1, 'unused bit')]
    for part, at, n in parts: control(f'{part}: {n}', answer, r, F, A, {**X, part: flip(X[part], at)}, 1, modes=([], [1])[:1 + (part in ('reply', 'tie', 'toss') or at == 2900 + 5 * sec)])
    say('control, t0', open_pick(r, F, A, X)); control('another party', answer, r, F, A, X, 2)
    if plain: control('key block, another party', key_holds, X, 2)
    parts = [(n, 0, n) for n in ('sid', 'toss', 'tie', 'key digest')] + [('key proof', LV.key - 1, 'padding')] + [('key proof', at, n) for n, at in fields(
        'root,test,Q,counter,values,masked values,counter,columns,nodes', (8 * g_, 44 * LV.eta * tested(76, 3), *after(76, 3)))]
    for part, at, n in parts * plain: control(f'key block, {part}: {n}', key_holds, {**X, part: flip(X[part], at)}, 1)
    if plain: say('control, label', not nonce(flip(label, 0))); total = c('sum of the replies to Answer')
    if plain: say('control, sum', dg(holds(combine, r, A, pk, pick, flip(total, 0)) or b'') != V['call: signature'])
    for some, f, x in (((0, *range(214, 225), *range(351, 365), 363 + LV.m), answer, (r, F, A, X, 1)), ((0, *range(1285, 1290)) * plain, key_holds, (X, 1))):
        for n in some: DROP[:] = [n]; control(f'{f.__name__} with no constraint {n}', f, *x, modes=([1],)); DROP[:] = []
    out = {n for row in left_out.replace(',\n', ', ').split('\n') for n in row.rsplit(': ', 1)[0].split(', ')}
    say('each other line is named as left out', set(V) - seen == out); print('left out:', left_out, UNREAD, sep='\n'); print(len(bad), 'failed'); return int(bool(bad))
def open_pick(r, F, A, X):  # one changed entry of t0 can leave the pick as it is, so this control reads its score
    t0 = X['t0'][:417] + bytes([X['t0'][417] ^ 16]) + X['t0'][418:]
    try: return open_call(r, F, A, {**X, 't0': t0})[3][0] != open_call(r, F, A, X)[3][0]
    except Refused: return True

if __name__ == '__main__': sys.exit(main(sys.argv[1]))
