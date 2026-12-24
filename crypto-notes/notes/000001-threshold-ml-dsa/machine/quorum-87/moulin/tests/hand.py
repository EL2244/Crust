"""A coordinator by hand for one phase, with the means of a cheating coordinator and of corrupt holders (their pair keys); used by plays.py and erased.py."""
import hashlib, struct, itertools, os, pickle, numpy as np
from world import CProc
P, Q = 16291530649, 8380417
C0 = hashlib.new('KECCAK-KMAC-256'); C0.update((bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-87 v1').ljust(136, b'\0'))
def blk(l, x, n, b=0): h = C0.copy(); h.update(bytes([l, b % 256, b // 256]) + x); return h.digest(n)
cs = lambda l, x, n: b''.join(blk(l, x, min(4096, n - 4096 * b), b) for b in range(-(-n // 4096)))
xor = lambda a, b: bytes(np.frombuffer(a, np.uint8) ^ np.frombuffer(b[:len(a)], np.uint8)); lenP = lambda n: 9 * (n // 2) + 5 * (n % 2)
def dec(b, n): return [int.from_bytes(b[9 * (k // 2):9 * (k // 2) + 9], 'little') >> 34 * (k % 2) & (1 << 34) - 1 for k in range(n)]
def enc(v): return b''.join((v[k] + (v[k + 1] << 34)).to_bytes(9, 'little') if k + 1 < len(v) else v[k].to_bytes(5, 'little') for k in range(0, len(v), 2))
code = lambda *c: b''.join(struct.pack('<H', x) for x in c); mask = lambda l: sum(1 << i for i in set(l)).to_bytes(16, 'little'); state = lambda p: int(p.store[0][0])
def H(first, key, n):
    k = b''.join(x.to_bytes(5, 'little') for x in key); return b''.join(hashlib.shake_256(bytes([first - c // 256]) + k + bytes([c % 256])).digest(64) for c in range(-(-n // 64)))[:n]
def at(pts, x, m=P):
    """the value at x of the polynomial through pts = {point: list of values}"""
    s = None
    for a, v in pts.items():
        w = 1
        for b in pts:
            if b != a: w = w * (x - b) * pow(a - b, -1, m) % m
        s = [w * y % m for y in v] if s is None else [(z + w * y) % m for z, y in zip(s, v)]
    return s
def fits(pts, d, m=P): k = list(pts); b = {a: pts[a] for a in k[:d + 1]}; return all(at(b, a, m) == list(pts[a]) for a in k[d + 1:])
def lite(s):
    """a clone of a ready process: the room of the engine holds zeros"""
    p = CProc(s.B); p.who = s.who; p.store = [np.zeros(x.size, np.uint8) for x in s.store]
    for k, a, b in parts(s): p.store[k][a:b] = s.store[k][a:b]
    return p
def parts(s): o, e, z = (int(x) for x in s.store[0][9008:9032].view(np.uint64)); return (0, 0, 401696), (1, 0, 85672 + e), (0, 108800 + o, 208800 + o), (1, 85672 + z, 505672 + z)
seen = lambda p, n=4: [bytes(p.store[k][a:b]) for k, a, b in parts(p)[:n]]
class Batch:
    def __init__(s, W, d, fp, B):
        s.W, s.d, s.B = W, d, B; s.T, s.f, s.N, s.b = W.com[d]; s.P = {p.who[1]: p for p in B['procs']}; s.H = sorted(s.P); s.w = len(s.H); pub = B['procs'][0].store[0]
        s.t = max(s.T, 2 * s.f + 1, (s.w + s.b + 1) // 2); s.gap = 2 * s.t - s.w; s.rid, s.th = bytes(pub[9216:9280]), bytes(pub[9280:9344]); s.valid = [t for t in range(80) if pub[108800 + t] == 1]
        s.sec = {i: next(x[1] for x in W.files[d, i] if x[0][:64] == fp[:64]) for i in s.H}
    def key(s, i, j): return s.sec[i][23232 + 64 * j:][:64]
    def fresh(s, l=None): return {i: lite(s.P[i]) for i in (s.H if l is None else l)}
    def late(s, l, k, p, o, n):
        """values o .. o + n of phase p in the range of the owner l toward k"""
        a = (1 << 18) * (1 if l < k else 2) + 8192 * p + o; b = blk(75, s.key(l, k) + s.rid + bytes([min(l, k), max(l, k), 0]), 4096, a // 512); r = []
        for u in range(a % 512, a % 512 + n): r.append(int.from_bytes(b[64 * (u // 8):][:64], 'little') * P ** (u % 8) % (1 << 512) * P >> 512)
        return r
    def K(s, l, p, j, o):
        xi = [sum(v) % P for v in zip(*(s.late(l, k, p, 7680, 60) for k in s.H if k != l))]
        return [(o * xi[20 * j + e] + sum(xi[20 * u + 10 + e] for u in range(j + 1))) % P for e in range(10)]
def ready(W, d, com, S, kap, w):
    """a key and a ready batch; with READY=DIR they are kept there and taken again, by builds that differ in the online phase only"""
    f = os.environ.get('READY') and '%s/%s.ready' % (os.environ['READY'], '-'.join(map(str, list(com) + S + [kap, w])))
    if f and os.path.exists(f):
        W.com[d], (fp, W.files, l) = com, pickle.load(open(f, 'rb')); procs = []; W.procs = []
        for who, size, cut in l:
            p = W.b.proc(); p.who = who; p.store = [np.zeros(x, np.uint8) for x in size]; procs.append(p)
            for k, a, x in cut: p.store[k][a:a + x.size] = x
    else:
        W.committee(d, *com); fp = W.keygen(d); procs = W.batch(d, fp, S=S, kap=kap, w=w)['procs'][:w]
        if f: pickle.dump((fp, W.files, [(p.who, [x.size for x in p.store], [(k, a, p.store[k][a:b]) for k, a, b in parts(p)]) for p in procs]), open(f, 'wb'))
    return Batch(W, d, fp, dict(procs=procs))
class Phase:
    """procs: the processes that are called, by party"""
    def __init__(s, B, procs, M, I=(0, 1, 2), p=0, U=None, A=None):
        s.B, s.P, s.M, s.I, s.p, s.n = B, procs, M, list(I), p, len(I); s.U, s.A = list(B.H if U is None else U), list(B.H if A is None else A); s.req = mask(s.U) + mask(s.A) + code(*I, 1024 + p)
        s.th1 = cs(67, B.th + bytes([s.n + 1]) + s.req[32:] + s.req[:32] + M, 64); s.th2 = cs(66, s.th1 + bytes(12), 64); s.L = 1 + 10 * (3 * B.w - 3 * B.f - 2)
        s.m1, s.vt, s.sum, s.e, s.tag, s.m3, s.part, s.keys, s.z, s.b, s.chal = {}, {}, {}, [0, {}, {}], [0, {}, {}], {}, [{}, {}, {}], {}, {}, [], None
    def G(s, i): return [j for j in s.B.H if j != i]
    def call(s, i, e, x, m=b''): return s.B.W.call(s.P[i], e, x, m)
    def begin(s, l=None):
        for i in (s.P if l is None else l):
            m = s.call(i, 'begin' if i in s.A else 'assist', s.req, s.M)
            if m: s.m1[i] = m; s.vt.update({(i, j): m[64 * u:64 * u + 64] for u, j in enumerate(s.G(i))})
    def forge(s, c):
        """the view tags of the corrupt holder c"""
        s.vt.update({(c, j): cs(81, s.B.key(c, j) + s.th1 + bytes([c, j, 2]), 64) for j in s.G(c)})
    def slots(s, i, l=None): return bytes([s.p, 0]) + b''.join(s.vt.get((j, i), bytes(64)) if l is None or j in l else bytes(64) for j in s.G(i))
    def opens(s, i, k):
        c = s.m1[i][64 * (s.B.w - 1):]; x = xor(c, cs(82, k + s.th1 + bytes([i, 2]), len(c)))
        if any(x[:64]): return False
        s.sum[i] = k; s.e[1][i] = dec(x[64:109], 10); s.tag[1].update({(i, j): x[109 + 32 * u:][:32] for u, j in enumerate(s.G(i))}); return True
    def unseal(s):
        """sums of all subsets of the tags that came, then unseal; the result lists the open seals"""
        for i in s.m1:
            got = [s.vt[j, i] for j in s.G(i) if (j, i) in s.vt]
            for r in range(len(got), -1, -1):
                for c in itertools.combinations(got, r):
                    k = bytes(64)
                    for x in c: k = xor(k, x)
                    if i not in s.sum: s.opens(i, k)
            if i not in s.sum:
                o = s.call(i, 'phase', s.slots(i)); assert len(o) in (16, 80) and o[:16] == mask(j for j in s.G(i) if (j, i) in s.vt), (i, o)
                if o[16:]: assert s.opens(i, o[16:])
        return sorted(s.sum)
    def list(s, r, add={}):
        b = {j + 1: s.e[r][j] for j in sorted(s.e[r])[:s.B.f + 1]}; return {j: [(x + y) % P for x, y in zip(at(b, j + 1), add.get(j, []) + [0] * 10)] for j in s.B.H}
    def com(s, C): return bytes(8) + struct.pack('<H', len(C)) + b''.join(bytes([j]) + struct.pack('<II', len(C[j]), 0) + enc(C[j]) for j in sorted(C)) + b'\0'
    def reply(s, r, i, C=None, l=None, tags={}, lk=None, k=None):
        V = bytes(22) + struct.pack('<H', s.B.w - 1) + b''.join(bytes([j]) + tags.get(j, s.tag[r].get((j, i), bytes(32)) if l is None or j in l else bytes(32)) for j in s.G(i))
        return bytes([s.p, r] + ([4 ** s.n - 1 if lk is None else lk] if r == 2 else [])) + s.com(C or s.list(r)) + V + ((k or s.sum[i]) if r == 1 else b'')
    def one(s, l=None):
        C = s.list(1); s.th3 = cs(66, s.th2 + s.com(C) + b'\0', 64); h = lenP(2 * s.n)
        for i in (s.sum if l is None else l):
            m = s.call(i, 'phase', s.reply(1, i, C))
            if m: s.e[2][i] = dec(m[:h], 2 * s.n); s.tag[2].update({(i, j): m[h + 32 * u:][:32] for u, j in enumerate(s.G(i))})
        return bool(s.e[2])
    def two(s, l=None, lk=None):
        s.lk = 4 ** s.n - 1 if lk is None else lk
        for i in (s.e[2] if l is None else l):
            m = s.call(i, 'phase', s.reply(2, i, lk=lk))
            if m: s.m3[i] = m; s.part[0][i] = dec(m[:lenP(s.L)], s.L)
    def shut(s, i):
        """the strings of message 3: {('part', j) or ('encresp', g): (first byte of H, bytes)}"""
        o = lenP(s.L); r = {}
        for j in range(1, s.n): r['part', j] = 250 - 2 * j, s.m3[i][o:o + 64 + lenP(s.L)]; o += 64 + lenP(s.L)
        for g in range(2 * s.n): l = 5440 if s.lk >> g & 1 else 64; r['encresp', g] = 254 - g, s.m3[i][o:o + l]; o += l
        assert o == len(s.m3[i]); return r
    def term(s, j, k, l): u = s.G(k).index(l); return s.part[j][k][1 + 10 * u:11 + 10 * u]
    def rest(s, j, l, k, z):
        w, f = s.B.w, s.B.f; u = s.G(l).index(k) - f * (1 + z); o = 10 * w + 1 + z * 10 * (w - 1 - f)
        return s.part[j][l][o + 10 * u:o + 10 * u + 10] if u >= 0 else [0] * 10
    def row(s, j, l):
        F = {k + 1: [(y + a * s.part[j][k][0] + z) % P for y, a, z in zip(s.term(j, k, l), s.rest(j, l, k, 0), s.rest(j, l, k, 1))] for k in s.part[j] if k != l}
        F[l + 1] = s.part[j][l][10 * s.B.w - 9:10 * s.B.w + 1]; return F
    def rows(s):
        """opens parts in turn, then the encrypted shares of the response of the challenge; all points must fit"""
        f = s.B.f; old = {l: [0] * 10 for l in s.m3}
        for j in range(s.n):
            x = {k + 1: s.part[j][k][:1] for k in s.part[j]}; assert fits(x, f); b = at(x, 0)[0]; assert b in (0, 1, P - 1), b; s.b.append(b)
            if not b and j == s.n - 1: s.chal = 6; return
            use = ('part', j + 1) if not b else ('encresp', 2 * j + (b != 1))
            for l in s.m3:
                F = s.row(j, l); assert fits(F, 2 * f); old[l] = [(u + v) % P for u, v in zip(at(dict(list(F.items())[:2 * f + 1]), 0), old[l])]; s.keys[l, use] = old[l]
                c, y = s.shut(l)[use]; y = xor(y, H(c, old[l], len(y))); assert not any(y[:64]), (l, use)
                if not b: s.part[j + 1][l] = dec(y[64:], s.L)
                elif y[64:]: s.z[l] = [int.from_bytes(y[64 + 3 * u:67 + 3 * u], 'little') for u in range(1792)]
            if b: s.chal = use[1]; assert fits({l + 1: s.z[l][::40] for l in s.z}, f, Q); return
    def freeing(s, i, bit=0): return bytes([s.p, s.chal, bit]) + enc(s.keys.get((i, ('encresp', s.chal)), [0] * 10))
    def notice(s): return bytes([s.p, 6, 0]) + bytes(45)
    def whole(s, free=True):
        s.begin(); s.unseal()
        if not s.one(): s.chal = 6
        else: s.two(); s.rows()
        if free: [s.call(i, 'free', s.freeing(i) if i in s.m3 else s.notice()) for i in s.m1]
        return s
    def back(s): return [c + 32 for c in s.I[s.chal // 2 + 1:]]
