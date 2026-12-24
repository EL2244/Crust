"""heard.py OUT [ROUNDS]: hear on stored shares with chosen pair keys, byte for byte against forms written here after Model/RO/Hear.lean and Moulin/Hear.lean; failing tests and
hostile inputs; an adversary with the keys of f parties, which must never be shown the key of an honest pair; controls."""
import sys, os, struct, hashlib, random, mmap, ctypes
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import numpy as np; from cproc import Lib, encP, encQ, P, Q
L = Lib(sys.argv[1]); ROUNDS = int(sys.argv[2]) if len(sys.argv) > 2 else 1500; R = random.Random(7); res = []; calls = bad = loud = 0; E = 'j_hear' if L.l.lib_find(b'j_heare') < 0 else 'j_heare'
C0 = hashlib.new('KECCAK-KMAC-256'); C0.update((bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-65 v1').ljust(136, b'\0'))
def cs(l, x, n, b=0): h = C0.copy(); h.update(bytes([l, b & 255, b >> 8]) + x); return h.digest(n)
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
lenP = lambda n: 9*(n//2) + 5*(n % 2); encV = lambda p, q=(): struct.pack('<II', len(p), len(q)) + encP(p) + encQ(q); B = lambda *x: bytes(x); Z = bytes(32)
def decP(b, n):
    v = [int.from_bytes(b[9*(k//2):9*(k//2) + 9], 'little') >> 34*(k % 2) & (1 << 34) - 1 for k in range(n)]
    return v if len(b) == lenP(n) and max(v, default=0) < P and encP(v) == b else None
def late(k, rid, i, j, n):
    x = int.from_bytes(cs(75, k + rid + B(min(i, j), max(i, j), 0), 4096, n//512)[n % 512//8*64:][:64], 'little'); return x*P**(n % 8) % 2**512*P >> 512
def term(k, rid, i, j, p, h, x): o = 2**18*(1 if i < j else 2) + 8192*p + 7740 + 20*h; return [(late(k, rid, i, j, o + e)*x + late(k, rid, i, j, o + 10 + e)) % P for e in range(10)]
runh = lambda k, rid, i, j: (lambda y: cs(77, cs(73, k + y, 64) + y, 192))(rid + B(min(i, j), max(i, j)))
note = lambda k, cx, a, b, who: cs(74, k + cx + B(a, b, 14) + encV([who]), 32)
ticket = lambda k, rid, i, j, p, h, ys: cs(74, k + rid + B(i, i, 14) + encV([j, p, h] + ys), 32)
ctx = lambda d, name, dg: cs(71, b'\1' + d + name + dg, 64)
def value(k, i, j, ty, X):
    if ty == 0: return cs(83, cs(81, k + X[:64] + B(j, i, X[64]), 64) + X[:64] + B(j, i), 64)
    if ty == 1: return cs(74, k + X[:64] + B(j, i) + X[64:], 32)
    if ty == 2: return runh(k, X, i, j)
    return encP(term(k, X[:64], i, j, X[64], X[65], decP(X[66:], 1)[0]))
def claim(b):
    """name, i, j, fp, ty, X, tau of the bytes of a claim, or None"""
    if len(b) < 196 or b[0] != 5 or b[131] > 3: return None
    ty = b[131]; n = (64, 32, 192, 45)[ty]; X, tau = b[132:len(b) - n], b[len(b) - n:]
    if ty == 0: ok = len(X) == 65 and X[64] <= 2
    elif ty == 2: ok = len(X) == 64
    elif ty == 3: ok = len(X) == 71 and X[64] < 24 and X[65] < 3 and decP(X[66:], 1) and decP(tau, 10)
    else:
        o = 65; ok = len(X) >= 73 and X[64] <= 16 and X[64] != 14
        if ok and X[64] == 16: o = 66 + 256*X[65]; ok = X[65] <= 6 and len(X) >= o + 8 and set(X[66:o]) <= {0, 1, 255}
        if ok:
            a, c = struct.unpack_from('<II', X, o); y = X[o + 8:]
            ok = a <= 2**15 and c <= 2**15 and len(y) == lenP(a) + 3*c and decP(y[:lenP(a)], a) is not None and all(int.from_bytes(y[t:t + 3], 'little') < Q for t in range(lenP(a), len(y), 3))
    return (b[1:65], b[65], b[66], b[67:131], ty, X, tau) if ok else None
def model(inp, msg, priv):
    if len(msg) != 6637 or len(priv) != 25280 or len(inp) < 66: return b''
    name, d = msg[:64], msg[6624:6632]; T, f, N, b, me = msg[6632:]; f -= 192; n0 = max(T, 2*f + 1)
    if not (1 <= f < T and n0 <= N <= 128 and f < b <= n0 and me < N) or inp[:64] != name or inp[64] != me: return b''
    k = lambda j: priv[17088 + 64*j:][:64]; G = [l for l in range(N) if l != me]; kind, r = inp[65], inp[66:]
    def vouched(cx, i, s): ok = [l for l in G if s[32*l:32*l + 32] == note(k(l), cx, l, me, i)]; return i in ok or len(ok) > f
    if kind == 0:
        if r: return b''
        fps = b''.join(runh(k(l), name, me, l)[:64] for l in G); cx = ctx(d, name, cs(71, b'\2' + name + B(me) + fps, 64)); return fps + b''.join(note(k(l), cx, me, l, me) for l in G)
    if kind == 2:
        if len(r) != 98 or r[0] not in G or r[0] == r[1] or r[1] >= N: return b''
        i, j, cx = r[0], r[1], ctx(d, name, r[2:66]); return b'\0' if r[66:] != note(k(i), cx, i, me, i) else b'\1' + (note(k(j), cx, me, j, i) if j != me else b'')
    if kind == 4: return B(vouched(ctx(d, name, r[1:65]), r[0], r[65:])) if len(r) == 65 + 32*N and r[0] in G else b''
    if kind not in (1, 3): return b''
    n = 32*N if kind == 3 else 32*(r[131:132] == b'\3'); st, s = r[:max(len(r) - n, 0)], r[max(len(r) - n, 0):]; c = claim(st)
    if not c or c[0] != name: return b''
    _, i, j, fp, ty, X, tau = c; o = j if kind == 1 else i
    if (i if kind == 1 else j) != me or o not in G: return b''
    cx = ctx(d, name, cs(71, st, 64)); same = tau == value(k(o), i, j, ty, X); true = fp == runh(k(o), name, i, j)[:64]
    if kind == 3: return k(o) if vouched(cx, i, s) and true and same else b''
    if ty == 3 and s != ticket(k(o), X[:64], i, j, X[64], X[65], decP(X[66:], 1) + decP(tau, 10)): return b''
    return b''.join(note(k(l), cx, me, l, me) for l in G) if true and not same else b''
def room(n=1 << 19):
    a = np.frombuffer(mmap.mmap(-1, n + 8192), np.uint8)
    for o in (0, n + 4096): assert not ctypes.CDLL(None).mprotect(ctypes.c_void_p(a.ctypes.data + o), 4096, 0)
    return a[4096:n + 4096]
ROOM = [room() for _ in range(3)]
def fenced(a, b): a = a[len(a) - len(b):] if calls % 3 else a[:len(b)]; a[:] = np.frombuffer(b, np.uint8); return a      # inputs touch a page that faults
def run(inp, msg, priv):
    """the code; its reply must be that of the model, and its reveals a start of those in Wire.shown: one verdict at most"""
    global calls, bad, loud
    o, x = L.entry(E, [np.zeros(0, np.uint8)]*2, *map(fenced, ROOM, (inp, msg, priv)), b''); calls += 1; w = model(inp, msg, priv)
    k = inp[65] if w else 4; n = len(w)*2//3; may = ([w[:n], w[n:]], [b'\1', w], [w[:1], w[1:]][:1 + (w != b'\0')], [b'\1', w], [w or b'\0'])[k]; rev = [v[:1] if len(v) == 8 and not any(v[1:]) else v for v in L.reveals]
    if o != w or x or L.replies != 1 or rev != may[:len(rev)]:
        bad += 1; loud += len(o) > len(w) and any(o[1:]); bad > 20 or print('DIFFERS kind', inp[65:66].hex(), 'type', inp[197:198].hex(), 'lengths', len(inp), len(o), len(w), 'reveals', [len(v) for v in L.reveals], flush=True)
    return o
class Com:
    def __init__(s, T, f, N, b, d=None, name=None, key=None):
        s.f, s.N, s.d, s.name = f, N, d or R.randbytes(8), name or R.randbytes(64); s.key = key or {(i, j): R.randbytes(64) for i in range(N) for j in range(i)}; pub = s.name + R.randbytes(1952) + bytes(4608) + s.d + B(T, 192 + f, N, b)
        s.file = lambda i: (pub + B(i), bytes(17088) + b''.join(s.k(i, j) if j != i and j < N else bytes(64) for j in range(128)))
    def k(s, i, j): return s.key[max(i, j), min(i, j)]
    def fp(s, i, j): return runh(s.k(i, j), s.name, i, j)[:64]
    def hear(s, i, kind, rest): return run(s.name + B(i, kind) + rest, *s.file(i))
    def X(s, ty):
        if ty == 0: return R.randbytes(64) + B(R.randrange(3))
        if ty == 2: return R.randbytes(64)
        if ty == 3: return R.randbytes(64) + B(R.choice([0, 23, R.randrange(24)]), R.randrange(3)) + encP([R.choice([0, 1, P - 1, R.randrange(P)])])
        nm = R.choice([0, 9, 10, 13, 15, 16, 16]); c = R.randrange(7)
        return R.randbytes(64) + B(nm) + (B(c) + bytes(R.choice((0, 1, 255)) for _ in range(256*c)) if nm == 16 else b'') + encV([R.randrange(P) for _ in range(R.randrange(12))], [R.randrange(Q) for _ in range(R.randrange(4))])
    def st(s, i, j, ty, true, X=None, fp=None):
        X = X or s.X(ty); v = value(s.k(i, j), i, j, ty, X)
        if not true: v = encP([(y + (e == R.randrange(10) or e == 9)) % P for e, y in enumerate(decP(v, 10))]) if ty == 3 else flip(v)
        return b'\5' + s.name + B(i, j) + (fp or s.fp(i, j)) + B(ty) + X + v
    def tk(s, st): c = claim(st); return ticket(s.k(c[1], c[2]), c[5][:64], c[1], c[2], c[5][64], c[5][65], decP(c[5][66:], 1) + decP(c[6], 10)) if c[4] == 3 else b''
    def cx(s, st): return ctx(s.d, s.name, cs(71, st, 64))
    def slots(s, m): return b''.join(m.get(l, Z) for l in range(s.N))
    def split(s, i, o): return {l: o[32*(l - (l > i)):][:32] for l in range(s.N) if l != i}
def flip(b, at=None): at = R.randrange(len(b)) if at is None else at; return b[:at] + B(b[at] ^ 1 << R.randrange(8)) + b[at + 1:]
put = lambda b, at, x: b[:at] + x + b[at + len(x):]
# all kinds and types
for T, f, N, b in ((2, 1, 3, 2), (3, 1, 4, 3), (3, 2, 7, 5), (17, 8, 25, 17), (128, 63, 128, 128), (2, 1, 128, 3)):
    c = Com(T, f, N, b); ok = True
    for i, j in ((0, N - 1), (N - 1, 0), (1, 2)):
        row = c.hear(i, 0, b''); dg = cs(71, b'\2' + c.name + B(i) + row[:64*(N - 1)], 64); nt = c.split(i, row[64*(N - 1):]); W = [l for l in range(N) if l not in (i, j)][-f - 1:]
        ok &= len(row) == 96*(N - 1) and c.hear(j, 2, B(i, j) + dg + nt[j]) == b'\1' and c.hear(j, 4, B(i) + dg + c.slots({i: nt[j]})) == b'\1' and c.hear(j, 4, B(i) + dg + c.slots({})) == b'\0'
        ps = {l: c.hear(l, 2, B(i, j) + dg + nt[l])[1:] for l in W}; ok &= c.hear(j, 4, B(i) + dg + c.slots(ps)) == B(len(W) > f) and c.hear(j, 4, B(i) + dg + c.slots(dict(list(ps.items())[:f]))) == b'\0'
        for ty in range(4):
            st = c.st(i, j, ty, False); o = c.hear(i, 1, st + c.tk(st)); n = c.split(i, o); ok &= len(o) == 32*(N - 1) and c.hear(j, 3, st + c.slots({i: n[j]})) == b''
            st = c.st(i, j, ty, True); cx = c.cx(st); ok &= c.hear(i, 1, st + c.tk(st)) == b''
            ok &= c.hear(j, 3, st + c.slots({i: note(c.k(i, j), cx, i, j, i)})) == c.k(i, j)                      # a lying accuser
            ps = {l: c.hear(l, 2, B(i, j) + cs(71, st, 64) + note(c.k(i, l), cx, i, l, i))[1:] for l in W}
            ok &= c.hear(j, 3, st + c.slots(ps)) == (c.k(i, j) if len(W) > f else b'') and c.hear(j, 3, st + c.slots(dict(list(ps.items())[:f]))) == b''
    say('N %d, f %d: rows, true and false claims of each type, passes of f and f + 1 witnesses' % (N, f), ok)
# each test apart: inputs that pass, with one change
c = Com(3, 2, 7, 4); i, j = 5, 2
def acc(st, tk=None): return c.hear(i, 1, st + (c.tk(st) if tk is None else tk))
def shw(st): return c.hear(j, 3, st + c.slots({i: note(c.k(i, j), c.cx(st), i, j, i)}))
for ty in range(4):
    f_, t_ = c.st(i, j, ty, False), c.st(i, j, ty, True); tk = c.tk(f_); ch = [('first byte %d' % x, lambda s, x=x: B(x) + s[1:]) for x in (0, 1, 2, 4, 6, 255)] + [('name', lambda s: flip(s, 1)), ('last byte of name', lambda s: flip(s, 64)),
        ('i = j', lambda s: put(s, 65, B(j, j))), ('i = j at i', lambda s: put(s, 65, B(i, i))), ('ends swapped', lambda s: put(s, 65, B(j, i))), ('i = N', lambda s: put(s, 65, B(7))), ('j = N', lambda s: put(s, 66, B(7))),
        ('128 + i', lambda s: put(s, 65, B(128 + i))), ('128 + j', lambda s: put(s, 66, B(128 + j))), ('fp', lambda s: flip(s, 67)), ('last byte of fp', lambda s: flip(s, 130)), ('fp of another pair', lambda s: put(s, 67, c.fp(i, 0))),
        ('type 4', lambda s: put(s, 131, b'\4')), ('a byte less', lambda s: s[:-1]), ('a byte more', lambda s: s + b'\0')]
    got = [w for w, g in ch if acc(g(f_), tk) or shw(g(t_))]; say('type %d: controls pass, changed claims are refused' % ty, acc(f_) and shw(t_) and not got, str(got or ''))
    got = [t for t in range(len(value(c.k(i, j), i, j, ty, claim(t_)[5]))) if shw(flip(t_, len(t_) - 1 - t))]; say('type %d: each byte of tau is compared' % ty, not got, str(got or ''))
y = R.randbytes(64); mk = lambda ty, X, true: b'\5' + c.name + B(i, j) + c.fp(i, j) + B(ty) + X + (lambda v: v if true else flip(v))(cs(74, c.k(i, j) + X[:64] + B(j, i) + X[64:], 32) if ty else value(c.k(i, j), i, j, 0, X))
for what, ty, X in (('w = 3', 0, y + b'\3'), ('the name 14', 1, y + b'\16' + encV([i])), ('the name 17', 1, y + b'\21' + encV([])), ('seven challenges', 1, y + b'\20\7' + bytes(1792) + encV([])), ('a challenge byte 2', 1, y + b'\20\1\2' + bytes(255) + encV([])),
        ('a value P', 1, y + b'\11' + encV([P])), ('a second value P', 1, y + b'\11' + encV([0, P])), ('spare bits', 1, y + b'\11' + encV([0, 0])[:-1] + b'\x10'), ('a value q', 1, y + b'\11' + encV([], [Q])), ('a long count', 1, y + b'\11' + put(encV([1]), 0, b'\2')),
        ('a count of 2^32 - 1', 1, y + b'\11' + b'\xff'*4 + bytes(9)), ('counts that wrap', 1, y + b'\11' + struct.pack('<II', 0, 0x55555556) + bytes(2)), ('2^15 + 1 values', 1, y + b'\11' + encV([0]*32769)), ('2^15 + 1 values modulo q', 1, y + b'\11' + encV([], [0]*32769))):
    say('claim with ' + what + ' is refused', not acc(mk(ty, X, False), b'') and not shw(mk(ty, X, True)))
s = mk(0, y + b'\0', True); v = [cs(83, cs(81, c.k(i, j) + y + B(j, i, 0), n) + y + B(j, i), 64) for n in (48, 64)]; w = cs(81, c.k(i, j) + y + B(j, i, 0), 64)
say('the hash of a tag of 48 bytes, the tag itself and th are false values', s[-64:] == v[1] and all(acc(s[:-64] + u, b'') and not shw(s[:-64] + u) for u in (v[0], w, y)))
X = y + b'\11' + encV([P - 1]*32768, [Q - 1]*32768); say('2^15 values of each kind pass', acc(mk(1, X, False), b'') and shw(mk(1, X, True)))
s = c.st(i, j, 3, False); cl = claim(s); ys = decP(cl[5][66:], 1) + decP(cl[6], 10); rid, p, h = cl[5][:64], cl[5][64], cl[5][65]; k = c.k(i, j)
for what, tk in (('none', b''), ('zeros', Z), ('one bit', flip(c.tk(s))), ('of j', ticket(k, rid, j, i, p, h, ys)), ('other p', ticket(k, rid, i, j, p ^ 1, h, ys)), ('other position', ticket(k, rid, i, j, p, (h + 1) % 3, ys)),
        ('other x', ticket(k, rid, i, j, p, h, [(ys[0] + 1) % P] + ys[1:])), ('other last value', ticket(k, rid, i, j, p, h, ys[:-1] + [(ys[-1] + 1) % P])), ('other run', ticket(k, y, i, j, p, h, ys)), ('other pair', ticket(c.k(i, 0), rid, i, j, p, h, ys))):
    say('ticket ' + what + ': no claim', not acc(s, tk))
def raw3(p, h, x, tau): return b'\5' + c.name + B(i, j) + c.fp(i, j) + b'\3' + rid + B(p, h) + x + tau
for what, p, h, x, add in (('p = 24', 24, 0, 1, 0), ('p = 31', 31, 0, 1, 0), ('position 3', 0, 3, 1, 0), ('x = P', 0, 0, P, 0), ('tau + P', 0, 0, 0, P)):
    v = term(k, rid, i, j, p, h, x % P); e = next(e for e in range(10) if v[e] + add < 2**34) if min(v) + add < 2**34 else None
    if e is None: rid = R.randbytes(64); continue
    v[e] += add; s = raw3(p, h, x.to_bytes(5, 'little'), encP(v)); say('term with ' + what + ' is refused', not shw(s) and not acc(s, ticket(k, rid, i, j, p, h, [x] + v)) and not acc(s, ticket(k, rid, i, j, p, h, [x % P] + [u % P for u in v]))
        and (add or not any(acc(raw3(p, h, x.to_bytes(5, 'little'), encP([1]*10)), ticket(k, rid, i, j, p, h, [u] + [1]*10)) for u in (x, x % P))))
t_ = c.st(i, j, 2, True); cx = c.cx(t_); good = {0: (i, b''), 1: (i, c.st(i, j, 2, False)), 2: (0, B(i, j) + cs(71, t_, 64) + note(c.k(i, 0), cx, i, 0, i)), 3: (j, t_ + c.slots({i: note(k, cx, i, j, i)})), 4: (j, B(i) + cs(71, t_, 64) + c.slots({i: note(k, cx, i, j, i)}))}
for kind, (m, r) in good.items():
    a, z = c.file(m); x = c.name + B(m, kind) + r; got = []
    for w, t in [('inp', (g(x), a, z)) for g in (lambda u: u[:-1], lambda u: u + b'\0', lambda u: u[:65], lambda u: u[:64], lambda u: b'', lambda u: flip(u, 0), lambda u: flip(u, 63), lambda u: put(u, 64, B(m ^ 1)), lambda u: put(u, 64, B(m + 128)), lambda u: put(u, 65, B(kind + 5)), lambda u: put(u, 65, B(kind + 128)))] + \
            [('msg', (x, g, z)) for g in (a[:-1], a + b'\0', b'', bytes(1184) + a)] + [('priv', (x, a, g)) for g in (z[:-1], z + b'\0', b'', bytes(1248) + z)] + \
            [('head %s' % list(u), (x, put(a, 6632, B(*u)), z)) for u in ((3, 2), (131, 2), (3, 130), (3, 66), (3, 192), (2, 194), (8, 194), (3, 196), (5, 196, 7, 5), (3, 194, 4), (3, 194, 129), (3, 194, 255), (3, 194, 7, 2), (3, 194, 7, 6), (3, 194, 7, 0))] + \
            [('me = N', (put(x, 64, b'\7'), put(a, 6636, b'\7'), z)), ('me = 200', (put(x, 64, B(200)), put(a, 6636, B(200)), z))]:
        if run(*t): got.append(w)
    say('kind %d: lengths, name, index and head are tested' % kind, run(x, a, z) not in (b'', b'\0') and not got, str(got or ''))
dg = cs(71, t_, 64); say('witness and held refuse false places', not any(c.hear(0, 2, B(a, z) + dg + Z) for a, z in ((0, 1), (1, 1), (7, 1), (1, 7), (200, 1), (1, 200))) and not any(c.hear(0, 4, B(a) + dg + c.slots({})) for a in (0, 7, 128)))
zk = bytes(64); say('slots under the empty key of the own place do not count', c.hear(j, 3, t_ + c.slots({j: note(zk, cx, j, j, i), 0: note(c.k(0, j), cx, 0, j, i), 1: note(c.k(1, j), cx, 1, j, i)})) == b'')
far = c.slots({}) + b''.join(note(zk, cx, l, j, i) for l in range(7, 128)); say('128 slots, with notes under the empty keys of absent places, are refused', not any(c.hear(j, 3, t_ + x) or c.hear(j, 4, B(i) + dg + x) for x in (far, far[:32*10])))
def whole(nm, a, z, k, true): v = runh(k, y, a, z); return b'\5' + nm + B(a, z) + runh(k, nm, a, z)[:64] + b'\2' + y + (v if true else flip(v))      # all formed under the key k
def shows(s, a, k): return any(c.hear(j, 3, s + c.slots({a % 7: note(k, ctx(c.d, nm, cs(71, s, 64)), a, to, a)})) for nm in (c.name, s[1:65]) for to in (j, s[66]))
say('claims that are whole in themselves, on another name, accuser or accused, are refused', c.hear(i, 1, whole(c.name, i, j, k, False)) and shows(whole(c.name, i, j, k, True), i, k) and not c.hear(i, 1, whole(y, i, j, k, False)) and not shows(whole(y, i, j, k, True), i, k)
    and not any(c.hear(i, 1, whole(c.name, a, z, u, False)) for a, z, u in ((0, j, k), (6, j, k), (i, i, zk), (i, 9, zk))) and not any(shows(whole(c.name, a, z, u, True), a, u) for a, z, u in ((i, 0, k), (i, 6, k), (j, j, zk))))
# directed plays: i and j are honest, the claim is true, the adversary holds the keys of 0 and 1
own = {l: note(c.k(l, j), cx, l, j, i) for l in (0, 1)}; other = Com(3, 2, 7, 4, name=c.name, key=c.key); renamed = Com(3, 2, 7, 4, d=c.d, key=c.key); pool = []
for com in (c, other, renamed):
    for a in range(2, 7):
        pool += com.split(a, com.hear(a, 0, b'')[384:]).values()
        for z in range(7):
            if z == a: continue
            s = com.st(a, z, 2, False, X=claim(t_)[5]); pool += com.split(a, com.hear(a, 1, s)).values()
            for w in (0, 1, i)[:2 + (com is not c)]:
                if w not in (z, a): pool.append(com.hear(a, 2, B(w, z) + dg + note(com.k(w, a), ctx(com.d, com.name, dg), w, a, w))[1:])     # passes on a corrupt party (elsewhere on i too), for the digest of the true claim
pool += [ticket(c.k(a, j), cx, a, z, 0, 0, [0]*11) for a in range(2, 7) if a != j for z in (i, j)] + [note(c.k(l, a), cx, x, a, i) for l in (0, 1) for a in range(2, 7) for x in (l, i)]; pool = list(set(pool))
say('no note on a row, on another claim, party, name or committee, and no ticket serves show', not any(c.hear(j, 3, t_ + c.slots({**own, **{l: x for l in (3, 4, 5, 6)}})) for x in pool), '%d strings' % len(pool))
say('none of them makes a witness pass', all(c.hear(l, 2, B(i, j) + dg + x) == b'\0' for l in (3, j) for x in pool))
say('control: f + 1 corrupt witnesses open an honest pair', c.hear(j, 3, t_ + c.slots({**own, 3: note(c.k(3, j), cx, 3, j, i)})) == k)
# random closure: all replies of honest parties are fed back
for T, f, N, b in ((3, 1, 4, 3), (3, 2, 5, 3)):
    c = Com(T, f, N, b); C = range(f); H = list(range(f, N)); secret = {c.k(a, z) for a in H for z in H if a > z}; sts = [c.st(a, z, ty, t) for a in range(N) for z in range(N) if a != z for ty in range(4) for t in (0, 1)]
    by = {}; shown = leak = 0
    for t in range(ROUNDS):
        s = R.choice(sts); cl = claim(s); a, z = cl[1], cl[2]; dg = cs(71, s, 64); cx = c.cx(s); N_ = by.setdefault(dg, {})
        for l in C:
            for u in H:
                for w in range(N): N_[l, u, w] = note(c.k(l, u), cx, l, u, w)
        best = lambda l, u, w: N_.get((l, u, w)) if (l, u, w) in N_ and R.random() < .8 else R.choice(list(R.choice(list(by.values())).values()))
        kind = R.choice((1, 2, 2, 3, 3)); m = R.choice(H)
        if kind == 1 and a in H:
            false = cl[6] != value(c.k(a, z), a, z, cl[4], cl[5]); o = c.hear(a, 1, s + (c.tk(s) if false or z in C else best(a, z, a))[:32*(cl[4] == 3)])       # check gives tickets on false terms
            if o: N_.update({(a, u, a): x for u, x in c.split(a, o).items()})
        elif kind == 2:
            w, u = (a, z) if R.random() < .7 else R.sample(range(N), 2); o = c.hear(m, 2, B(w, u) + dg + best(w, m, w))
            if len(o) == 33: N_[m, u, w] = o[1:]
        elif z in H: o = c.hear(z, 3, s + c.slots({l: best(l, z, a) for l in range(N)})); shown += len(o) == 64; leak += o in secret
    say('N %d, f %d: random calls show keys toward corrupt parties only' % (N, f), shown and not leak, '%d shown' % shown)
c = Com(3, 2, 7, 4)
for t in range(ROUNDS):
    a, z = R.sample(range(7), 2); ty = R.randrange(4); kind = R.randrange(5); s = c.st(a, z, ty, kind == 3); cx = c.cx(s); sl = c.slots({a: note(c.k(a, z), cx, a, z, a)})
    m, r = ((a, b''), (a, s + c.tk(s)), (z, B(a, z) + cs(71, s, 64) + sl[32*a:][:32]), (z, s + sl), (z, B(a) + cs(71, s, 64) + sl))[kind]; x = c.name + B(m, kind) + r; u = R.randrange(5); at = R.randrange(64, len(x))
    run((flip(x, at), x[:at], x + bytes(R.randrange(1, 40)), put(x, at, b'\xff'*4)[:len(x)], put(x, 65, B(R.randrange(5))))[u], *c.file(m))
say('all replies equal the forms', not bad, '%d calls, %d differ, %d of them with a key or notes that are not due' % (calls, bad, loud)); print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
