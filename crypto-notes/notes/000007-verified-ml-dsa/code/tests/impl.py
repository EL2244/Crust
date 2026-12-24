"""Implementations behind one call, for the set named by SET in the environment:
call(entry, inp, msg, priv, coins) -> [('reveal', [int..]) | ('reply', public, private) | ('fault',)]."""
import ctypes as C, hashlib, os, subprocess as sp, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/../ref'); sys.dont_write_bytecode = True
SET = int(os.environ['SET'])
class F:      # FIPS 204, Tables 1 and 2
    Q = 8380417
    K, L, ETA, TAU, OMEGA, Z_BITS, GAMMA2, CT_LEN, PK_LEN, SK_LEN, SIG_LEN = {
        44: (4, 4, 2, 39, 80, 18, (Q - 1) // 88, 32, 1312, 2560, 2420), 65: (6, 5, 4, 49, 55, 20, (Q - 1) // 32, 48, 1952, 4032, 3309),
        87: (8, 7, 2, 60, 75, 20, (Q - 1) // 32, 64, 2592, 4896, 4627)}[SET]
    BETA = TAU * ETA
ZB, ZS, LOW = F.Z_BITS, 32 * F.Z_BITS * F.L, F.SK_LEN - 416 * F.K; HZ = F.CT_LEN + ZS; HH = HZ + F.OMEGA
hx = lambda b: bytes(b).hex() or '-'
un = lambda s: b'' if s == '-' else bytes.fromhex(s)
words = lambda b: [int.from_bytes(b, 'little')] if len(b) == 8 else list(b)
def shake(dom, x, n): return (hashlib.shake_128 if dom == 'shake128' else hashlib.shake_256)(x).digest(n)
class Lib:
    """A shared object built from lib.c. With xof, a build whose hash functions are replaced asks this function."""
    def __init__(s, so, xof=None):
        s.l = C.CDLL(os.path.abspath(so)); s.xof = xof
        if xof:
            def f(d, o, n, p, m): C.memmove(o, s.xof(('shake256', 'shake128')[d], C.string_at(p, m), n), n)
            s.f = C.CFUNCTYPE(None, C.c_int, C.c_void_p, C.c_uint64, C.c_void_p, C.c_uint64)(f); s.l.lib_hook(s.f)
    def call(s, e, *a):
        i = s.l.lib_find(e.encode()); assert i >= 0
        k = [C.create_string_buffer(bytes(x), len(x) or 1) for x in a]
        s.l.lib_call(i, (C.c_void_p * 4)(*[C.addressof(x) for x in k]), (C.c_uint64 * 4)(*map(len, a)))
        g = (C.c_uint64 * 7)(); s.l.lib_got(g); raw = C.string_at(g[5], g[6]) if g[6] else b''; ev, p = [], 0
        while p < len(raw): n = int.from_bytes(raw[p:p + 8], 'little'); ev.append(('reveal', words(raw[p + 8:p + 8 + n]))); p += 8 + n
        assert g[0] == 1, 'replies'
        return ev + [('reply', C.string_at(g[1], g[2]), C.string_at(g[3], g[4]))]
class Lines:
    def __init__(s, *cmd): s.cmd = cmd; s.p = None
    def send(s, l):
        if not s.p: s.p = sp.Popen(s.cmd, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.DEVNULL, text=True)
        s.p.stdin.write(l + '\n'); s.p.stdin.flush()
    def ask(s, op, *a): s.send(' '.join([op] + [hx(x) for x in a])); return s.p.stdout.readline().split()
class Drv(Lines):
    """A driver that speaks lines of hexadecimal fields."""
    def call(s, e, *a):
        ev = []
        try:
            s.send(' '.join(['call', e] + [hx(x) for x in a]))
            while (f := s.p.stdout.readline().split()) != ['end']:
                if not f: raise BrokenPipeError
                ev.append(('reveal', words(un(f[1]))) if f[0] == 'reveal' else ('reply', un(f[1]), un(f[2])) if f[0] == 'reply' else (f[0],))
        except BrokenPipeError: s.p = None; ev.append(('fault',))
        return ev
class Py:
    def __init__(s): import mldsa; s.m = mldsa
    def call(s, e, *a): return [(v[0], list(v[1])) if v[0] == 'reveal' else (v[0], bytes(v[1]), bytes(v[2])) for v in s.m.call(e, *a)]
def load(x): return Py() if x == 'python' else Lib(x) if x.endswith('.so') else Drv(*x.split())
E = b''
def keygen(I, xi): return I.call('keygen', E, E, E, xi)[-1][1:]
def sign(I, sk, M, rnd, e='sign'): return I.call(e, E, M, sk, rnd)[-1][1]
def verify(I, pk, M, s): return I.call('verify', pk, M, s, E)[-1][1] == b'\1'
fmt = lambda ctx, m: bytes([0, len(ctx)]) + ctx + m
mu = lambda pk, M: shake('shake256', shake('shake256', pk, 64) + M, 64)
class Rng:
    def __init__(s, tag): s.t, s.n = tag.encode(), 0
    def __call__(s, n): s.n += 1; return shake('shake128', s.t + s.n.to_bytes(8, 'little'), n)
    def below(s, n): return int.from_bytes(s(8), 'little') % n
