# tables.py: reads what cap_tables and slot_tables write. A polynomial is a list of (monomial, coefficient); a monomial is a sorted tuple of names.
import collections, functools, sys
sys.setrecursionlimit(100000)

# ---- K as a tower over the byte field of AES: y1^2 = 0x21 y1 + 1, y(n+1)^2 = y(n) y(n+1) + 1. Bit b of an integer is the coefficient of basis element b
def g8(a, b):
    r = 0
    while b:
        r ^= a * (b & 1); a <<= 1; a ^= 0x11b * (a >> 8); b >>= 1
    return r
def _gen(a, n):      # times the generator of the level below n bits
    if n == 8: return g8(a, 0x21)
    h = n // 2; lo, hi = a & (1 << h) - 1, a >> h
    return hi | (lo ^ _gen(hi, h)) << h
def _mul(a, b, n):
    if n == 8: return g8(a, b)
    if not a or not b: return 0
    h = n // 2; m = (1 << h) - 1; a0, a1, b0, b1 = a & m, a >> h, b & m, b >> h
    z0, z2 = _mul(a0, b0, h), _mul(a1, b1, h)
    return z0 ^ z2 | (_mul(a0, b1, h) ^ _mul(a1, b0, h) ^ _gen(z2, h)) << h
@functools.lru_cache(None)
def mul(a, b): return b if a == 1 else a if b == 1 else _mul(a, b, 128)
tau = lambda p: 1 << 8 * p

class Tables:
    def __init__(s, path):
        raw, names, monos = collections.defaultdict(list), {}, {}
        for line in open(path):
            w = line.split()
            if w[0] == 'var': names[w[1]] = sys.intern(w[2])
            elif w[0] == 'mono': monos[w[1]] = tuple(sorted(names[x] for x in w[2:]))
            else: raw[w[0]].append(w[1:])
        def poly(w):
            out = []
            for t in w:
                m, hi, lo = t.split(':'); out.append((monos[m], int(hi, 16) << 64 | int(lo, 16)))
            return out
        s.shape = {k: int(v) for k, v in raw.pop('shape', [])}
        s.entries = [int(x) for x in raw.pop('entries', [[]])[0]]
        s.ints = {w[0]: [int(x) for x in w[1:]] for w in raw.pop('ints', [])}
        width = dict(gate=2, lin=2, pattern=2, wide=1, cell=3, target=0, row=2)
        s.t = {k: [(tuple(map(int, w[:width[k]])), poly(w[width[k]:])) for w in v] for k, v in raw.items()}
    def __getattr__(s, k): return s.shape[k]
