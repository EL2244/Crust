"""Hashes, byte forms and rings for seed_engine.py (section 1 and 10 of the engine, section 1 for Serac and Frazil).
A small ring holds values and points of wires, and a whole ring is a check ring. An array has one row for each lane."""
import collections, functools, hashlib
import numpy as np
from numba import njit

Q, P10 = 8380417, 1021
PS, PF = 330 * 2**17 * Q + 1, 60392640 * Q + 1
U = np.uint64
COUNT = collections.Counter()  # how often each rare branch ran

class Stop(Exception): pass  # a refusal, with its reason
def need(ok, reason, why=""):
    if not ok: raise Stop(f"{reason}: {why}")
def le(n, x): return int(x).to_bytes(n, "little")
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
def members(S): return [j for j in range(32) if S >> j & 1]
def number(js): return sum(1 << j for j in js)

# ---------- H' is cSHAKE256 and F is KMACXOF256 ----------
def encode(x):
    n = (8 * len(x)).to_bytes(max(1, ((8 * len(x)).bit_length() + 7) // 8), "big")
    return bytes([len(n)]) + n + x
def bytepad(x): x = b"\x01\x88" + x; return x + bytes(-len(x) % 136)
class Stream:
    def __init__(s, name, label, x, use=""):
        s.h, s.out, s.at, s.use = hashlib.new("KECCAK-KMAC-256", bytepad(encode(name) + encode(label)) + x), b"", 0, use
    def read(s, n):
        if s.at + n > len(s.out): s.out = s.h.digest(max(2 * len(s.out), s.at + n))
        s.at += n
        return s.out[s.at - n:s.at]
def whole_label(label): return (label if "/" in label else "seed-engine/" + label).encode()
def H(label, x, use=""): return Stream(b"", whole_label(label), x, use)
def F(k, label, x, use=""): return Stream(b"KMAC", whole_label(label), bytepad(encode(k)) + x + b"\x00\x01", use)
def digest(label, x): return H(label, x).read(64)

# ---------- byte forms and samplers ----------
def pack(v, w):
    v = np.ascontiguousarray(v, U).reshape(-1, 1)
    return np.packbits((v >> np.arange(w, dtype=U) & U(1)).astype(np.uint8), bitorder="little").tobytes()
def unpack(x, n, w, test=True):
    bits = np.unpackbits(np.frombuffer(x, np.uint8), bitorder="little")
    need(len(x) == (n * w + 7) // 8 and not (test and bits[n * w:].any()), "Malformed", "length or fill")
    return (bits[:n * w].reshape(n, w).astype(U) << np.arange(w, dtype=U)).sum(1, dtype=U)
def numbers(x, size): return unpack(x, len(x) // size, 8 * size)
def good(v, m):  # the test and the value of a string: low bits under q or p, or eight bytes under a multiple of m
    if m in (Q, P10): v = v & U(2**m.bit_length() - 1); return v < m, v
    return v < U(m * ((2**64 - 1) // m)), v % U(m)
NAMES = {Q: "q", P10: "p", PS: "PS", PF: "PF"}
def below(st, n, m):  # BelowQ and each BelowP, n times
    size, out = {Q: 3, P10: 2}.get(m, 8), [np.zeros(0, U)]
    while n:
        ok, v = good(numbers(st.read(size * n), size), m)
        out.append(v[ok]); n -= int(ok.sum())
        COUNT[f"repeat of Below {NAMES[m]} in {st.use}"] += n
    return np.concatenate(out).astype(np.int64)

# ---------- kernels: products in K, modulo a prime, and in the check ring over 2^n ----------
@njit(cache=True)
def k_mul(a, b):  # rows of a times rows of b, or times its one row
    out, T, r = np.zeros(a.shape, U), np.zeros((16, 5), U), np.zeros(8, U)
    for i in range(a.shape[0]):
        if i < b.shape[0]:  # T[u] is the row of b times the polynomial u of degree under 4
            T[1, :4] = b[i]
            for u in range(2, 16, 2):
                for w in range(5):
                    T[u, w] = T[u // 2, w] << U(1) | (T[u // 2, w - 1] >> U(63) if w else U(0))
                    T[u + 1, w] = T[u, w] ^ T[1, w]
        r[:] = 0
        for k in range(60, -4, -4):
            for w in range(7, 0, -1): r[w] = r[w] << U(4) | r[w - 1] >> U(60)
            r[0] <<= U(4)
            for w in range(4):
                u = a[i, w] >> U(k) & U(15)
                for v in range(5): r[w + v] ^= T[u, v]
        for w in range(7, 3, -1):  # x^256 = x^10 + x^5 + x^2 + 1
            t = r[w]
            r[w - 4] ^= t ^ t << U(2) ^ t << U(5) ^ t << U(10)
            r[w - 3] ^= t >> U(62) ^ t >> U(59) ^ t >> U(54)
        out[i] = r[:4]
    return out
@njit(cache=True)
def mod_mul(a, b, m):  # for m under 2^50, in four steps of 13 bits of b
    if m < 2**31: return a * b % m
    r = U(0)
    for k in (39, 26, 13, 0): r = ((r << U(13)) + U(a) * (U(b) >> U(k) & U(8191))) % U(m)
    return np.int64(r)
@njit(cache=True)
def mod_each(a, b, m):
    out = np.zeros(len(a), np.int64)
    for i in range(len(a)): out[i] = mod_mul(a[i], b[i], m)
    return out
@njit(cache=True)
def ext_mul(a, b, m, c0, c1):  # modulo m and X^g = c0 + c1 X
    g = a.shape[1]
    out, r = np.zeros(a.shape, np.int64), np.zeros(2 * g, np.int64)
    for i in range(a.shape[0]):
        r[:] = 0
        y = b[i % b.shape[0]]
        for u in range(g):
            for v in range(g): r[u + v] += mod_mul(a[i, u], y[v], m)
        for u in range(2 * g - 2, g - 1, -1):
            r[u - g] += r[u] % m * c0
            r[u - g + 1] += r[u] % m * c1
        out[i] = r[:g] % m
    return out
@njit(cache=True)
def mod_sums(S, W, m):  # the matrix product S W modulo m
    out = np.zeros((S.shape[0], W.shape[1]), np.int64)
    for i in range(S.shape[0]):
        for c in range(S.shape[1]):
            for u in range(W.shape[1]): out[i, u] = (out[i, u] + mod_mul(S[i, c], W[c, u], m)) % m
    return out
@njit(cache=True)
def w_mul(a, b):  # modulo 2^64 and x^256 + x^10 + x^5 + x^2 + 1
    out, r = np.zeros(a.shape, U), np.zeros(512, U)
    for i in range(a.shape[0]):
        r[:] = 0
        y = b[i % b.shape[0]]
        for u in range(256):
            t = a[i, u]
            if t:
                for v in range(256): r[u + v] += t * y[v]
        for u in range(510, 255, -1):
            for v in (0, 2, 5, 10): r[u - 256 + v] -= r[u]
        out[i] = r[:256]
    return out
@njit(cache=True)
def w_sums(S, W):  # the matrix product S W modulo 2^64
    out = np.zeros((S.shape[0], W.shape[1]), U)
    for i in range(S.shape[0]):
        for c in range(S.shape[1]):
            t = S[i, c]
            for u in range(W.shape[1]): out[i, u] += t * W[c, u]
    return out
@njit(cache=True)
def k_sums(S, W, b):  # for each row of S, the sum of the rows of W where S has bit b
    out = np.zeros((S.shape[0], 4), U)
    for i in range(S.shape[0]):
        for c in range(S.shape[1]):
            if S[i, c] >> b & 1:
                for u in range(4): out[i, u] ^= W[c, u]
    return out

# ---------- whole rings: K, the extensions of a prime field, and the check ring over 2^n ----------
class Whole:
    whole, check = True, property(lambda s: s)
    def zero(s, n): return np.zeros((n, s.width), s.dtype)
    def sub(s, a, b): return s.add(a, s.neg(b))
    def const(s, v): return v
    def value(s, a): return a
    def vadd(s, a, b): return s.add(a, b)
    def vneg(s, a): return s.neg(a)
    def emb(s, a): return a
    def of_ints(s, v):  # whole numbers as values, along the first basis element
        out = s.zero(len(v)); out[:, 0] = [x % s.char for x in v]; return out
    def power(s, a, e):
        out = s.node(1)
        for bit in bin(e)[2:]:
            out = s.mul(out, out)
            if bit == "1": out = s.mul(out, a)
        return out
    def is_node(s, z): return any((z == s.node(m)).all() for m in range(15))
    @functools.lru_cache(None)
    def denominators(s, b):
        return [s.inv(functools.reduce(s.mul, [s.sub(s.node(m), s.node(k)) for k in range(b) if k != m])) for m in range(b)]
    def lagrange(s, b, z):  # the weights at z of the values at the nodes n_0, ..., n_(b-1)
        d = [s.sub(z, s.node(k)) for k in range(b)]
        return [functools.reduce(s.mul, d[:m] + d[m + 1:], w) for m, w in enumerate(s.denominators(b))]
    @functools.lru_cache(None)
    def at_node(s, b, m): return s.lagrange(b, s.node(m))

class RingK(Whole):
    name, width, dtype, char, g, kind, order = "K", 4, U, 2, 256, "words", 0
    def __init__(s, field=None): s.field = field
    def add(s, a, b): return a ^ b
    def neg(s, a): return a
    def sum(s, a): return np.bitwise_xor.reduce(a, 0, keepdims=True)
    def mul(s, a, b): return k_mul(a, b) if len(a) >= len(b) else k_mul(b, a)
    def scale(s, c, a): return s.mul(a, s.field.in_K[c:c + 1])
    def times(s, v, a): return a * s.of_ints(v)[:, :1]
    def node(s, m): return np.array([[m, 0, 0, 0]], U)
    def inv(s, a): return s.power(a, 2**256 - 2)
    def size(s, n): return 32 * n
    def pack(s, a): return a.tobytes()
    def unpack(s, x, n): return np.frombuffer(x, U).reshape(n, 4)
    def draw(s, st, n): return s.unpack(st.read(32 * n), n)
    basis = np.array([[(1 << a) >> 64 * w & (2**64 - 1) for w in range(4)] for a in range(256)], U)
K0 = RingK()

class Ext(Whole):  # F_m[X]/(X^g - c1 X - c0); elements fill bytes one by one, or all of a place form one vector
    dtype = np.int64
    def __init__(s, name, small, g, c0, c1, joined, order):
        s.name, s.small, s.g, s.width, s.c0, s.c1, s.joined, s.order = name, small, g, g, c0, c1, joined, order
        s.m, s.char, s.field, s.kind, s.basis = small.m, small.m, small, small.kind, np.eye(g, dtype=np.int64)
        s.one = (g * small.bits + 7) // 8
    def add(s, a, b): return (a + b) % s.m
    def neg(s, a): return -a % s.m
    def sum(s, a): return mod_sums(np.ones((1, len(a)), np.int64), a, s.m)
    def mul(s, a, b): return ext_mul(a, b, s.m, s.c0, s.c1) if len(a) >= len(b) else ext_mul(b, a, s.m, s.c0, s.c1)
    def scale(s, c, a): return s.small.scale(c, a)
    def times(s, v, a): return s.small.mul(a, s.of_ints(v)[:, :1])
    def node(s, m): return s.of_ints([m])
    def inv(s, a): return s.of_ints([pow(int(a[0, 0]), -1, s.m)])  # serves differences of nodes only
    def size(s, n): return s.small.size(n * s.g) if s.joined else n * s.one
    def pack(s, a): return s.small.pack(a) if s.joined else b"".join(s.small.pack(x) for x in a)
    def unpack(s, x, n):
        if s.joined: return s.small.unpack(x, n * s.g).reshape(n, s.g)
        return np.array([s.small.unpack(x[o:o + s.one], s.g) for o in range(0, n * s.one, s.one)]).reshape(n, s.g)
    def draw(s, st, n): return s.small.draw(st, n * s.g).reshape(n, s.g)

class RingW(Whole):  # Z[x]/(2^n', x^256 + x^10 + x^5 + x^2 + 1)
    name, width, dtype, g, order, basis = "W", 256, U, 256, 2, np.eye(256, dtype=U)
    def __init__(s, n, field=None):
        s.n, s.char, s.mask, s.field, s.kind = n, 2**n, U(2**n - 1), field, number_kind(n)
    def add(s, a, b): return a + b & s.mask
    def neg(s, a): return U(0) - a & s.mask
    def sum(s, a): return a.sum(0, keepdims=True, dtype=U) & s.mask
    def mul(s, a, b): return (w_mul(a, b) if len(a) >= len(b) else w_mul(b, a)) & s.mask
    def scale(s, c, a): return s.mul(a, np.array([c], U) @ s.field.in_W)
    def times(s, v, a): return a * s.of_ints(v)[:, :1] & s.mask
    def node(s, m): return np.unpackbits(np.frombuffer(le(32, m), np.uint8), bitorder="little").astype(U)[None]
    def low(s, a): return K0.unpack(pack(a & U(1), 1), len(a))
    def is_node(s, z): return K0.is_node(s.low(z))
    def inv(s, a):  # the inverse in K, lifted by Newton's rule
        y = s.node(int.from_bytes(K0.inv(s.low(a)).tobytes(), "little"))
        for _ in range(6): y = s.mul(y, s.sub(s.of_ints([2]), s.mul(a, y)))
        return y
    def size(s, n): return 32 * s.n * n
    def pack(s, a): return pack(a, s.n)
    def unpack(s, x, n): return unpack(x, 256 * n, s.n).reshape(n, 256)
    def draw(s, st, n): return s.unpack(st.read(s.size(n)), n)
def number_kind(n): return "numbers of %d" % (2 if n <= 16 else 4 if n <= 32 else 8)

# ---------- the rings of single points: E, the Galois ring over it, and prime fields ----------
class FieldE:
    def __init__(s, holders, N):
        s.m, s.N, s.one = 2 if holders == 3 else 4 if holders <= 15 else 8, N, 1
        s.poly, i = {2: (7, 1), 4: (19, 1), 8: (283, 5)}[s.m]
        s.table = np.zeros((2**s.m, 2**s.m), np.uint8)
        for a in range(2**s.m):
            x = a
            for b in range(s.m):
                s.table[a, np.arange(2**s.m) >> b & 1 == 1] ^= x
                x = x << 1 ^ (s.poly if x >> s.m - 1 else 0)
        z = K0.power(K0.node(2), i * (2**256 - 1) // (2**s.m - 1))
        s.z = [K0.power(z, b) for b in range(s.m)]
        s.in_K = np.concatenate([K0.sum(np.concatenate([K0.zero(1)] + [s.z[b] for b in range(s.m) if a >> b & 1])) for a in range(2**s.m)])
    def point(s, j): return j + 1
    def slot(s, t): return s.N + t if t else 0
    def diff(s, a, b): return a ^ b
    def smul(s, a, b): return int(s.table[a, b])
    def sinv(s, a): return int(np.argmax(s.table[a] == 1))
class Galois:  # elements are tuples of m numbers modulo 2^64
    def __init__(s, E):
        s.E, s.m, s.low = E, E.m, [b for b in range(E.m) if E.poly >> b & 1]
        s.one = s.lift(1)
    @functools.cached_property
    def in_W(s):  # the powers of the root that lies over the image of z in K
        W, e = RingW(64), s.low + [s.m]
        t = W.node(int.from_bytes(K0.power(s.E.z[1], 1).tobytes(), "little"))
        for _ in range(6):
            f, d = (W.sum(np.concatenate([W.times([c(b)], W.power(t, b - k)) for b in e if b >= k])) for k, c in ((0, lambda b: 1), (1, lambda b: b)))
            t = W.sub(t, W.mul(f, W.inv(d)))
        return np.concatenate([W.power(t, b) for b in range(s.m)])
    def lift(s, a): return tuple(a >> b & 1 for b in range(s.m))
    def point(s, j): return s.lift(s.E.point(j))
    def slot(s, t): return s.lift(s.E.slot(t))
    def diff(s, a, b): return tuple((x - y) % 2**64 for x, y in zip(a, b))
    def mul(s, a, b):
        r = np.zeros((max(len(a), len(b)), 2 * s.m - 1), U)
        for u in range(s.m): r[:, u:u + s.m] += a[:, u:u + 1] * b
        for u in range(2 * s.m - 2, s.m - 1, -1):
            for v in s.low: r[:, u - s.m + v] -= r[:, u]
        return r[:, :s.m]
    def smul(s, a, b): return tuple(map(int, s.mul(np.array([a], U), np.array([b], U))[0]))
    def sinv(s, a):
        y = s.lift(s.E.sinv(sum((x & 1) << b for b, x in enumerate(a))))
        for _ in range(6): y = s.smul(y, s.diff(s.lift(0), s.diff(s.smul(a, y), (2,) + s.lift(0)[1:])))
        return y

# ---------- small rings: bits, residues and values modulo 2^n ----------
class Small:
    whole, planes = False, 1
    def sub(s, a, b): return s.add(a, s.neg(b))
    def const(s, v): return v
    def value(s, a): return a
    def vadd(s, a, b): return s.add(a, b)
    def vneg(s, a): return s.neg(a)
    def times(s, v, a): return s.mul(a, s.const(s.of_ints(v)))
    def size(s, n): return (n * s.bits + 7) // 8
    def pack(s, v): return pack(v, s.bits)
class Bits(Small):
    name, bits, kind = "bits", 1, "words"
    def __init__(s, field): s.field, s.check, s.planes = field, RingK(field), field.m
    def zero(s, n): return np.zeros(n, np.uint8)
    def add(s, a, b): return a ^ b
    def neg(s, a): return a
    def mul(s, a, b): return s.field.table[a, b]
    def scale(s, c, a): return s.field.table[c][a]
    def value(s, a): return a & 1
    def of_ints(s, v): return np.array([x % 2 for x in v], np.uint8)
    def unpack(s, x, n, test=True): return unpack(x, n, 1, test).astype(np.uint8)
    def draw(s, st, n): return s.unpack(st.read(s.size(n)), n, False)
    def emb(s, a): return s.field.in_K[a]
    def sums(s, S, W):  # for each row of small points S, the sum of its lanes times the whole weights W
        return functools.reduce(np.bitwise_xor, [k_mul(k_sums(S, W, b), z) for b, z in enumerate(s.field.z)])
    def to_planes(s, a): return (a[None] >> np.arange(s.planes, dtype=np.uint8)[:, None] & 1).reshape(-1)
    def from_planes(s, v): return np.bitwise_or.reduce(v.reshape(s.planes, -1) << np.arange(s.planes, dtype=np.uint8)[:, None])
    def z(s, b): return 1 << b
class Prime(Small):
    one = 1
    def __init__(s, name, m, kind, *check):
        s.name, s.m, s.bits, s.kind, s.field = name, m, m.bit_length(), kind, s
        s.check = Ext(check[0], s, *check[1:])
    def point(s, j): return j + 1
    def slot(s, t): return -t % s.m
    def diff(s, a, b): return (a - b) % s.m
    def smul(s, a, b): return a * b % s.m
    def sinv(s, a): return pow(a, -1, s.m)
    def zero(s, n): return np.zeros(n, np.int64)
    def add(s, a, b): return (a + b) % s.m
    def neg(s, a): return -a % s.m
    def mul(s, a, b):
        a, b = np.broadcast_arrays(a, b)
        return mod_each(a.ravel(), b.ravel(), s.m).reshape(a.shape)
    def scale(s, c, a): return s.mul(a, np.int64(c))
    def of_ints(s, v): return np.array([x % s.m for x in v], np.int64)
    def unpack(s, x, n):
        v = unpack(x, n, s.bits).astype(np.int64)
        need((v < s.m).all(), "Malformed", "a residue out of range")
        return v
    def draw(s, st, n): return below(st, n, s.m)
    def emb(s, a): out = s.check.zero(len(a)); out[:, 0] = a; return out
    def sums(s, S, W): return mod_sums(S, W, s.m)
    def to_planes(s, a): return a
    def from_planes(s, v): return v
    def z(s, b): return 1
class Power(Small):  # values modulo 2^n; the program says in which power they are held and names the check ring
    def __init__(s, n, field, program=None):
        s.name, s.bits, s.field, s.program, s.kind, s.planes = f"2^{n}", n, field, program, number_kind(n), field.m
    held = property(lambda s: s.program.held(s.bits) if s.program else s.bits)
    mask = property(lambda s: U(2**s.held - 1))
    check = property(lambda s: s.program.W)
    def zero(s, n): return np.zeros((n, s.planes), U)
    def add(s, a, b): return a + b & s.mask
    def neg(s, a): return U(0) - a & s.mask
    def mul(s, a, b): return s.field.mul(a, b) & s.mask
    def scale(s, c, a): return s.mul(a, np.array([c], U))
    def const(s, v): out = s.zero(len(v)); out[:, 0] = v & s.mask; return out
    def value(s, a): return a[:, 0] & U(2**s.bits - 1)
    def vadd(s, a, b): return a + b & U(2**s.bits - 1)
    def vneg(s, a): return U(0) - a & U(2**s.bits - 1)
    def of_ints(s, v): return np.array([x % 2**s.held for x in v], U)
    def unpack(s, x, n, test=True): return unpack(x, n, s.bits, test)
    def draw(s, st, n): return s.unpack(st.read(s.size(n)), n, False)
    def emb(s, a): return a @ s.field.in_W & s.check.mask
    def sums(s, S, W):
        return s.check.sum(np.stack([w_mul(w_sums(np.ascontiguousarray(S[..., b]), W), s.field.in_W[b:b + 1]) for b in range(s.planes)]))[0]
    def to_planes(s, a): return a.T.reshape(-1) & U(2**s.bits - 1)
    def from_planes(s, v): return v.reshape(s.planes, -1).T
    def z(s, b): return s.field.lift(1 << b)
Zq, Zp = Prime("q", Q, "strings", "F", 11, 2, 0, False, 1), Prime("p", P10, "short strings", "p^26", 26, 9, 1, True, 5)
ZS, ZF = Prime("PS", PS, "strings for PS", "PS^6", 6, 7, 0, False, 3), Prime("PF", PF, "strings for PF", "PF^6", 6, 31, 0, True, 4)

@functools.lru_cache(None)
def ratio(field, up, down=()):  # the product of the differences up over the product of the differences down
    u, d = (functools.reduce(field.smul, [field.diff(*x) for x in xs], field.one) for xs in (up, down))
    return field.smul(u, field.sinv(d))
def weight(field, at, one, zeros):  # the value at "at" of the polynomial with the value 1 at "one" and these zeros
    return ratio(field, tuple((at, z) for z in zeros), tuple((one, z) for z in zeros))
def phi(field, S, s, j): return weight(field, field.point(j), field.slot(s), [field.point(u) for u in members(S)])
def L(field, panel, s, j): return weight(field, field.slot(s), field.point(j), [field.point(l) for l in panel if l != j])
def I(field, slots, s, j): return weight(field, field.point(j), field.slot(s), [field.slot(t) for t in range(slots) if t != s])
def z_B(field, slots, outside, j):
    return ratio(field, tuple((field.point(j), a) for a in [field.slot(t) for t in range(slots)] + [field.point(l) for l in outside]))
