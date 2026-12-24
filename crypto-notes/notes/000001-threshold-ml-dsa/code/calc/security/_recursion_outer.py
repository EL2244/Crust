"""The verifier of two-layer Moraine on one message, for recursion-open-late-outer.py.

It follows specs/moraine-two-layer.md (sections 3, 4, 8 and 9, for lists of up to 256 keys) and
specs/aggregate-proof-system.md (sections 1 to 8), and reads the term lists of code/aggregate/verify/tables.
Three switches leave the specification: named=False puts zeros for the key st of the tree and round calls, bits cuts
a tree digest to its first bits, and a system with absorbed=True hashes opened rows, and a nonce, before their coins.
A read of proof words names what it reads, which a verifier ignores.
Tab runs in _recursion_claws.c, which needs a C compiler named cc."""
import ctypes
import hashlib
import struct
import subprocess
import tempfile
from collections import namedtuple
from functools import lru_cache, reduce
from math import isqrt
from operator import xor
from pathlib import Path

from _recursion_fields import CB, M64, cm, eq_table, inv2, kmul, mul2 as mul, mul4, power

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[1] / 'aggregate'
System = namedtuple('System', 'byte MU MR mu nb na m sl cut gm levels key tables absorbed', defaults=[False])
SYSTEMS = {s.byte: s for s in (
    System(16, 20, 19, 20, 136, 1, 19, 8, 360448, 401, ((6, 11, 411, 21), (5, 15, 86, 16)),
           'e112c45372965269 e2799896bf20c88e 09346d5cf4dd1e2d 83868aa5e1ab787c 9ec4428e38819d7d e4967bf17ee2405e ffecc79fc4976c3e', '7d-c16'),
    System(18, 20, 19, 20, 136, 1, 19, 8, 360448, 401, ((6, 8, 342, 30), (5, 13, 402, 19)),
           '7fa14f737659fe3c 4ee769e47d521c93 ca05f9f23d658c20 0b41a97230122a4c 7782baf8cf7a71a4 06a52670c8e88ff9 690c909fd2ae3235', '7d-c16'),
    System(20, 22, 21, 22, 540, 2, 21, 9, 1441792, 465, ((6, 9, 218, 26), (4, 13, 89, 18), (4, 15, 150, 16)),
           '09266d71b1fb16ae 33ebe326fa153067 30167aeee577ac25 46d8d879af3dc35d 82e9d2a61bae5951 9dc2654f273068f7 52d83a9afa7b9f27', '7d-c20'),
    System(22, 22, 21, 22, 540, 2, 21, 9, 1441792, 465, ((6, 8, 87, 30), (4, 10, 86, 24), (4, 14, 151, 17)),
           'f364cbadc5ad5598 a3468599d99a4379 930ec097b92b6ba5 98c7e0eb2bcacf4d edd570131b18c725 c210979208092526 a0d6a2073316ec0c', '7d-c20'),
    System(171, 22, 21, 22, 686, 2, 21, 9, 851968, 465, ((6, 7, 471, 34), (4, 11, 85, 22), (4, 15, 150, 16)), None, '79-c169'))}
THR = (256, 234, 215, 197, 181, 165, 152, 139)
RHO = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
pack = lambda ws: struct.pack('<%dQ' % len(ws), *ws)
unpack = lambda b: list(struct.unpack('<%dQ' % (len(b) // 8), b))
limbs = lambda v, n: [v >> 64 * i & M64 for i in range(n)]
join = lambda ws: sum(w << 64 * i for i, w in enumerate(ws))
add = lambda vs: reduce(xor, vs, 0)
array = lambda ws: (ctypes.c_uint64 * len(ws))(*ws)
log2up = lambda x: (x - 1).bit_length()
pi = lambda l: l // 5 + 5 * ((2 * (l % 5) + 3 * (l // 5)) % 5)


def build():
    with tempfile.TemporaryDirectory() as folder:
        out = folder + '/claws.so'
        line = ['cc', '-O2', '-Wno-psabi', '-shared', '-fPIC', '-o', out, str(HERE / '_recursion_claws.c')]
        if subprocess.run(line + ['-march=native'], capture_output=True).returncode:
            subprocess.run(line, check=True)
        lib = ctypes.CDLL(out)
    primes = [p for p in range(2, 410) if all(p % d for d in range(2, p))]

    def cube_root(x):
        r = 0
        for b in range(70, -1, -1):
            r |= ((r | 1 << b) ** 3 <= x) << b
        return r
    lib.setup(array([cube_root(p << 192) & M64 for p in primes]), array([isqrt(p << 128) & M64 for p in primes[:8]]))
    lib.claw.restype = lib.grind.restype = ctypes.c_uint64
    return lib


C = build()


class Refused(Exception):
    pass


def require(ok, why):
    if not ok:
        raise Refused(why)


# Fields, section 1.
EMB_U = join((0x8e599c5a232d87bc, 0x2adec2f6fb57d3df, 0xaab608238858a420, 0xc034656ab987bbf2))
EMB_A, EMB_B = join((0x18ef95c0b8a653e4, 0x800000000000000d)), join((0xc5c2c5b07b6f896c, 0xc034656ab987bbf2))
emb = lambda z: (z & M64) ^ mul4(z >> 64, EMB_U)


def lam(rho, e):
    e0, e1, e2, e3 = limbs(e, 4)
    return e0 ^ mul(e2, EMB_B) ^ mul(e3, mul(EMB_A, EMB_B)) ^ mul(rho, e1 ^ mul(e2, EMB_A) ^ mul(e3, EMB_B ^ mul(EMB_A, EMB_A)))


eq = lambda a, b, mul=mul: reduce(mul, (1 ^ x ^ y for x, y in zip(a, b)), 1)
eq_at = lambda a, j, mul=mul: eq(a, [j >> i & 1 for i in range(len(a))], mul)
dot = lambda a, b, mul=mul: add(mul(x, y) for x, y in zip(a, b))


# The inner hash, section 2.
def round_constants():
    out, r = [], 1
    for _ in range(24):
        v = 0
        for j in range(7):
            r = (r << 1 ^ (r >> 7) * 0x71) % 256
            v |= (r >> 1 & 1) << (1 << j) - 1
        out.append(v)
    return out


RC = round_constants()


def p12(s):
    rol = lambda a, n: (a << n | a >> 64 - n) & M64
    for rc in RC[12:]:
        c = [add(s[x::5]) for x in range(5)]
        b = [0] * 25
        for l in range(25):
            b[pi(l)] = rol(s[l] ^ c[(l + 4) % 5] ^ rol(c[(l + 1) % 5], 1), RHO[l])
        s = [b[l] ^ ~b[l - l % 5 + (l + 1) % 5] & b[l - l % 5 + (l + 2) % 5] for l in range(25)]
        s[0] ^= rc
    return s


def hash_counted(salt, ws, dom, tag):
    s, ws = [0] * 17 + salt[:6] + [tag + (dom << 16), salt[6]], [len(ws)] + ws
    for i in range(0, len(ws), 16):
        s = p12((ws[i:i + 16] + [0] * 17)[:17] + s[17:])
    return s[:7]


# The outer hash, section 3.
first_block = lambda label, key=bytes(64): label.ljust(64, b'\0') + key


def outer_key(system, ident, stmt):
    head = struct.pack('<IHBB', 8 + len(stmt), 0, system.byte, 0)
    return hashlib.sha512(first_block(b'aggregate/outer-key') + head + ident + bytes(8) + pack(stmt[1:])).digest()


class Trees:
    def __init__(self, st, bits):
        self.block, self.bits = first_block(b'aggregate/outer-tree', st), bits
        self.start = hashlib.sha512(self.block)

    def __call__(self, index, height, tree, words):
        h = self.start.copy()
        h.update(struct.pack('<IBBH', index, height, tree, len(words)) + pack(words))
        return tuple(limbs(int.from_bytes(h.digest()[:32], 'little') % (1 << self.bits), 4))


width = lambda gv: gv % 64 + (6 if gv >= 64 else 5)


class Rounds:
    def __init__(self, system, st, proof):
        self.byte, self.block0 = system.byte, first_block(b'aggregate/outer-round', st)
        self.cv, self.msg, self.i, self.out = bytes(64), [], 0, None
        count = -(-nonce_bits(system) // 64)
        self.nonces, self.proof, self.at = join(proof[:count]), proof[count:], 0

    def call(self, msg):
        """The bytes of the next round's call on this message, but for the number of the block."""
        z = {14: 3, 15: 2, 0: 1}.get((9 + len(msg)) % 16, 0)
        return self.block0 + struct.pack('<IHBB', len(msg), self.i, self.byte, 0) + self.cv + bytes(8 * z) + pack(msg)

    def draw(self):
        if self.msg or self.out is None:
            self.body, self.j, self.out = hashlib.sha512(self.call(self.msg)), 0, []
            self.cv, self.msg, self.i = self.output(0), [], self.i + 1
        if not self.out:
            self.j += 1
            self.out = unpack(self.output(self.j))[::-1]
        return self.out.pop()

    def output(self, j):
        h = self.body.copy()
        h.update(struct.pack('<I', j))
        return h.digest()

    def hint(self, n, what=None):
        require(self.at + n <= len(self.proof), 'Length')
        self.at += n
        return self.proof[self.at - n:self.at]

    def words(self, n, what=None):
        w = self.hint(n, what)
        self.msg += w
        return w

    def read(self, n, what=None, size=2):
        w = self.words(size * n, what)
        return [join(w[size * j:size * j + size]) for j in range(n)]

    def read_list(self, n, what=None):
        w = self.words(2 * n, what)
        return [w[j] | w[n + j] << 64 for j in range(n)]

    def chal(self):
        return self.draw() | self.draw() << 64

    def chals(self, n):
        return [self.chal() for _ in range(n)]

    def take(self, gv, what):
        v = self.nonces % (1 << width(gv))
        self.nonces >>= width(gv)
        return v

    def nonce(self, gv, what=None):
        self.msg.append(self.take(gv, what))
        w = self.draw()
        require(w % (1 << gv % 64) == 0 and (w >> gv % 64) % 256 < THR[gv // 64], 'Grinding')

    def pow(self, deg):
        self.nonce(log2up(deg) + 14)

    def opened(self, *level):
        pass

    def done(self):
        require(self.at == len(self.proof), 'Length')
        require(self.nonces == 0, 'NonceBlock')


def top_degree(k, lf):
    return 3 if 6 <= k < 9 or 12 <= k < 13 + lf else 2


def nonce_bits(s):
    pw, lf = lambda deg: width(log2up(deg) + 14), log2up(s.nb + s.na)
    fv = 7 + lf
    nb = pw(13 + fv) + pw(5) + 5 * (9 * pw(3) + fv * pw(2) + pw(5)) + (6 + lf) * pw(2) + sum(pw(top_degree(k, lf)) for k in range(9 + fv))
    nb += pw(s.m + 7) + (s.m - 5) * pw(3) + 5 * pw(4) + width(s.gm)
    nb += sum(k * pw(4) + (k - 1) * pw(1) + width(gq) for k, _, gq, _ in s.levels)
    return nb + (s.mu - sum(l[0] for l in s.levels)) * pw(2) + s.absorbed * (len(s.levels) - 1) * pw(1)


# The code, section 4.
def subspace(z, n):
    s = [z]
    for _ in range(n):
        s.append(mul(s[-1], s[-1]) ^ s[-1])
    return s


def enc(a, f):
    a = list(a) + [0] * ((1 << log2up(len(a))) - len(a))
    while len(a) > 1:
        h = len(a) // 2
        a = [a[j] ^ mul(f[h.bit_length() - 1], a[j + h]) for j in range(h)]
    return a[0]


over = lambda o, f: mul(enc(o, f), f[-1])


# Tables, section 6, from the packed form of code/aggregate/verify/src/table/decode.rs.
class Packed:
    def __init__(self, b):
        assert b[:4] == b'TRC2'
        at = 4
        while b[at] & 128:
            at += 1
        self.b, self.at, self.offset, self.width, self.p = b, at + 6, int.from_bytes(b[at + 2:at + 6], 'big'), 2 ** 32 - 1, [1024] * (3 * 34 * 256)

    def byte(self, base):
        out = 0
        for depth in range(8):
            if self.width < 2 ** 24:
                self.offset, self.width, self.at = self.offset % 2 ** 24 * 256 + self.b[self.at], self.width * 256, self.at + 1
            node = base + 2 ** depth + out
            weight = self.p[node]
            lower = self.width // 2048 * weight
            one = self.offset >= lower
            self.offset, self.width = (self.offset - lower, self.width - lower) if one else (self.offset, lower)
            self.p[node] = weight - weight // 32 if one else weight + (2048 - weight) // 32
            out = 2 * out + one
        return out

    def v(self, ch):
        x = k = 0
        while True:
            c = self.byte(256 * (3 * ch + min(k, 2)))
            x |= (c & 127) << 7 * k
            if c < 128:
                return x
            k += 1

    def z(self, ch):
        u = self.v(ch)
        return -(u >> 1) - 1 if u & 1 else u >> 1

    def rising(self, count, ch):
        out = []
        for _ in range(count):
            out.append((out[-1] if out else 0) + self.v(ch))
        return out

    def rows(self):
        n, rows = self.v(10), []
        while len(rows) < n:
            op, key = self.v(11), rows[-1][0] if rows else 0
            count, key = (op >> 1, key + self.v(11)) if op & 1 else (1, key + (op >> 1))
            pat, shift = self.v(12), self.v(13)
            step, sstep = (self.v(14), self.z(15)) if op & 1 else (0, 0)
            rows += [(key + j * step, pat, shift + j * sstep) for j in range(count)]
        return rows

    def front(self, kept, ch, signed):
        i = self.v(ch)
        x = (self.z(ch + 1), self.z(ch + 2), (self.z if signed else self.v)(ch + 3)) if i == 16 else kept[i]
        kept[:] = ([x] + kept[:i] + kept[i + 1:])[:16]
        return x


@lru_cache(None)
def term_list(name):
    r = Packed((CRATES / 'verify/tables' / (name + '.trc')).read_bytes())
    root = lru_cache(None)(lambda x, a: power(kmul, x, 1 << (64 - a) % 64))
    for _ in range(3):
        r.v(0)
    for _ in range(3 * r.v(0)):
        r.v(0)
    ks = []
    for _ in range(r.v(3)):
        kind, x = r.v(1), r.v(2)
        ks.append((lambda: x, lambda: 1 << x, lambda: CB[x], lambda: root(1 << x // 64, x % 64))[kind]())
    coefs = [1]
    for _ in range(r.v(3)):
        l = r.v(4)
        coefs.append(ks[r.v(5)] << 64 * l if l < 4 else join([([0] + ks)[r.v(5)] for _ in range(4)]))
    patterns = []
    for _ in range(r.v(3)):
        items = []
        for _ in range(r.v(6)):
            v = r.v(7)
            c, kind, pay = v % 64, v // 64 % 4, v // 256
            if kind == 0:
                items.append((c, coefs[pay]))
            elif kind == 1:
                items += [(c + l, mul4(coefs[pay], 1 << 64 * l)) for l in range(4)]
            else:
                items += [(c + j, root(1 << pay // 256 + j, pay // 4 % 64) << 64 * (pay % 4)) for j in range(r.v(8))]
        patterns.append(items)
    templates = []
    for _ in range(r.v(3)):
        h = r.v(9)
        if h & 1:
            rb, base = templates[-(h >> 1)]
            drop = set(r.rising(r.v(16), 17))
            templates.append((rb, sorted(r.rows() + [x for i, x in enumerate(base) if i not in drop])))
        else:
            templates.append((h >> 1, r.rows()))
    entries = [w for t, (_, rows) in enumerate(templates) for key, pat, shift in rows for c, e in patterns[pat]
               for w in [t, key % 4, key // 4, c + shift] + limbs(e, 4)]
    sets = [r.rising(r.v(18), 19) for _ in range(r.v(18))]
    terms, near, far, r0, off = [], [], [], 0, 0
    for t in range(len(templates)):
        before = []
        for _ in range(r.v(20)):
            tabs, block = sets[r.v(21)], []
            for k in range(r.v(22)):
                h = r.v(23)
                if k < len(before):
                    r0, c0, n = (a + b for a, b in zip(before[k], r.front(near, 24, True)))
                else:
                    a, b, n = r.front(far, 28, False)
                    r0, c0 = r0 + a, r0 + a + off + b
                sr, sc = ((0, 0), (1, 1), (1, 0), (0, 1))[h % 8] if h % 8 < 4 else (r.v(32), r.v(32))
                e, off = coefs[r.v(33)] if h >= 8 else 1, c0 - r0
                terms += [w for tab in tabs for w in [tab, t, r0, sr, c0, sc, n] + limbs(e, 4)]
                block.append((r0, c0, n))
            before = block
    return len(templates), array([rb for rb, _ in templates]), len(entries) // 8, array(entries), len(terms) // 11, array(terms)


@lru_cache(None)
def tab(s, point):
    nt, rb, ne, entries, nterms, terms = term_list(s.tables)
    out, size = array([0] * 4), ctypes.c_uint64
    C.tab(array([w for v in point for w in limbs(v, 4)]), s.MU, s.MR, size(nt), rb, size(ne), entries, size(nterms), terms, out)
    return join(out)


# The verifier of the outer proof, section 7.
def plain(t, claim, what=None):
    c0, c2 = t.read(2, what)
    t.pow(2)
    r = t.chal()
    return r, c0 ^ mul(r, claim ^ c2 ^ mul(r, c2))


def keccak(t, s):
    lf, claim = log2up(s.nb + s.na), 0
    fv = 7 + lf

    def eq_n(o, n):
        nonlocal claim
        h = t.read(n)
        t.pow(n)
        r = t.chal()
        claim ^= add(mul(o ^ power(mul, r, i + 1), h[i]) for i in range(n))
        return r

    def cubic():
        nonlocal claim
        c0, c2, c3 = t.read(3)
        t.pow(3)
        r = t.chal()
        claim = c0 ^ mul(r, claim ^ mul(r ^ 1, c2 ^ mul(r ^ 1, c3)))
        return r

    def close(w):
        nonlocal claim
        b = t.read(5)
        t.pow(5)
        eta = t.chal()
        claim ^= add(mul(w[x], b[x] ^ b[(x + 2) % 5] ^ mul(b[(x + 1) % 5], b[(x + 2) % 5])) ^ mul(power(mul, eta, x + 1), b[x]) for x in range(5))
        return eta
    lanes = lambda eta, pl: [mul(power(mul, eta, l % 5 + 1), pl[l // 5]) for l in range(25)]
    turned = lambda a, b: lru_cache(None)(lambda d: dot(a[d % 64:] + a[:d % 64], b))
    t.pow(13 + fv)
    zeta, r0 = t.chal(), t.chals(9 + fv)
    r = [eq_n(r0[k], top_degree(k, lf)) for k in range(9 + fv)]
    rz, pl, rt = r[:6], eq_table(mul, r[6:9]), r[9:]
    ca = add(eq_table(mul, rt[4:4 + lf])[:s.nb])
    off = [add(pl[2:5]) ^ mul(ca, pl[4])] * 2 + [add(pl[1:5]) ^ mul(ca, pl[3] ^ pl[4])] * 3
    w = [mul(power(mul, zeta, x), 1 ^ mul(rt[3], off[x])) for x in range(5)]
    eta = close(w)
    cw, eta2 = [mul(w[l % 5], pl[l // 5]) for l in range(25)], mul(eta, eta)
    carried = [('call', 0, 24 + l, cw[l], 5) for l in range(25)] + [('call', 1, (49 if l < 7 else 39) + l, cw[l], 5) for l in range(25) if l < 7 or l >= 17]
    for at, v in ((0, w[1] ^ w[4] ^ eta2), (8, w[0] ^ w[2] ^ mul(eta2, eta)), (16, w[0])):
        carried += [('and', 0, at + y, mul(v, pl[y]), 5) for y in range(8)]
    carried += [('constant', j, RC[17 + 6 * j], mul(w[0], pl[0]), 5) for j in (0, 1)]
    kf = [1] * 5
    for i in range(4, -1, -1):
        g = lanes(eta, pl)
        r = [cubic() for _ in range(9)]
        pl, rt = eq_table(mul, r[6:9]), [eq_n(o, 2) for o in rt]
        R, ps = turned(eq_table(mul, rz), eq_table(mul, r[:6])), add(pl[:5])
        w = [0] * 5
        for l0 in range(25):
            l1, l4 = l0 - l0 % 5 + (l0 + 1) % 5, l0 - l0 % 5 + (l0 + 4) % 5
            w[l0 % 5] ^= mul(mul(pl[l0 // 5], g[pi(l0)]), R(RHO[l0])) ^ mul(ps, mul(g[pi(l1)], R(RHO[l1])) ^ mul(g[pi(l4)], R(RHO[l4] + 1)))
        eta, kf[i], rz = close(w), mul(pl[0], R(0)), r[:6]
        carried += [('constant', j, RC[12 + 6 * j + i], mul(w[0], pl[0]), i) for j in (0, 1)]
    carried = [(kind, j, at, reduce(mul, kf[:origin], coef)) for kind, j, at, coef, origin in carried]
    g, ru, half = lanes(eta, pl), rt[4 + lf:] + rt[:3], [1 ^ rt[3], rt[3]]
    rb, lz = eq_table(mul, rt[4:4 + lf]), eq_table(mul, rz)
    for kind, j, word, coef in carried:
        if kind == 'constant':
            claim ^= mul(mul(half[j], add(rb[:s.nb])), mul(coef, add(lz[z] for z in range(64) if word >> z & 1)))
    r = []
    for _ in range(6 + lf):
        x, claim = plain(t, claim)
        r.append(x)
    rc, sb = eq_table(mul, r[:6]), eq_table(mul, r[6:])
    q = {'call': dot(rb[:s.nb], sb), 'and': dot(rb[s.nb:s.nb + s.na], sb[s.nb:])}
    V = [mul(q['call'], mul(half[1], rc[24 + l]) ^ (mul(half[0], rc[l - (l > 16)]) if l != 16 else 0)) for l in range(25)]
    columns = add(mul(mul(half[j], q[kind]), mul(coef, rc[at])) for kind, j, at, coef in carried if kind != 'constant')

    def left(bits):
        Rs = turned(lz, bits)
        ga, gb = ([mul(g[pi(l)], Rs(RHO[l] + d)) for l in range(25)] for d in (0, 1))
        return add(mul(V[l], ga[l] ^ add(ga[(l + 1) % 5::5]) ^ add(gb[(l + 4) % 5::5])) for l in range(25)) ^ mul(Rs(0), columns)
    bits = t.read_list(64, ('bits', left, claim))
    require(left(bits) == claim, 'Lincheck')
    return (ru + r + [0] * s.mu)[:s.mu], bits


def samples(t):
    points = [(t.chal(), t.chal()) for _ in range(5)]
    require(len({z for z, _ in points}) == 5, 'Points')
    v = t.read(10)
    return points, list(zip(v[::2], v[1::2]))


def fold(folds, point, row):
    """folds lists (cf, bf) from the top bit down."""
    row = list(row) + [0] * ((1 << len(folds)) - len(row))
    for r, beta in folds:
        h, keep, take = len(row) // 2, 1 ^ r, r ^ mul(beta, point)
        row = [mul(keep, row[j]) ^ mul(take, row[j + h]) for j in range(h)]
    return row[0]


def climb(t, H, tree, depth, rows):
    known = [(x, H(x, 0, tree, row)) for x, row in rows.items()]
    for height in range(1, depth + 1):
        up, a = [], 0
        while a < len(known):
            j, d = known[a]
            paired = j % 2 == 0 and a + 1 < len(known) and known[a + 1][0] == j + 1
            other = known[a + 1][1] if paired else tuple(t.hint(4, ('sibling', tree, height - 1, j ^ 1)))
            up.append((j >> 1, H(j >> 1, height, tree, other + d if j % 2 else d + other)))
            a += 1 + paired
        known = up
    return known[0][1]


def queries(words, count, depth):
    return [words[h % len(words)] >> 32 * (h // len(words)) & (1 << depth) - 1 for h in range(count)]


def opening(t, s, H, claim, w0, root, points, halves):
    n, drawn, weights = s.mu, [], []
    pairs = lambda ws: [ws[j] | ws[j + 1] << 64 for j in range(0, len(ws), 2)]
    for i, (k, rate, gq, count) in enumerate(s.levels):
        n -= k
        merged, folds, last, tree, depth = [], [], i + 1 == len(s.levels), 15 + i if i else 1, n + rate
        for c in range(k - 1, -1, -1):
            c0, c2, e0, e1 = t.read(4)
            t.pow(4)
            r, beta = t.chals(2)
            require(r != 1, 'Fold')
            claim = c0 ^ mul(r, claim ^ c2 ^ mul(r, c2)) ^ mul(beta, e0 ^ mul(r, e0 ^ e1))
            merged = [(mul(g, 1 ^ r ^ mul(r, power(mul, y, 1 << c))), z, y) for g, z, y in merged]
            V, old = [mul(1 ^ r, b1) ^ mul(r ^ mul(beta, z), b2) for (z, _), (b1, b2) in zip(points, halves)], points
            drawn.append(r)
            folds.append((r, beta))
            if c:
                points, halves = samples(t)
                t.pow(1)
                eta = t.chals(5)
                claim ^= dot(eta, V)
                merged += [(g, z, y) for g, (z, y) in zip(eta, old)]
        first = fold(folds, 0, [1])
        if last:
            G, o = t.read_list(1 << n, ('table', first, folds)), t.read(k, ('overflow',))
        else:
            below, o = tuple(t.words(4, ('root', 16 + i))), t.read(k)
            points, halves = samples(t)
        t.nonce(gq, (tree, count, depth))
        xs = queries([t.draw() for _ in range(-(-count // 2))], count, depth)
        rows = {x: t.hint((2 << k) - 2, ('rest', tree, x)) if last else t.hint(2 << k if i else (1 << s.mu) - s.cut >> n, ('row', tree, x)) for x in sorted(set(xs))}
        if s.absorbed and not last:
            t.msg += [w for row in rows.values() for w in row]
            t.pow(1)
        ga, gb = t.chals(5), [] if last else t.chals(count)
        claim ^= dot(ga, V)
        for g, z, _ in merged + [(g, z, y) for g, (z, y) in zip(ga, old)]:
            f = subspace(z, n)
            claim ^= mul(g, over(o, f))
            weights.append((g, f[:n]))
        value = {}
        for x, row in rows.items():
            f = subspace(cm(x), n)
            if last:
                rows[x] = limbs(mul(inv2(first), enc(G, f) ^ over(o, f) ^ fold(folds, f[0], [0] + pairs(row))), 2) + row
            else:
                value[x] = fold(folds, f[0], pairs(row) if i else row) ^ over(o, f)
        require(climb(t, H, tree, depth, rows) == root, 'Merkle')
        if not last:
            claim ^= add(mul(g, value[x]) for g, x in zip(gb, xs))
            weights += [(g, subspace(cm(x), n - 1)) for g, x in zip(gb, xs)]
            t.opened(tree, xs, gb, first, len(drawn))
            root = below

    def ends(p):
        w = w0(p) ^ add(reduce(mul, (1 ^ a ^ mul(a, b) for a, b in zip(p, f)), g) for g, f in weights)
        return w, dot(eq_table(mul, p[:n]), G)
    for j in range(n):
        r, claim = plain(t, claim, ('last', claim, drawn, ends) if j == n - 1 else None)
        drawn.append(r)
    require(mul(*ends(drawn[::-1])) == claim, 'OpeningFinal')


def outer_verify(s, ident, stmt, proof, named=True, bits=256, transcript=Rounds):
    require(stmt[0] == 1 and len(stmt) <= 1 << s.sl, 'Unsupported')
    st = outer_key(s, ident, stmt) if named else bytes(64)
    t = transcript(s, st, proof)
    t.msg += unpack(ident) + [0] + stmt[1:]
    t.words(1)
    root = tuple(t.words(4, ('root', 1)))
    points, halves = samples(t)
    rp, bit = keccak(t, s)
    t.pow(s.m + 7)
    delta, tau, rho = eq_table(mul, t.chals(6)), t.chals(s.m), t.chal()
    t_bits = 0
    for i in range(64):
        t_bits ^= mul(delta[i], dot([1 << z for z in range(64)], bit))
        bit = [mul(v, v) for v in bit]
    claim, rx = 0, [0] * s.m
    for k in range(s.m - 1, 4, -1):
        ds, c2 = t.read(2)
        t.pow(3)
        r = rx[k] = t.chal()
        claim ^= mul(mul(r, r ^ 1), c2) ^ mul(r ^ tau[k], ds)
    for k in range(4, -1, -1):
        c0, c2, c3 = t.read(3)
        t.pow(4)
        r = rx[k] = t.chal()
        claim = c0 ^ mul(r, claim ^ c2 ^ c3) ^ mul(mul(r, r), c2 ^ mul(r, c3))
    wl = mul(mul(1 ^ tau[4], 1 ^ rx[4]), eq(tau[:4], rx[:4])) ^ mul(tau[4], rx[4])
    v = t.read(3, ('products', wl, claim), 4)
    require(mul(wl, lam(rho, mul4(v[0], v[1]) ^ v[2])) == claim, 'Rows')
    t.nonce(s.gm)
    rs, rh, ts, (m1, m2) = t.chals(2), t.chal(), t.chals(s.sl), t.chals(2)
    claim = t_bits ^ mul(m1, add(mul(eq_at(rs, i), lam(rh, v[i])) for i in range(3))) ^ mul(m2, dot(eq_table(mul, ts), stmt))

    def w0(p):
        y, q, total = p[6:12] + p[:6] + p[12:], rp, 0
        for i in range(64):
            total ^= mul(delta[i], eq(q, p))
            q = [mul(a, a) for a in q]
        P = y + [0] * (s.MU - s.mu) + rx + [0] * (s.MR - s.m) + rs + [0] * 4
        place = (1 << s.mu) - s.cut - (1 << s.sl) >> s.sl
        return total ^ mul(m1, lam(rh, tab(s, tuple(map(emb, P))))) ^ mul(m2, mul(eq(ts, y), eq_at(y[s.sl:], place)))
    opening(t, s, Trees(st, bits), claim, w0, root, points, halves)
    t.done()
    return t


# The scheme, for nu = 8: H = 256 keys a shard, at most 192 signers an inner proof, CZ = 19.
def message_table(s, A, message, counts):
    """Msg(A), section 8, where each inner proof names one message."""
    b = bytearray(message.ljust(208, b'\0'))
    b[len(message)] ^= 0x1f
    b[71 if len(message) <= 71 else 207] ^= 0x80
    words = unpack(bytes(b)) + [0 if len(message) <= 71 else M64]
    col, row, sel, tb = A[:s.MU], A[s.MU:s.MU + s.MR], A[s.MU + s.MR:-4], A[-4:]
    eb, ez = eq_table(mul4, list(row[:4] + sel)), eq_table(mul4, col[2:10])
    places = [(1, 8 + i) for i in range(9)] + [(1, 23 + i) for i in range(9, 26)] + [(0, 2)]
    line = add(mul4(eq_at(row[4:18], cr + 2 * idx, mul4), add(eb[z] for z in range(64) if w >> z & 1)) for w, (cr, idx) in zip(words, places))
    f = reduce(mul4, [1 ^ x for x in col[10:] + row[18:]], eq_at(tb, 14, mul4))
    return mul4(mul4(f, line), add(mul4(eq_at(col[:2], c, mul4), add(ez[:64 + n])) for c, n in enumerate(counts)))


free = lambda s: [i for i in range(s.MU + s.MR + 4, -1, -1) if i < 19 or s.MU <= i < s.MU + 18 or i >= s.MU + s.MR]


def statement(s, header, message, maps, A, v):
    w = unpack(header)
    salt = w[8:13] + [w[13] & ~31, w[14]]
    stmt = ([1, 65535] + [int(x, 16) for x in s.key.split()] + w[1:8] + salt + [0] * 32)[:32] + [x for e in A[::-1] + (v,) for x in limbs(e, 4)]
    for bitmap in maps:
        code = [bitmap.bit_count() + (len(message) << 16)] + unpack(message.ljust(-(-len(message) // 8) * 8, b'\0'))
        stmt += limbs(bitmap, 4) + hash_counted(salt, code, 0x29, 1)
    return stmt


identifier = lambda header: hashlib.sha512(first_block(b'aggregate/id') + pack([len(header) // 8]) + header).digest()


def verify(header, message, data, need, **switches):
    """Verify from step 2 on, for a well-formed header, message and need (weight at least 'need'). Gives the signers."""
    w = unpack(header)
    n = w[0] >> 32
    weights, bw = [1] * n if w[0] >> 8 & 1 else w[15:], -(-n // 8)
    require(0 < len(data) <= 80261 + 4 * bw, 'Length')
    require(data[0] in (16, 18, 20, 22), 'SystemByte')
    s = SYSTEMS[data[0]]
    end = 1 + (4 if s.byte & 4 else 1) * (1 + bw)
    require(len(data) >= end and (len(data) - end) % 8 == 0, 'Length')
    marks, maps = data[1:end:1 + bw], [int.from_bytes(data[a + 1:a + 1 + bw], 'little') for a in range(1, end, 1 + bw)]
    require(all(m % 16 == 0 and b >> n == 0 and 0 < b.bit_count() <= 192 for m, b in zip(marks, maps)), 'Bitmap')
    require(not any(marks), 'Cover')
    signers = [i for i in range(n) if reduce(int.__or__, maps) >> i & 1]
    require(sum(weights[i] for i in signers) >= need, 'BelowNeed')
    words = unpack(data[end:])
    require(len(words) >= 4 * 43, 'Length')
    A = [0] * (s.MU + s.MR + 5) + [1]
    for j, i in enumerate(free(s)):
        A[i] = join(words[4 * j:4 * j + 4])
    A, v = tuple(A), join(words[168:172])
    outer_verify(s, identifier(header), statement(s, header, message, maps, A, v), words[172:], **switches)
    require(tab(s, A) ^ message_table(s, A, message, [b.bit_count() for b in maps]) == v, 'Accumulator')
    return signers
