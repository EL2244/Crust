# wires.py: reads a program of the block proof, puts its wires in a normal form, and builds the gates of S2 in the same form
import struct, functools, collections
NOL, VIEW, SUM, LATE = 2**32 - 1, 0, 1, 5
@functools.lru_cache(None)
def mul(a, b):      # modulo x^128 + x^7 + x^2 + x + 1
    if a == 1 or b == 1: return a * b
    r = 0
    while b: low = b & -b; r ^= a * low; b ^= low
    for _ in range(2): h = r >> 128; r = r & 2**128 - 1 ^ h ^ h << 1 ^ h << 2 ^ h << 7
    return r
def bits(m):
    while m: low = m & -m; yield low.bit_length() - 1; m ^= low

class Program:
    def __init__(s, path):
        b = open(path, 'rb').read(); s.calls = struct.unpack_from('<I', b)[0]; o, part = 24, []
        for size in 24, 56, 4, 4, 8, 8, 16, 16, 48: n, = struct.unpack_from('<Q', b, o); part.append(b[o + 8:o + 8 + n * size]); o += 8 + n * size
        u = lambda x: struct.unpack('<%dI' % (len(x) // 4), x); f = lambda x: [int.from_bytes(x[i:i + 16], 'little') for i in range(0, len(x), 16)]
        w, xs, s.rows, ls, ps, k, maps = u(part[1]), u(part[2]), list(u(part[3])), u(part[4]), u(part[5]), f(part[6]), f(part[7]); s.maps = [tuple(1 << i for i in range(128))] + [tuple(maps[i:i + 128]) for i in range(128, len(maps), 128)]
        s.wires = []
        for i in range(0, len(w), 14):
            t, m, c, _, *l = w[i:i + 8]; a, na, d, nd, e, ne = w[i + 8:i + 14]; lanes = lambda x: frozenset(divmod(y, 50) for y in x if y != NOL)      # (call, 2 lane + side)
            s.wires.append(['view', m, lanes(l[:2]), lanes(l[2:])] if t == VIEW else ['sum', k[c], list(xs[a:a + na]), [(ls[2 * j], k[ls[2 * j + 1]]) for j in range(d, d + nd)], [ps[2 * j:2 * j + 2] for j in range(e, e + ne)]] if t == SUM else ['late' if t == LATE else 'word', c])
        s.fixed = []
        for i in range(0, len(part[8]), 48):
            l = u(part[8][i:i + 24]); c = int.from_bytes(part[8][i + 32:i + 48], 'little')
            s.fixed += [x for x in ((frozenset(divmod(y, 50) for y in (l[0], l[1], l[4]) if y != NOL), c % 2**64), (frozenset(divmod(y, 50) for y in (l[2], l[3], l[5]) if y != NOL), c >> 64)) if x[0] or x[1]]

class Forms:
    """A form is {coefficient: set of atoms, as a mask}; atom 0 is the constant 1. A wire with products is an atom. Its name is its polynomial if that is short, and otherwise its factors."""
    def __init__(s): s.ids, s.short = {1: 0}, {0: {(): 1}}
    def atom(s, key, short=None):
        if key not in s.ids: s.ids[key] = len(s.ids); s.short[s.ids[key]] = short
        return {1: 1 << s.ids[key]}
    def variable(s, key): f = s.atom(key); s.short[s.ids[key]] = {(s.ids[key],): 1}; return f
    @staticmethod
    def add(*fs):
        o = {}
        for f in fs:
            for c, m in f.items(): o[c] = o.get(c, 0) ^ m
        return o
    scale = staticmethod(lambda f, k: Forms.add(*({mul(c, k): m} for c, m in f.items())))
    @staticmethod
    def flat(f):
        o = collections.defaultdict(int)
        for c, m in f.items():
            for a in bits(m): o[a] ^= c
        return frozenset((a, c) for a, c in o.items() if c)
    def polynomial(s, f):
        o = collections.defaultdict(int)
        if sum(m.bit_count() for m in f.values()) > 8: return None
        for a, c in s.flat(f):
            if s.short[a] is None: return None
            for m, k in s.short[a].items(): o[m] ^= mul(c, k)
        return o
    def products(s, linear, pairs):
        p, factors = s.polynomial(linear), [(s.polynomial(a), s.polynomial(b)) for a, b in pairs]
        if p is None or any(a is None or b is None for a, b in factors): return s.atom((s.flat(linear), frozenset(collections.Counter(frozenset([s.flat(a), s.flat(b)]) for a, b in pairs).items())))
        for a, b in factors:
            for m, c in a.items():
                for n, k in b.items(): p[tuple(sorted(m + n))] ^= mul(c, k)
        p = {m: c for m, c in p.items() if c}; return s.atom(frozenset(p.items()), p)
    def wire(s, P, top):      # a wire as {public words: form}
        out, used = [], {top}
        for i in range(top, -1, -1):
            if i in used and P.wires[i][0] == 'sum': w = P.wires[i]; used.update(w[2], (u for u, _ in w[3]), (u for p in w[4] for u in p))
        for i, w in enumerate(P.wires[:top + 1]):
            if i not in used: out.append(None)
            elif w[0] == 'view': out.append({(): s.variable((P.maps[w[1]], w[2], w[3]))})
            elif w[0] != 'sum': out.append({(tuple(w),): {1: 1}})
            else:
                o, pairs = collections.defaultdict(list), []; o[()].append({w[1]: 1} if w[1] else {})
                for u, c in [(u, 1) for u in w[2]] + w[3]:
                    for k, f in out[u].items(): o[k].append(f if c == 1 else s.scale(f, c))
                for u, v in w[4]:
                    a, b = out[u], out[v]; public = lambda x: len(x) == 1 and () not in x and list(x.values()) == [{1: 1}]
                    if public(b): a, b = b, a
                    if public(a): [o[tuple(sorted(next(iter(a)) + k))].append(f) for k, f in b.items()]
                    else: assert list(a) == list(b) == [()]; pairs.append((a[()], b[()]))
                o = {k: s.add(*v) for k, v in o.items()}
                if pairs: o[()] = s.products(o[()], pairs)
                out.append({k: f for k, f in o.items() if any(f.values()) or k == () and len(o) == 1})
        return out[top]

RHO, x, y = {(0, 0): 0}, 1, 0
for t in range(24): RHO[x, y] = (t + 1) * (t + 2) // 2 % 64; x, y = y, (2 * x + 3 * y) % 5
def round_constants():
    s, rc = 1, []
    for i in range(24):
        c = 0
        for j in range(7): c |= (s & 1) << 2**j - 1; s = (s << 1 ^ (s >> 7) * 0x71) & 255
        rc.append(c)
    return rc[12:]
def linear_layer():      # for each output bit, the input bits, as a mask: theta, rho and pi of FIPS 202
    at, L = lambda x, y, z: 1 << 64 * (x % 5 + 5 * y) + z % 64, [0] * 1600
    for (x, y), r in RHO.items():
        for z in range(64): L[64 * (y + 5 * ((2 * x + 3 * y) % 5)) + (z + r) % 64] = at(x, y, z) ^ sum(at(x - 1, j, z) + at(x + 1, j, z - 1) for j in range(5))
    return L
def inverse(L):
    rows = [m | 1 << 1600 + i for i, m in enumerate(L)]
    for i in range(1600):
        p = next(j for j in range(i, 1600) if rows[j] >> i & 1); rows[i], rows[p] = rows[p], rows[i]; r = rows[i]; rows = [m ^ r if m >> i & 1 and j != i else m for j, m in enumerate(rows)]
    return [m >> 1600 for m in rows]
def gates(F, v, beta):
    """The list of gates in S2, on the entries v"""
    L, RC = linear_layer(), round_constants(); lin = lambda M, a: [F.add(*(a[j] for j in bits(m))) for m in M]; step = lambda i, k: i // 320 * 320 + (i + 64 * k) % 320; one = {1: 1}
    chi = lambda a: [F.products(F.add(a[i], a[step(i, 2)]), [(a[step(i, 1)], a[step(i, 2)])]) for i in range(1600)]
    kappa = lambda a, n: [F.add(a[z], *(v[1600 + i] for i in range(4) if z < 64 and RC[3 * i + n] >> z & 1)) for z in range(1600)]
    x = v[:1600]; fw = kappa(chi(lin(L, kappa(chi(lin(L, kappa(x, 0))), 1))), 2); c = chi(x)
    iv = [F.products(x[i], [(F.add(x[step(i, 1)], one), c[step(i, 2)])]) for i in range(1600)]; bk = lin(inverse(L), iv)
    pack = lambda a: F.add(*(F.scale(f, beta[j]) for j, f in enumerate(a))); join = lambda y, a, b: [F.add(*(F.scale(y[64 * n + z], beta[n % 8]) for n in range(a, b + 1))) for z in range(64)]
    quarters = lambda y: [F.add(*(F.scale(y[16 * e + i], beta[8 * i]) for i in range(16))) for e in range(4)]; symbols = lambda y: [pack(y[16 * i:16 * i + 16]) for i in range(68)] + [pack(y[1088 + 128 * i:1216 + 128 * i]) for i in range(4)]
    four = lambda y: [q for r in ((0, 7), (8, 15), (16, 23), (24, 24)) for q in quarters(join(y, *r))]; times = lambda a, b: F.products({}, [(a, b)])
    g = symbols(fw) + symbols(bk) + four(lin(L, fw)) + [q for r in ((0, 1), (2, 3), (4, 7), (8, 15), (16, 16), (17, 23), (24, 24)) for q in quarters(join(fw, *r))] + four(iv) + four(bk)
    for e, d in (1620, 8), (1621, 4): g += [times(v[e], q) for q in quarters(join([F.add(bk[i], bk[i + 64 * d]) for i in range(512)], 0, 7))]
    g += quarters(join([times(x[i], x[512 + i]) for i in range(512)], 0, 7)) + [times(v[1620], v[1621]), times(v[1622], v[1623])]
    a, b = join(x, 0, 7), join(x, 8, 15); prime = lambda o: [F.add(*(F.scale(x[64 * (o + u) + z], mul(beta[u], beta[u])) for u in range(8))) for z in range(64)]
    return g + quarters([F.products(a[z], [(p, b[z])]) for z, p in enumerate(prime(0))]) + quarters([F.products(b[z], [(p, a[z])]) for z, p in enumerate(prime(8))])
def chi_is_inverted():      # on the 32 values of a row
    bit = lambda r, i: r >> i % 5 & 1; chi = lambda r: sum((bit(r, i) ^ (bit(r, i + 1) ^ 1) & bit(r, i + 2)) << i for i in range(5))
    return all(chi(sum((bit(r, i) ^ (bit(r, i + 1) ^ 1) & bit(chi(r), i + 2)) << i for i in range(5))) == r for r in range(32))
