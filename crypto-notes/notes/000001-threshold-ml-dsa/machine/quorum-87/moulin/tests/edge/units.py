"""units.py PRINT DRIVER...: procedures of the library and of the online phase at the borders of their contracts, against Python integers (drivers: kit/build.sh)."""
import sys, os, re, random, hashlib, itertools, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + '/../../ref', H + '/../../../../kit']
import impl, num, numpy as np
P, Q = 16291530649, 8380417; R = random.Random(5); M = 2**64
SIG = {n: [int(b) for b, _, _ in re.findall(r'\{(\d+), (\d+), (-?\d+)\}', a)[:-1]] for n, a in re.findall(r'\{"(\w+)", 0, \d+, \d+, (\{.*\}), prog_call', open(sys.argv[1] + '/c/prog_procs.c').read())}
OUT = {n: [int(b) for b, o, _ in re.findall(r'\{(\d+), (\d+), (-?\d+)\}', a)[:-1] if o == '1'] for n, a in re.findall(r'\{"(\w+)", 0, \d+, \d+, (\{.*\}), prog_call', open(sys.argv[1] + '/c/prog_procs.c').read())}
D = [impl.Driver([d]) for d in sys.argv[2:]]; N = collections.Counter(); bad = 0
def t(name, sc, arrs, res=None, *outs, mod=None):
    global bad
    if name not in SIG: N['absent ' + name] += 1; return
    line = ' '.join(['proc', name] + ['%x' % x for x in sc] + [impl.hx(a if isinstance(a, bytes) else b''.join(int(x).to_bytes(w, 'little') for x in a)) for a, w in zip(arrs, SIG[name])]); N[name] += 1
    for d in D:
        o = d.ask(line)[-1]; ok = o[0] == 'out' and (res is None or int(o[1], 16) == res)
        for k, e in enumerate(outs):
            if ok and e is not None:
                b, w = impl.un(o[2 + k]), OUT[name][k]; g = [int.from_bytes(b[i:i+w], 'little') for i in range(0, len(b), w)]
                ok = (g == list(e)) if not mod else ([x % mod[0] for x in g] == list(e) and max(g) < mod[1])
        if not ok: bad += 1; print('BAD', d.name, name, sc, str(o)[:120], 'expected', res, flush=True)
sc = lambda p: 2**44 % p if p == P else 1; inv = lambda a, p: pow(a, p - 2, p); dn = lambda a, p: a*inv(sc(p), p) % p; up = lambda a, p: a*sc(p) % p
E = lambda p: [0, 1, 2, p - 1, p - 2, p//2, p//2 + 1, 2**22 - 1 if p == P else 8191, 2**22, (p >> 22 << 22) - 1, p >> 22 << 22, R.randrange(p)]
def V(p, n): return [[p - 1]*n, [0]*n, [R.choice(E(p)) for _ in range(n)], [R.randrange(p) for _ in range(n)], [(p >> 22 << 22) - 1]*n]
encP = lambda v: b''.join((v[i] + (v[i+1] << 34)).to_bytes(9, 'little') for i in range(0, len(v) - 1, 2)) + (v[-1].to_bytes(5, 'little') if len(v) % 2 else b'')
enc = lambda v, p: encP(v) if p == P else b''.join(x.to_bytes(3, 'little') for x in v)
def cs(x, n): h = hashlib.new('KECCAK-KMAC-256'); h.update((bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-87 v1').ljust(136, b'\0') + x); return h.digest(n)
def lag(xs, k, y, p):
    a = b = 1
    for j, x in enumerate(xs):
        if j != k: a = a*(y - x) % p; b = b*(xs[k] - x) % p
    return a*inv(b, p) % p
def emul(a, b, p):
    d = len(a); r = [0]*d
    for i in range(d):
        for j in range(d): r[(i + j) % d] += a[i]*b[j]*((17 if p == P else 5) if i + j >= d else 1)
    return [x % p for x in r]
def epow(a, e, p):
    r = [1] + [0]*(len(a) - 1)
    for b in bin(e)[2:]: r = emul(r, r, p); r = emul(r, a, p) if b == '1' else r
    return r
def tw(v, b):
    global bad
    w0, w1 = b*2**22 % P, b*2**43 % P; N['j_tw'] += 1
    for d in D:
        o = d.ask('proc j_tw %x %x %x' % (v, w0, w1))[-1]
        if o[0] != 'out' or int(o[1], 16) % P != v*b % P or int(o[1], 16) >= 3*P: bad += 1; print('BAD', d.name, 'j_tw', v, b, o)
W = [0, 1, M - 1, M - 2, 2**63, 2**32 - 1, 2**32, 2**44, P*(M//P) - 1, P*(M//P), Q*(M//Q) - 1, Q*(M//Q), P, Q, P - 1] + [R.randrange(M) for _ in range(40)]
for x in W: t('j_redq', [x], [], x % Q); t('j_redp', [x], [], x % P)
for a in E(P) + [2**42 - 1, 2**42 - 2**22, 2**42 - 2**21, 2**21 - 1, 2**21, P, 2*P, 3*P, 63*P, 269*P]:
    for b in E(P):
        t('j_montp', [a, b], [], dn(a*b, P)); t('j_montw', [a, b], [], dn(a*b, P)); tw(a, b)
for a, b, c in itertools.product((0, 1, 2**60 - 1, 2**22 - 1, P << 22, R.randrange(2**60)), (0, 2**54 - 1, R.randrange(2**54)), (0, 11*10**9, 1)): t('j_redc', [a, b, c], [], (a + (b << 22) + (c << 44))*inv(2**44, P) % P)
for x in E(P) + [P//2 - 1]: t('j_cen', [x], [], (x if x <= P//2 else x - P) % Q)
for p in (P, Q):
    for a in E(p):
        t('j_up', [a, p], [], up(a, p)); t('j_inv', [a, p], [], inv(a, p)); t('j_csub', [a, p], [], a); t('j_csub', [a + p, p], [], a)
        for e in (0, 1, 2, p - 1, p - 2, M - 1, 2**63): t('j_pow', [a, e, p], [], pow(a, e, p))
        for b in E(p): t('j_add', [a, b, p], [], (a + b) % p); t('j_sub', [a, b, p], [], (a - b) % p); t('j_mont', [a, b, p], [], dn(a*b, p)); t('j_mul', [a, b, p], [], a*b % p)
    for n in (0, 1, 2, 127, 128, 129, 255, 256, 257, 1301):
        for w, a in itertools.product(V(p, n), V(p, n)[::2]):
            s = dn(sum(x*y for x, y in zip(w, a)), p); t('j_dot', [0, 1, p], [w, a], s)
            if n <= 128: t('j_dot1', [0, 1, p], [w, a], s)
        for a in V(p, n):
            c = R.choice(E(p)); b = V(p, n)[R.randrange(5)]
            t('j_vadd', [p], [a, b], None, [(x + y) % p for x, y in zip(a, b)]); t('j_vsub', [p], [a, b], None, [(x - y) % p for x, y in zip(a, b)]); t('j_vup', [p], [a], None, [up(x, p) for x in a])
            t('j_vscale', [c, p], [a], None, [dn(x*c, p) for x in a]); t('j_axpy', [c, p], [a, b], None, [(x + dn(y*c, p)) % p for x, y in zip(a, b)]); t('j_vmont', [p], [a, b], None, [dn(x*y, p) for x, y in zip(a, b)])
            t('j_same', [], [a, b], int(a == b)); t('j_powers', [c, p], [a], None, [up(pow(c, k, p), p) for k in range(n)]); z = [x or 1 for x in a]; t('j_binv', [p], [z, a], None, [up(inv(x, p), p) for x in z])
            t('j_binv', [p], [a, a]); e = enc(a, p); t('j_pack', [p], [bytes(len(e)), a], None, e); t('j_unpack', [p], [a, e], None, a); t('j_bytes', [n, p], [], len(e)); t('j_valid', [n, p], [e], 1)
            t('j_okp', [n, 0, P], [e], 1) if p == P else t('j_okq', [n], [e], 1); w8 = b''.join(x.to_bytes(8, 'little') for x in a)
            t('j_unpackw', [p], [bytes(8*n), e], None, w8); t('j_packw', [0, len(e), n, p], [bytes(len(e)) + w8], None, e + w8); t('j_packw', [8*n, 0, n, p], [w8 + bytes(len(e))], None, w8 + e)
            for i in {0, n - 1, n//2} if n else ():
                for v in (p, p + 1, 2**(34 if p == P else 24) - 1): x = a[:]; x[i] = v; e = enc(x, p); t('j_valid', [n, p], [e], 0); t('j_okp', [n, 0, P], [e], 0) if p == P else t('j_okq', [n], [e], 0)
            if p == P and n:
                for v in (0, 1, P//2, P//2 + 1): t('j_okp', [n, 1, P//2 + 1], [encP([1]*(n - 1) + [v])], int(0 < v <= P//2))
                if n > 1:
                    for bit in (16, 128): e = bytearray(encP(a)); e[8] |= bit; t('j_okp', [n, 0, P], [bytes(e)], 0); t('j_valid', [n, P], [bytes(e)], 0)
                if n & 1: t('j_okp', [n, 0, P], [encP(a)[:-1] + bytes([encP(a)[-1] | 4])], 0); t('j_valid', [n, P], [encP(a)[:-1] + bytes([encP(a)[-1] | 128])], 0)
                t('j_rootsq', [n], [bytes(len(encP(a))), encP(a)], None, encP([x*x % P for x in a]))
    for rows, n in ((1, 1), (3, 64), (128, 5), (129, 3), (256, 2)):
        for w in V(p, rows): a = V(p, rows*n)[R.randrange(5)]; t('j_comb', [p], [[0]*n, w, a], None, [dn(sum(w[k]*a[n*k + u] for k in range(rows)), p) for u in range(n)])
    k = 8 if p == P else 16
    for s in [bytes(2048), b'\xff'*2048, R.randbytes(2048), b''.join(((-(-j*2**512//p)) % 2**512).to_bytes(64, 'little') for j in [1, 2, p - 1, p//2]*8), b''.join((((j*2**512//p) - 0) % 2**512).to_bytes(64, 'little') for j in [1, 2, p - 1, p//2]*8)]:
        t('j_digits', [k, p], [[0]*(32*k), s], None, [(int.from_bytes(s[64*j:64*j+64], 'little')*p**i % 2**512)*p >> 512 for j in range(32) for i in range(k)])
    for b in (0, 1, 2, 255, 256, 257, 511, 512, 8191):
        key, tail = R.randbytes(64), R.randbytes(R.choice([0, 4, 67])); B = b if p == P else b >> 1; s = cs(bytes([75, B & 255, B >> 8]) + key + tail, 4096)
        v = [(int.from_bytes(s[64*j:64*j+64], 'little')*p**i % 2**512)*p >> 512 for j in range(64) for i in range(k)]; t('j_draw', [75, p, b], [[0]*512, key, tail], None, v if p == P else v[512*(b & 1):][:512])
    for xs in ([1], [1, 2], [128, 1], list(range(1, 129)), list(range(128, 0, -1)), [0] + list(range(129, 256)) + list(range(1, 129)), R.sample(range(1, 129), 64), list(range(0, 65))):
        for y in (0, xs[0], xs[-1], 128, 255, p - 1): t('j_lag', [y, p], [xs, xs], None, [up(lag(xs, k, y, p), p) for k in range(len(xs))])
        if len(xs) <= 64:
            n = len(xs); c = [0]*(n*n)
            for k in range(n):
                f = [1]
                for j in range(n):
                    if j != k: i = inv(xs[k] - xs[j], p); f = [((f[u-1] if u else 0) - (xs[j]*f[u] if u < len(f) else 0))*i % p for u in range(len(f) + 1)]
                for r in range(n): c[n*r + k] = up(f[r], p)
            t('j_coefs', [p], [c, xs], None, c)
    for m, g in ((3, 1), (3, 2), (5, 1), (128, 63), (128, 127), (128, 1), (7, 0)):
        xs = sorted(R.sample(range(1, 129), m)); n = 3
        for cf in V(p, (g + 1)*n):
            a = [sum(cf[(g + 1)*u + r]*pow(x, r, p) for r in range(g + 1)) % p for x in xs for u in range(n)]; t('j_fit', [g, n, p], [a, xs], 1)
            for i in (0, n*m - 1, n*(g + 1) - 1, min(n*(g + 1), n*m - 1)): b = a[:]; b[i] = (b[i] + R.choice([1, p - 1])) % p; t('j_fit', [g, n, p], [b, xs], int(m == g + 1))
    for g in (1, 2, 63):
        for n in (1, g, g + 1, g + 2, 64*(g + 1)):
            for v in V(p, n): y = R.choice([1, 128, 77]); c = -(-n//(g + 1)); t('j_sym', [g, y, p], [[0]*c, v], None, [sum(x*pow(y, r, p) for r, x in enumerate(v[(g + 1)*u:(g + 1)*(u + 1)])) % p for u in range(c)])
    for d in ((12, 16) if p == P else (32,)):
        for a, b in itertools.product(V(p, d), V(p, d)): r = emul(a, b, p); t('j_emul', [p], [a, a, b], None, r); t('j_emont', [p], [a, a, b], None, [dn(x, p) for x in r]); t('j_eby', [p], [a, b], None, [dn(x, p) for x in r])
        for a in V(p, d):
            for e in (0, 1, 2, 64, 2**31, 2**32 - 1): t('j_epow', [e, p], [a, a], None, [up(x, p) for x in epow(a, e, p)])
            for n, s in ((0, 8), (1, 8), (63, 8), (64, 4 if p == Q else 8), (65, 8), (130, 4 if p == Q else 8)):
                w, r, e = V(p, n)[R.randrange(5)], V(p, d)[R.randrange(5)], R.choice([0, 1, 2314528, 2**32 - 200]); cur = epow(a, e, p); x = r[:]
                for u in w: cur = emul(cur, a, p); x = [(i + j*u) % p for i, j in zip(x, cur)]
                t('j_combw', [e, s, p], [r, a, b''.join(u.to_bytes(s, 'little') for u in w)], None, x)
    for e in (0, 1, -1, 2**20*P, -2**20*P, 2**20*P - 1, 1 - 2**20*P, P, -P, Q, -Q, 2**53, -2**53): t('j_sgn', [e % M, p], [], e % p)
EPS = pow(17, (P - 1)//1944, P); OM = pow(EPS, 3, P); assert (EPS, OM) == (16190263251, 14924693152)
roots = lambda w, n: [x for k in range(n) for x in (pow(w, k, P)*2**22 % P, pow(w, k, P)*2**43 % P)]
def dft(a, w, n, c):
    pw = [pow(w, k, P) for k in range(n)]; return [sum(pw[j*k % n]*a[c*j + z] for j in range(n) if a[c*j + z]) % P for k in range(n) for z in range(c)]
T9, T6 = roots(EPS*EPS % P, 972), roots(OM, 648); U9 = [up(pow(EPS, k, P)*inv(972, P), P) for k in range(972)]
t('j_oddtab', [], [T9, U9], None, T9, U9); t('j_slottab', [], [T6], None, T6); t('j_roots', [P - 1], [[0]*6], None, roots(P - 1, 3))
x = [pow(EPS, 2*j, P) for j in range(972)] + [pow(EPS, 2*j + 1, P) for j in range(972)]; t('j_pts', [], [[3]*13312], None, x + [3]*11368)
for n, w, tb in ((972, EPS*EPS % P, T9), (648, OM, T6)):
    for c in (1, 2):
        for a in V(P, n*c)[:5 if c == 1 else 3:1 if c == 1 else 2] + [[P - 1 if k % 2 else 0 for k in range(n*c)], [1] + [0]*(n*c - 1)]:
            t('j_dft', [n, c], [a, a, tb], None, dft(a, w, n, c), None, mod=(P, 2**42))
for a in V(P, 972):
    cf = [x*inv(972, P) % P for x in dft(a, inv(EPS*EPS, P), 972, 1)]; o = dft([x*pow(EPS, k, P) % P for k, x in enumerate(cf)], EPS*EPS % P, 972, 1)
    t('j_odd', [1], [a, a, T9, U9], None, o, None); t('j_oddl', [1], [a, a, T9, U9], None, o, None, mod=(P, 2**42))
a = [R.choice([0, 1, P - 1, 2**42 - 1, R.randrange(2**42)]) for _ in range(972*2)]; t('j_turn', [2], [a, a, U9], None, [dn(a[2*(-k % 972) + z]*U9[k], P) for k in range(972) for z in range(2)]); t('j_norm', [], [a], None, [x % P for x in a])
def neg(a, b):                                              # a b* modulo X^256 + 1
    r = [0]*256
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[(i - j) % 256] += x*y if i >= j else -x*y
    return [x % P for x in r]
slot = lambda a: dft(list(a) + [0]*392, OM, 648, 1)
for a, b in zip(V(P, 256) + [[0]*255 + [1]], V(P, 256)[::-1] + [[0]*255 + [P - 1]]):
    s, u = slot(a), slot(b); t('j_slot1', [], [[7]*648, a, T6], None, s); t('j_unslots', [], [[7]*256, [s[k]*u[-k % 648] % P for k in range(648)], T6], None, neg(a, b), None)
    t('j_slots', [2], [[0]*1296, [v for p_ in zip(a, b) for v in p_] + [9]*784, T6], None, [v for p_ in zip(s, u) for v in p_], None)
    t('j_had', [1], [a], None, [sum(x*(-1)**bin(i & j).count('1') for j, x in enumerate(a)) % P for i in range(256)])
    w8_ = lambda v: b''.join(x.to_bytes(8, 'little') for x in v); s2 = [s[k]*s[-k % 648] % P for k in range(325)]; t('j_keyGam', [16], [[0]*256, bytes(16) + w8_(s2)], None, neg(a, a))
import glob; row = open((glob.glob(H + '/../../../lean/Model/Lighter/Rows87p.lean') + glob.glob(H + '/../../../../shared/*/lean/Model/Lighter/Rows87p.lean'))[0]).read(); row = row[row.index('def row87p'):]; L_ = lambda s: [int(x) for x in re.findall(r'-?\d+', s)]
CORE = [L_(x) for x in re.findall(r'\[(\d[^\[\]]*)\]⟩', row)[:2]]; FT = L_(re.search(r'F := \[([^\]]*)', row)[1]); AT = L_(re.search(r'A := \[([^\]]*)', row)[1]); assert (len(FT), len(AT), len(CORE[1])) == (36, 15, 1)
for part, h in ((0, 8), (1, 256)):
    n = h*len(CORE[part]); sg = lambda u, v: (-1)**((CORE[part][u//h] >> v//h & 1) + bin(u % h & v % h).count('1'))
    for a in V(P, 2*n): t('j_mixu', [part, 2], [a, a], None, [sum(sg(u, v)*a[2*v + z] for v in range(n)) % P for u in range(n) for z in range(2)], None)
    Hm = np.array([[sg(u, v) for v in range(n)] for u in range(n)])
    for a in V(P, 256*n)[::3]: t('j_mixu', [part, 256], [a, a], None, [int(x) for x in (Hm @ np.array(a).reshape(n, 256) % P).reshape(-1)], None)
par = bytes(bin(b).count('1') & 1 for b in range(256)); t('j_ppar', [], [bytes(256)], None, par)
for n in (3, 4, 6, 7, 8):
    for m in V(P, 1 << n):
        for j in {0, 1, (1 << n) - 1, R.randrange(1 << n)}: t('j_pcell', [j], [m, par], sum((-1)**bin(b ^ j).count('1')*m[b] for b in range(1 << n) if b & j == j) % P)
cutb = lambda l, sh, b: sum(x % 2**sh for x in l if x >> sh == b); baseb = lambda l, sh, b: sum(x >> sh > b for x in l)
for o, l, sh, nb, w, flip in ((0, FT, 42, 256, 6, 0), (256, FT, 42, 256, 6, 255), (512, AT, 46, 16, 3, 0)):
    for h in V(P, nb):
        for k in range(7 if w == 6 else 16): t('j_pscat', [o, w*k], [[1]*(1 << w), h], None, [sum(h[b] for b in range(nb) if cutb(l, sh, b ^ flip) >> w*k & (1 << w) - 1 == v) % P for v in range(1 << w)])
        t('j_pwsum', [o], [h], sum(h[b]*baseb(l, sh, b ^ flip) for b in range(nb)) % P)
        if nb == 256: t('j_pwsum', [528 + o], [h], sum(h[b] for b in range(nb) if (b ^ flip) << 42 < FT[0]) % P)
for n in (1, 23, 34):
    for b in V(P, n) + [[1]*n]: t('j_num', [], [b], sum(x << k for k, x in enumerate(b)) % P)
for bd in (0, 1, P - 1, P, P + 1, 2**34 - 1, 58702, 219442996, R.randrange(P)):
    for r in {0, 1, 2**34 - 1, bd, max(bd - 1, 0), min(bd + 1, 2**34 - 1), bd ^ 1 << 33, R.randrange(2**34)}:
        b = [r >> k & 1 for k in range(34)]; dg = lambda x, i: x >> 2*i & 3; lt = [int(dg(r, i) < dg(bd, i)) for i in range(16, -1, -1)] + [0]*7; eq = [int(dg(r, i) == dg(bd, i)) for i in range(16, -1, -1)] + [0]*7
        t('j_seginit', [bd], [[0]*24, [0]*24, b, [b[2*i]*b[2*i + 1] for i in range(17)]], None, lt, eq)
for n in range(73): t('j_keyCap', [n], [], [58701, *[219442995]*70, 3822, 1434000][n])
for g, n, v, top in ((3840, 6500, 0, 2), (73, 92, 1, 1), (1, 1, 0, 2)):
    for c in (g - 1, g, n, 0):
        z = [R.choice([1, 2]) if top == 2 else 0 for _ in range(n)]
        for i in R.sample(range(n), c): z[i] = v
        y = [i for i in range(n) if z[i] == v][:g]; t('j_keyPick', [v, top], [[9]*g, z], int(c >= g), y + [9]*(g - len(y)))
        if c == n: [t('j_keyPick', [v, top], [[9]*g, z[:-1] + [x]], 0) for x in (top + 1, P - 1)]
b = bytes(range(256))*15
for p in (P, Q): t('j_weights', [p], [[0]*3840, b], None, [up((x % 16 - 8) % p, p) for x in b])
TAIL = num.TAIL[1:] if len(num.TAIL) == 156 and num.TAIL[1] == 164999023481687556270983098898619259518//1 else num.TAIL[1:]
G = lambda x: sum(u > x >> 1 for u in TL)*(-1 if x & 1 else 1)
TL = [sum(num.MLIST[k:]) for k in range(1, 156)]; X = [0, 1, 2**128 - 1, 2**128 - 2] + [2*(u + d) + s for u in TL for d in (-1, 0, 1) for s in (0, 1) if 2*(u + d) + s < 2**128] + [2**64*k + s for k in (1, 2**63, 2**63 - 1) for s in (0, 1, M - 1)]
for x in X: h = x >> 1; t('j_mag', [h % 2**63, h >> 63 & 2**63 - 1, h >> 126], [], abs(G(x)))
for i in range(0, len(X), 256):
    b = (X[i:] + X)[:256]
    for w in (1, 9437184, 141910183877041, 6666757908520326): t('j_gauss', [w], [[M - 5]*256, b''.join(x.to_bytes(16, 'little') for x in b)], None, [(w*G(x) - 5) % M for x in b])
rd = lambda x, e, lam: (2*(Q*(lam*x % P) + e) + P)//(2*P) % Q
for lam in (486, 81):
    xs, es = [], []
    for x in E(P) + [(((2*k + 1)*P//(2*Q) + d)*inv(lam, P)) % P for k in (0, 1, Q//2, Q - 1) for d in (-1, 0, 1)]:
        r = -Q*(lam*x % P) % P
        for e in (0, 1, -1, 2**20*P, -2**20*P, r + P//2, r + P//2 + 1, r - P//2, r - P//2 - 1, r + P//2 + (2**20 - 2)*P, r - P//2 - 1 - (2**20 - 2)*P): xs.append(x); es.append(e)
    t('j_round', [lam], [xs, [e % M for e in es]], None, [rd(x, e, lam) for x, e in zip(xs, es)])
for sd in V(P, 12): t('j_rho', [], [bytes(32), sd], None, (sum(x*P**i for i, x in enumerate(sd)) % 2**256).to_bytes(32, 'little'))
for v in V(Q, 2048) + [[R.choice([4095, 4096, 4097, 8192 + 4096, Q - 4097, Q - 4096]) for _ in range(2048)]]:
    u = [(x + 4095) >> 13 for x in v]; t('j_pkof', [], [bytes(2592), bytes(range(32)), enc(v, Q)], None, bytes(range(32)) + sum(x << 10*i for i, x in enumerate(u)).to_bytes(2560, 'little'))
LO, HI = 2149932420, 7385635176
for j in (0, 1, 15, 16, 17, 54, 55, 56, 60, 66, 67, 105, 106, 120, 121):
    a, b = j << 27, min((j + 1) << 27, P)
    for v in {(c + d) % P for c in (0, a, b, a + HI, b - 1 + LO, a + LO, b + HI, P - 1) for d in (-2, -1, 0, 1, 2)}: t('j_admits', [v, j], [], int(LO <= (v - b + 1) % P <= (v - a) % P < HI))
aut = lambda c: [sum(c[i]*(c[i - j] if i >= j else -c[i - j]) for i in range(256) if c[i]) for j in range(128)]; by = lambda c: bytes(x % 256 for x in c)
flt = lambda c: int(sum(x != 0 for x in c) == 60 and sum(x*x for x in aut(c)[1:]) <= 2200)
def twin(a, b): y = aut([u + v for u, v in zip(a, b)]); z = 8514670 - 58701*y[0]; return int(z >= 0 and 4*219442995*sum(x*x for x in y[1:]) <= z*z)
CH, near = [], collections.Counter()
for kind in range(400):
    c = [0]*256
    for n, i in enumerate(range(60) if kind == 0 else range(196, 256) if kind == 1 else range(0, 240, 4) if kind == 2 else R.sample(range(256), R.choice([0, 1, 59, 61] + [60]*12))): c[i] = 1 if kind < 3 else R.choice([1, -1])
    cc = aut(c); s = sum(x*x for x in cc[1:]); CH.append(c)
    if kind < 40 or 2190 <= s <= 2210: t('j_auto', [1], [[0]*128, by(c)], None, [256 + x for x in cc]); t('j_filter', [], [by(c)], flt(c)); near[s] += 1
import numpy as np_; g_ = np_.random.default_rng(7); want = {2199, 2200, 2201}
for _ in range(200000):
    if not want: break
    c = np_.zeros(256, int); c[g_.choice(256, 60, replace=False)] = g_.choice([1, -1], 60); f_ = np_.correlate(c, c, 'full')[255:]; s = int(((f_[1:128] - f_[255:128:-1])**2).sum())
    if s in want: want.discard(s); c = [int(x) for x in c]; t('j_filter', [], [by(c)], int(s <= 2200)); near[s] += 1; assert flt(c) == (s <= 2200)
print('filter sums near the cap', sorted(s for s in near if 2190 <= s <= 2210))
for a, b in ((25, 25), (35, 15), (35, 16), (0, 0), (1024, 1024)): cc = [305] + [1024]*127; cc[1], cc[127] = 1024 + a, 1024 - b; t('j_sumsq', [1024], [cc], a*a + b*b)
G_ = [c for c in CH if flt(c)]; yes = 0
for k in range(300):
    a = G_[k % len(G_)]; b = a if k == 0 else [-x for x in a] if k == 1 else CH[0] if k == 2 else R.choice(G_); r = twin(a, b); yes += r; t('j_twin', [], [by(a), by(b)], r)
    if k < 12: d = [u + v for u, v in zip(a, b)]; t('j_auto', [4], [[0]*128, by(d)], None, [1024 + x for x in aut(d)])
print('pairs that pass', yes, 'of 300')
for k in range(20):
    n = R.choice([0, 1, 5, 31]); seen = [R.choice(G_) for _ in range(n)]; x = R.choice(G_); t('j_mate', [n], [b''.join(map(by, seen)).ljust(8192, b'\1'), by(x)], next((u for u in range(n) if twin(seen[u], x)), n))
for i, j, o in ((0, 0, 0), (0, 31, 0), (30, 31, 0), (0, 1, 0), (4, 9, 1023), (4, 9, 1)):
    p = [R.randbytes(1024) for _ in range(32)]; p[j] = p[i] if not o else p[i][:o] + bytes([p[i][o] ^ 1]) + p[i][o + 1:]; t('j_distinct', [], [b''.join(p)], int(i == j or o > 0))
for s in ([0]*8192, [2**32 - 1]*8192, [5]*8191 + [4], [2**32 - 1]*8191 + [2**32 - 2], [R.randrange(9) + 1 for _ in range(8192)]): t('j_least', [], [s], s.index(min(s)))
for a, b, c, d in itertools.product((0, 1), (0, 5, 255, 256), (0, 1), (0, 1)): t('j_verdict', [a, b, c, d], [], 0 if not a else c if b == 256 else (2 + b)*d)
for T_, F_, n, b in itertools.product((0, 1, 2, 3, 4, 64, 128, 129, 130, 255), (0, 1, 65, 128, 129, 130, 191, 192, 193, 194, 254, 255), (0, 2, 3, 4, 5, 126, 127, 128, 129, 255), (0, 1, 2, 3, 4, 5, 64, 127, 128, 129)):
    f = F_ - 192; ok = 1 <= f < T_ <= n <= 128 and 2*f < n and f < b <= max(T_, 2*f + 1); t('j_comok', [0], [bytes(8) + bytes([T_, F_, n, b])], int(ok))
    if ok: t('j_quorum', [0], [bytes(8) + bytes([T_, F_, n, b])], max(T_, 2*f + 1))
import moulin; from moulin import mldsa, np; import stock
exec(open(H + '/online.py').read())
g = np.random.default_rng(3); signed = 0
for n in range(12):                                         # Assemble on a key of one party; z at the bound in some runs
    rho = R.randbytes(32); s = g.integers(-2, 3, 3840); tt = moulin.abar(rho, s) % Q; pk = rho + mldsa.pack(10, (tt + 4095) >> 13); m = b'\0\0%d' % n; mu = moulin.H(moulin.H(pk) + m)
    y = np.concatenate([g.integers(-2**18, 2**18, 1792), g.integers(-2**12, 2**12, 2048)]); y[700] = (2**19 - 200, 0, 2**19 - 60)[n % 3]; wb = mldsa.rd14(moulin.abar(rho, y) % Q); pick = moulin._pick(rho, mu, wb.astype(np.uint16).tobytes())
    if not pick: continue
    pick = pick[n % 2]
    z = (y[:1792] + mldsa.mul_c(pick[3], s[:1792])) % Q; inp = pk + (pick[0] + 8192*(n % 2)).to_bytes(2, 'little') + (wb + 16384*(n % 4)).astype('<u2').tobytes() + enc([int(x) + Q*(n % 2) for x in z], Q); N['j_asm'] += 1
    o = [d.call('j_asm', (b'', b''), (inp, m, b''), b'') for d in D]; sig = o[0][0][1][0]; ok = np.abs(moulin.cen(z + mldsa.offset(pick[0]), Q)).max() < 2**19 - 120
    if any(x != o[0] for x in o) or sig and not (ok and stock.pyca(pk, m, sig)): bad += 1; print('BAD asm', n)
    signed += bool(sig)
print('asm signed', signed)
print(sum(v for k, v in N.items() if k[:6] != 'absent'), 'calls on', len([k for k in N if k[:6] != 'absent']), 'procedures,', len(D), 'builds,', bad, 'bad;', [k for k in N if k[:6] == 'absent']); [d.close() for d in D]; sys.exit(bad > 0)
