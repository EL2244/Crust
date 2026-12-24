#!/usr/bin/env python3
"""Pingo with helpers ahead: a second program, written from specs/glaze-helped-ahead.md and the sections of
specs/pingo.md that it names.

Run: python3 glaze_helped_ahead.py VECTORS   forms each line from the inputs in the file, in both forms, and exits 0 if
all agree. It also tests (D3) and (D9), that z' is the coin, and that the parts of Answer sum to the keys of the locks.
Then it runs controls that must change a line. The row, shells and radii are read from the tables of the texts. Hashes
and the head come from glaze_helped.py, and pair and SampleInBall from glaze_centred.py. Left out are the key, the engine
for the coins, tr, ct, all that a prover draws or forms (the proofs are inputs), the responses and Combine of the base.
"""
import re, sys
from functools import cache, reduce
from itertools import combinations
from math import isqrt, prod
import mpmath as mp
import numpy as np
from glaze_centred import adjoint, ball, pair, quot
from glaze_helped import H, HERE, cells, group, head, le, numbers, row, short, stream

P, S, A, N, M, K, BLOCK = 2**255 - 19, [0, 1, 2, 3, 4], [1, 2, 3], 2, 2, 2, 3  # sets and counts, from the head of the file
num = lambda b: int.from_bytes(b, 'little')
cat = lambda *parts: np.concatenate([np.array(list(p), dtype=object) for p in parts])
cut = lambda b, n: [b[i:i + n] for i in range(0, len(b), n)]
wire = lambda *parts: b''.join(le(int(v), 32) for v in cat(*parts))
fe = lambda s: num(s.read(32)) % 2**255 % P

# ---- base, section 3: numbers of the row, shells and entries
ROW = row('ramp', 5, 3); F, T = ROW.f, ROW.T
BT, *_, EXTRA = (numbers(c)[0] for c in cells('**Table 1.**', '**Table 2.**')[0][9:])
mp.mp.prec = 300; DELTA = mp.log(2) / 256
HALF, THETA = int(mp.nint(2**26 * BT**2 * mp.log(2))), int(mp.floor(2**63 * (1 + mp.mpf(226 * BT) / 10**4 / 2**14 + 1 / (10**5 * DELTA))))
BASE = open(HERE + '/../pingo.md').read().split('\n')
power = lambda c: prod(int(a or 2**int(b)) for a, b in re.findall(r'(\d+)(?![\d^}])|2\^\{?(\d+)', c.replace(',', '')))
TAIL, HIGH = (cat(power(c) for l in BASE if l.startswith(f'| $`{name}_l`$ |') for c in l.split('|')[2:-1]) for name in ('Mp', 'H'))
SIZES = [9] * 257 + [31] + [0] * 16 + [15, 19, 57, 63] + [0] * 14 + [9] * 3 + [31] + [16] * 3 + [15] * 3 + [11] * 6 + [63, 32, 33]
CENTRE = cat({257: 2**31, 274: 2**16, 275: 2**19, 291: 1}.get(e, 0) for e in range(311))
def take(x, widths):
    for w in widths: yield x % 2**w; x >>= w
def masked(data, sizes): return cat(v - 2**(m + EXTRA - 1) for v, m in zip(take(num(data), [m + EXTRA for m in sizes]), sizes))
def pieces(s, sizes, fields):  # base, section 5
    widths = [w for m in sizes for w in (32, m + 43, m + 43)]
    x = list(take(num(s.read(-(-sum(widths) // 64) * 8)), widths))
    return cat((2**(m + 43) * (x[3 * t].bit_count() - 17) + x[3 * t + 1] + x[3 * t + 2] + 1 for t, m in enumerate(sizes)), (fe(s) for _ in range(fields)))

# ---- section 2: the second field, and weights in both fields
@cache
def kmul(a, b): return b and (a if b & 1 else 0) ^ kmul(a << 1 ^ (0x11b if a & 0x80 else 0), b >> 1)
class L:
    def __init__(s, x): s.x = x
    def __int__(s): return s.x
    def __add__(s, o): return L(s.x ^ int(o))
    __radd__ = __sub__ = __rsub__ = __add__
    def __mod__(s, _=None): return s
    __neg__ = __mod__
    def __mul__(s, o):
        t, (x, y) = [0] * 63, ([sum((v >> 32 * c + a & 1) << c for c in range(8)) for a in range(32)] for v in (s.x, o.x))
        for a, u in enumerate(x):
            for b, v in enumerate(y): t[a + b] ^= kmul(u, v)
        for a in range(62, 31, -1): t[a - 29] ^= t[a]; t[a - 31] ^= kmul(2, t[a]); t[a - 32] ^= kmul(4, t[a])
        return L(sum((t[a] >> c & 1) << 32 * c + a for a in range(32) for c in range(8)))
def weight(f, points, at, under):  # the product over the points u of (u - at) / (u - under)
    if f == 'p': return prod((u - at) * pow(u - under, -1, P) for u in points) % P
    x = reduce(kmul, (kmul(u ^ at, next(v for v in range(256) if kmul(v, u ^ under) == 1)) for u in points), 1)
    return L(sum((x >> c & 1) << 32 * c for c in range(8)))
lagrange = lambda f, n, j: weight(f, [l + 1 for l in range(n) if l != j], 0, j + 1)
read = lambda f, s, n: cat(fe(s) if f == 'p' else L(num(s.read(32))) for _ in range(n))
bits = lambda words: L(sum(x % 2**13 << 13 * p for p, x in enumerate(words)))
def basis(n):  # row i lists the coefficients of the polynomial with the value 1 at i and 0 at the other points below n
    line = lambda i, j: cat([-j, 1]) * pow(i - j, -1, P)
    return np.array([reduce(lambda a, b: np.convolve(a, b) % P, (line(i, j) for j in range(n) if j != i)) for i in range(n)])
ELL, ELG = basis(16), basis(31); SENT = np.array([*(ELG[:15] - ELG[15]), *ELG[16:]])

# ---- base, sections 7 and 8: Twist, Matrix, the claim and Point
@cache
def twist(tr, name):
    four = [stream('twist', tr[:32] + le(c, 8) + tr[32:] + name) for c in range(4)]
    words = (num(s.read(8)) for _ in iter(int, 1) for s in four); D = type('D', (), {'u64': lambda: next(words)})
    shift, _, w, O, total = D.u64() % 2**32, D.u64(), [], np.zeros((257, 257), dtype=object), 0
    for t, m in enumerate(range(257, 0, -1)):
        while True:
            x = [g + 2**19 >> 20 for _ in range((m + 1) // 2) for g in pair(D)][:m]; n = sum(v * v for v in x)
            if 4 * n >= m << 56: break
        sign = 1 if x[0] >= 0 else -1; x[0] += sign * ((isqrt(4 * n) + 1) // 2); total += n
        w.append(cat(x) + 4 >> 3); O[t, t] = -sign << 40
    for t in range(256, -1, -1): O[t:, t:] -= np.outer(w[t], cat(quot(v << 21, w[t] @ w[t]) for v in w[t] @ O[t:, t:])) + 2**19 >> 20
    assert total < 37600 << 56, '(D9): the rotation is void'
    return shift, O + 2**15 >> 16
def claim(x, kappa, sums, star, c, shift, O, o, chi, g):
    times = lambda v, c: sum(c[t] * cat(-v[256 - t:], v[:256 - t]) for t in range(256) if c[t])
    (g1, g3, g4, g5, g6, g7, g8, g9), a, (radius, pad, psi, eta) = g[:8], x[:257], x[274:278]
    kc = times(cat(kappa, [0], -kappa[:0:-1]), c); f = times(kc, adjoint(c))[:128] * cat([1], [2] * 127)
    e, beta, r = cat([1 - sum(x[259:274])], x[259:274]), sums - 2 * x[278:291], x[257] + shift - 2**32 * x[258]
    n = o + sum(2**l * (1 - b if chi >> l & 1 else b) for l, b in enumerate(beta)) - 2**13 * x[291]
    roots, signs = cat(x[292:308], [eta], x[308:310]), np.repeat(cat([g1, -g3, -g4, g5, -g6, g9]), [3, 4, 3, 3, 3, 3])
    X = cat(a, kappa, [pad], roots, e, beta, [r, radius, star])
    Y = cat(4 * g1 * a + g7 * (cat(kc, [pad]) @ O), 4 * (g5 + g6) * cat(f, [pad]), signs * roots, g[8:24] * e, g[24:] * beta,
            [4 * g3 * (e @ (TAIL - 1) - r), 4 * g4 * (e @ HIGH - radius) + g8 * psi, 0])
    Z = (g1 * (4 * 8200**2 + 1) - g3 - g4 + g5 * (4 * BT**2 + 1) + g6 * (4 * BT**2 - 8 * pad - 1) + g7 * psi
         + g8 * (eta - 2**63 * n - HALF) + g9 * (THETA**2 - x[310]) + g[8:24] @ e + g[24:] @ beta)
    return cat(X, Y, [Z]) % P
def check(X, Y, Z, h, sent, masks, one):
    for l in range(len(sent) // 2):
        d = H('fold', bytes([l + 1]), h, wire([sent[2 * l]]), wire([sent[2 * l + 1]])); h, s, n = d.read(64), fe(d), len(X) // 2
        G0, G2 = one * sent[2 * l] + masks[2 * l], one * sent[2 * l + 1] + masks[2 * l + 1]
        Z = (((s - 1) * (s - 2) * G0 + s * (s - 1) * G2) * pow(2, -1, P) - s * (s - 2) * (Z - G0)) % P
        X, Y = ((V[:n] + s * (V[n:] - V[:n])) % P for V in (X, Y))
    return fe(H('fold', b'\x0a', h, wire(sent[-1:]))) * (X[0] - one * sent[-1]) + sent[-1] * Y[0] - Z

# ---- sections 4 to 7: one pool, one block
def lines(form, given, plant=None):
    get = lambda name: [bytes.fromhex(v) for v in given[f'{name}, {form}'].split()]
    coin, places, signers, helpers = form == 'coin', S if plant == 'places' else A + [i for i in S if i not in A], range(F + 1), range(F + 1, T)
    who = [le(i, 2) for i in places]
    def under(label, G, x): G = group(places[p] for p in G); return stream(label, bytes.fromhex(given[f'seed {num(G)}']) + G + x)
    def point(f, j, label, x, make, known=None):
        sets = [U for U in combinations(range(T), F) if j not in U and known not in U]
        return sum(make(under(label, set(range(T)) - set(U), x), U) * weight(f, [u + 1 for u in U], j + 1, 0) for U in sets) % P
    common = cache(lambda f, j, label, x, n=1: point(f, j, label, x, lambda s, U: read(f, s, n)))
    pads = lambda f, j, over, label, x, n=1: sum(d if l > j else -d for l in over if l != j for d in [read(f, under(label, {j, l}, x), n)])
    request = b''.join(le(i, 2) for i in S + A) + bytes([1 + coin]) + b''.join(le(x, 2) for x in (N, M, K))
    pid = H('pool', bytes.fromhex(given['kid']), request, *get('list')).read(64)
    roots, (tr,), (ct,), (call,), proofs = map(get, ('messages of Roots', 'tr', 'ct', 'call', 'proofs'))
    lst = H('helped-list', pid, H('list', pid, *roots).read(64)).read(64)
    tag = lambda j, l: under('helped-echo', {j, l}, pid + who[j] + who[l] + tr).read(32)
    named = lambda f, j, label, s=None, n=1: common(f, j, f'helped-{label}-{f}', pid + (b'' if s is None else le(s, 2)), n)
    z = lambda j, s: common('p', j, 'helped-first-coin', pid + le(s, 2))[0]
    out = {'request of Name': request.hex(), 'pid': pid.hex(), 'lst': lst.hex(),
           'points of the toss': [wire(common('p', j, 'toss', lst)) for j in range(T)],
           'tags toward each signer': [b''.join(tag(j, l) for j in range(T) if j != l) for l in signers]}

    mu = [[[named('p', j, 'blind')[0]] for s in range(N)] for j in range(T)]  # section 5
    if coin:
        g, sent = pid, b''
        for r in range(1, 32):
            if r < 31: forms = [cat(mu[j][s][-1] * z(j, s) for s in range(N)) for j in range(T)]
            else: w = read('p', chain, 29 * N); forms = [cat([w @ cat(x[1] * x[u - 1] - x[0] * x[u] for x in mu[j] for u in range(2, 31))]) for j in range(T)]
            mask = [common('p', j, 'helped-power-mask', pid + le(r, 2), len(forms[j])) for j in range(T)]
            each = [(lagrange('p', T, j) * (forms[j] - mask[j]) + pads('p', j, range(T), 'helped-power-pad', le(r, 2) + g, len(forms[j]))) % P for j in range(T)]
            e = sum(each) % P; chain = H('helped-power-chain', le(r, 2), g, wire(e)); g = chain.read(64); sent += wire(*each)
            for j in range(T if r < 31 else 0):
                for s in range(N): mu[j][s].append((e[s] + mask[j][s]) % P)
        y = [(lagrange('p', T, j) * common('p', j, 'helped-power-blind', g, T) * (e + mask[j])
              + cat(*(pads('p', j, range(T), 'helped-power-verdict', g + le(v, 2)) for v in range(T)))) % P for j in range(T)]
        assert plant or not (sum(y) % P).any(), '(D3)'
        out['messages for the powers by round and place'] = short(sent + wire(*(np.delete(y[j], j) for j in range(T))))

    def words(s, U, count): return [bits(num(s.read(2)) * (p not in U) for p in signers) for _ in range(count)]
    def prover(j, p, s):  # the places of a prover, at the holder j
        name, lam = pid + le(s, 2) + who[p], mu[j][s][0]
        masks = cat(point('p', j, 'early', name, lambda d, U: pieces(d, SIZES[:258], 0), p),
                    point('p', j, 'late', name, lambda d, U: pieces(d, SIZES[258:], 41 if coin else 19), p))
        sums = point('p', j, 'helped-series', pid + le(s, 2), lambda d, U: cat(take(num(d.read(2 * p + 2)[-2:]), [1] * 13)), p)
        if not coin: return lam * cat(masks, sums)
        rows = cat(masks[:257], [0] * 15).reshape(17, 16) @ (ELL @ cat(mu[j][s][:16]))
        return cat(rows, lam * masks[257:311], [SENT @ cat(mu[j][s]) @ masks[311:341]], lam * masks[341:], lam * sums)
    @cache
    def terms(j, kind, n, f):  # Table 4
        lam = named(f, j, 'blind')[0]
        kappa = lambda p: point('p', j, 'kappa', pid + le(0, 2) + who[p], lambda d, U: pieces(d, [14] * 128, 0), p)
        Y = lambda label, count: point('l', j, label, pid + le(n, 2), lambda d, U: cat(words(d, U, count))) * lam
        lock = lambda: named(f, j, 'factor', n, F + 1) * named(f, j, 'screen', n)[0]
        x = {'0p': lambda: lam * cat([1], *map(kappa, signers)), '0l': lambda: cat([lam]), '2p': lambda: cat([]), '2l': lambda: Y('bit', K),
             '1p': lambda: cat(*(prover(j, p, n) for p in signers), lock()), '1l': lambda: cat(Y('helped-series', 1), lock())}[f'{kind}{f}']()
        return x * lagrange(f, T, j) % P
    def hand(j, l, kind, n, f):
        name = pid + who[j] + who[l] + (b'' if plant == 'kind' else bytes([kind])) + le(n, 2)
        return read(f, under('helped-hand-' + f, {j, l}, name), len(terms(j, kind, n, f)))
    deposit = lambda j, *at: (terms(j, *at) + sum(hand(j, l, *at) for l in signers)) % P
    @cache
    def values(l, *at):  # of a signer, or of the coordinator at l = None
        return (sum(deposit(j, *at) for j in helpers) if l is None else terms(l, *at) - sum(hand(j, l, *at) for j in helpers)) % P
    order = [(kind, n, f) for kind, count in enumerate((1, N, N * M)) for n in range(count) for f in 'pl']
    out['messages of Echo of the helpers'] = short(b''.join(b''.join(tag(j, l) for l in signers) + wire(*(deposit(j, *at) for at in order)) for j in helpers))

    b, s, k, ctilde, scores = le(BLOCK, 2), BLOCK // M, num(call[:2]), call[2:50], cut(call[50:], 2)
    assert get('request of Reveal to its cells')[0][:2] == b and get('request of Prove')[0] == b + call[:2] + call[50:]
    depth = (M * K - 1).bit_length(); start = 32 + 64 * depth; end = start + -(-(sum(SIZES) + 311 * EXTRA) // 8)
    chi = [proof[end:end + 2] for proof in proofs]
    if coin:
        first = H('helped-first', ct, call, *proofs).read(64)
        parts = [(lagrange('p', F + 1, i) * z(i, s) + pads('p', i, signers, 'helped-pad-p', first + b'\2')) % P for i in signers]
        zz = sum(parts)[0] % P; at = cat(pow(zz, u, P) for u in range(31)); out['parts of the coin'] = list(map(wire, parts))
        assert plant or zz == sum(lagrange('p', T, j) * z(j, s) for j in range(T)) % P
        view = H('helped-second', first, wire([zz]), *get('second parts'))
    else: view = H('view', ct, call, *proofs)
    vw, weights = view.read(64), read('p', view, F + 2)
    @cache
    def public(p):
        v = masked(proofs[p][start:end], SIZES); signed = [le(x, 16) for x in v]
        node, spot = H('leaf', pid + b + who[p], call[:2], proofs[p][:32], b''.join(signed[:258])).read(64), 2**depth + BLOCK % M * K + k
        for other in cut(proofs[p][32:start], 64):
            node = H('node', pid + le(s, 2) + who[p], le(spot // 2, 4), *((other, node) if spot % 2 else (node, other))).read(64); spot //= 2
        assert plant or node == cut(roots[p][16 * (14 + EXTRA):], 64)[s], '(D9): the path gives the root'
        name = pid + b + who[p] + ct + call[:50] + le(s, 2) + (b'' if plant == 'chi' else chi[p])
        d = H('fold', b'\0', name, scores[p], b''.join(signed)); h = d.read(64)
        return v, h, (ball(ctilde, 49), *twist(tr, b + call[:2] + who[p]), num(scores[p]), num(chi[p]), read('p', d, 37))
    def apply(l, p):  # section 6
        (v, h, pub), pool, n = public(p), values(l, 0, 0, 'p'), 96 if coin else 343
        one, u, sent = pool[0], values(l, 1, s, 'p')[n * p:n * p + n], cat(map(num, cut(proofs[p][end + 2:], 32)))
        x = one * (v + CENTRE) - (cat([0] * 257, u[17:71]) if coin else u[:311])
        kappa = one * masked(roots[p], [14] * 128) - pool[1 + 128 * p:129 + 128 * p]
        XYZ = claim(x, kappa, u[-13:], u[-14], *pub) + (one - 1) * claim(0 * x, 0 * kappa, 0 * u[-13:], 0, *pub)
        X, Y, Z = XYZ[:437], XYZ[437:-1], XYZ[-1]
        if not coin: return check(cat(X, [0] * 75), cat(Y, [0] * 75), Z, h, sent, u[311:329], one)
        X, Y = (cat(cat(V[:257], [0] * 15, V[257:436], [0] * 13).reshape(29, 16) @ (ELL @ at[:16]), V[436:], [0, 0]) for V in (X, Y))
        X[:17] -= u[:17]; Y[:17] -= 4 * pub[-1][0] * u[:17]
        h = H('fold', b'\x0b', first, wire([zz]), who[p]).read(64)
        Z = one * (SENT @ at @ sent) + u[71] + ELG[15] @ at * Z
        return check(X, Y, Z, h, cat(map(num, cut(get('second parts')[p], 32))), u[72:82], one)
    def opened(l, f):  # lines 11 to 13, or the part of the coordinator in Sums at l = None
        if f == 'p': y = sum(weights[p] * apply(l, p) for p in signers)
        else: y = values(l, 2, BLOCK, f)[k] + values(l, 1, s, f)[0] + bits(map(num, chi)) * values(l, 0, 0, f)[0]
        if l is None: return cat([y])
        if coin and f == 'p': y += weights[-1] * lagrange(f, F + 1, l) * (mu[l][s][1] - zz * mu[l][s][0])
        return (cat([y]) - named(f, l, 'screen', s) * lagrange(f, F + 1, l) + pads(f, l, signers, 'helped-pad-' + f, vw + b'\0')) % P
    y = {f: [opened(l, f) for l in signers] for f in 'pl'}; e = {f: (sum(y[f]) + opened(None, f)) % P for f in 'pl'}
    last, part = H('helped-sums', vw, wire(e['p']), wire(e['l'])).read(64), {}
    for f in 'pl':  # line 14, and the first line of Combine
        keys = cat(*(read(f, under('helped-key-' + f, {l}, last), 1) for l in signers))
        part[f] = [(named(f, l, 'factor', s, F + 1) * e[f][0] * lagrange(f, F + 1, l) + values(l, 1, s, f)[-F - 1:] + cat(keys[l] if i == l else 0 for i in signers)
                    + pads(f, l, signers, 'helped-pad-' + f, last + bytes([plant != 'byte']), F + 1)) % P for l in signers]
        assert plant or wire((sum(part[f]) + values(None, 1, s, f)[-F - 1:]) % P) == wire(keys), 'the sums are the keys'
    out |= {'messages of Open': [wire(y['p'][l], y['l'][l]) for l in signers], 'request of Answer': (b + wire(e['p'], e['l'])).hex(),
            'parts of Answer': [wire(part['p'][l], part['l'][l]) for l in signers]}
    return {name if 'powers' in name else f'{name}, {form}': v if isinstance(v, str) else ' '.join(x.hex() for x in v) for name, v in out.items()}

def main():
    given, kept = {}, {}
    for line in open(sys.argv[1]):
        if not line.startswith('#'):
            name, value = line.strip().split(' = ')
            into, name = given if name.startswith('input ') else kept, name.removeprefix('input ')
            if name in into: sys.exit('FAIL a name stands twice in the file')
            into[name] = value
    made = {'head of the description': (b'\5\3' + head(ROW, 0, [])[2:]).hex()} | lines('plain', given) | lines('coin', given)
    differ = [name for name in sorted(made.keys() | kept.keys()) if made.get(name) != kept.get(name)]
    print('differs at ' + '; '.join(differ) if differ else f'agrees on {len(made)} lines'); bad = bool(differ)
    for plant, form, name in (('places', 'coin', 'points of the toss'), ('kind', 'coin', 'messages of Echo of the helpers'),
                              ('chi', 'plain', 'messages of Open'), ('byte', 'plain', 'parts of Answer')):
        seen = lines(form, given, plant)[f'{name}, {form}'] != kept[f'{name}, {form}']
        print('control', plant, 'seen' if seen else 'NOT seen'); bad += not seen
    sys.exit(bool(bad) or not kept)

if __name__ == '__main__': main()
