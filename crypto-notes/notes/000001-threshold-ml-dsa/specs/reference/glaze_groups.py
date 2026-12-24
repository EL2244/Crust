#!/usr/bin/env python3
"""Keys on small groups for joined Glaze: a second program, written from specs/glaze-groups.md.

Run: python3 glaze_groups.py VECTORS   forms each line from the text, tests some sentences of the text, and runs controls
that must fail. It exits 0 if all lines agree and all controls fail. Rows and classes are read from Tables 1 and 2.
Hashes, records and KeyCheck come from glaze_joined.py, and Sample from code/rime/reference. The check of a deal on all
sets is left out: only the rests that are formed here meet it. The tests that Keys runs a second time are left out too.
"""
import hashlib, os, re, sys
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, comb, gcd, lcm, prod
from types import SimpleNamespace
import numpy as np
import glaze_joined as J
from glaze_joined import PP, Refused, cut, get, le, need, num, put, q

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.append(HERE + '/../../code/rime/reference')
from core import ladder, sample_from, weights
H = lambda x, *parts: J.Raw('glaze-groups/' + x, b''.join(map(J.string, parts)))
mask = lambda Z: sum(1 << i for i in Z)
name = lambda Z: le(mask(Z), 8)
members = lambda S: tuple(i for i in range(32) if S >> i & 1)
L, K, TOSSED = 7, 8, (4, 192)

# ---- section 2: rows and classes
TEXT = open(HERE + '/../glaze-groups.md').read(); ROWS, CLASSES = {}, {}
numbers = lambda cell: [Fraction(v.replace(',', '')) for v in re.findall(r'\d[\d,]*(?:\.\d+)?', cell.replace(', ', ' '))]
for cells in ([numbers(c) for c in l.split('|')[1:-1]] for l in TEXT.split('**Table 2.**')[0].split('\n') if re.match(r'\| \d', l)):
    if len(cells) == 4: CLASSES[tuple(map(int, cells[0]))] = cells[1], *([int(v) for v in c] for c in cells[2:])
    else: n, w1, w2, T, N, size, h, *more, bar, v = map(int, sum(cells, [])); ROWS[n] = h, v; J.TABLE[n] = [n, 87, w1, w2, T, N, size, *more, 128, bar]
@cache
def row(n, *form): r = J.Row(n); r.h, r.v = ROWS[n]; r.record += b''.join(le(x, 8) for x in (r.h, r.v, *form)); return r
def windows(Z, h):
    z, d = len(Z), gcd(len(Z), h)
    return [Z] if z <= h else [tuple(sorted(Z[(w * d + x) % z] for x in range(h))) for w in range(z // d)]
def exact(a, b): assert a % b == 0; return a // b
class Class:
    def __init__(c, rows, sets, *form):
        need(rows and list(rows) == sorted(set(rows)) and all(n in ROWS for n in rows), 'rows'); c.rows, c.sets, r = [row(n, *form) for n in rows], sets, row(rows[0])
        need(len({(x.w1, x.w2, x.T, x.N, x.h) for x in c.rows}) == 1, 'one class'); c.T, c.N, c.h = T, N, h = r.T, r.N, r.h
        need(list(sets) == sorted(set(sets)) and all(S < 2**N and S.bit_count() in [x.size for x in c.rows] for S in sets), 'sets')
        c.m = m = N - T + 1; c.D, c.g0 = lcm(*range(1, m + 1)), min(h, 3); alpha, *gamma = CLASSES[T, N, h]
        kappa = {z: 1 if z <= h else h // gcd(z, h) for z in range(1, m + 1)}; c.kb = lcm(*kappa.values())
        c.steps = {z: [ceil(1024 * a * w * w / 10**6) for w in (r.w1, r.w2)] for z, a in enumerate(alpha, 1)}; c.W = {}
        for size, g in zip((T, N), gamma):
            W = {z: [0, 0, 0, 0] for z in range(1, m + 1)}; W[2][2], W[3][2], W[3][3] = (x * c.D * c.kb for x in g)
            left = {t: exact(2**24 * c.D * c.kb, t) - sum(W[z][j] * comb(t - 1, j - 1) * comb(m - t, z - j) for z in range(2, c.g0 + 1) for j in range(2, z + 1))
                    for t in range(size - T + 1, m + 1)}
            for z in range(1, N - size + 2):
                W[z][1] = exact(left[m - z + 1], kappa[z])
                for t in left: left[t] -= W[z][1] * kappa[z] * comb(m - t, z - 1)
            assert not any(left.values()) and all(W[z][1] % 2**24 == 0 for z in W if z > c.g0); c.W[size] = W
        own = [h, PP] + [x for z in range(1, m + 1) for x in c.steps[z] + c.W[T][z][1:] + c.W[N][z][1:]]
        c.cd = H('class', b''.join(x.record for x in c.rows), b''.join(le(S, 4) for S in sets), b''.join(le(x, 8) for x in own)).read(64)
    def held(c, G): return [tuple(sorted(G + x)) for x in combinations([j for j in range(c.N) if j not in G], c.h - len(G))]  # the sets of h that hold G, in order

# ---- section 3: seeds, copies and rests
def sample(v, stream):
    x = sample_from(SimpleNamespace(n1=256 * L, n2=256 * K), stream.read(64 * 952), (v[0], 1), (v[1], 1)); need(x is not None, 'a draw'); return x
@cache
def reach(v):  # the largest size of a value of Sample
    m = ladder(v, 1); return (max(y for y, n in enumerate(weights(v, 1)) if n) << len(m)) + sum(k << l for l, k in enumerate(m)) // 2
class Party:
    def __init__(p, c, i, sid, salt, own, seeds): p.c, p.i, p.sid, p.salt, p.own, p.seeds, p.kept = c, i, sid, salt, own, dict(zip(c.held((i,)), seeds)), {}
    def root(p, G): return H('root', p.sid, name(G), p.own if len(G) == 1 else b''.join(p.seeds[x] for x in p.c.held(G))).read(64)
    def copy(p, Z, W):
        if (Z, W) not in p.kept: p.kept[Z, W] = sample(p.c.steps[len(Z)], H('copy', p.salt, name(Z), name(W), p.root(W))).astype(np.int32)
        return p.kept[Z, W].astype(np.int64)
    def part(p, secret):
        m, i = p.c.m, (p.i,); return (p.copy(i, i) + sample([8192 * m * m] * 2, H('centre', p.salt, name(i), secret)) + 16 * m) // (32 * m)
    def terms(p, S):
        c = p.c; others = [j for j in range(c.N) if j != p.i]
        for z in range(1, c.m + 1):
            for x in combinations(others if z <= c.g0 else [j for j in others if j not in S], z - 1):
                Z = tuple(sorted(x + (p.i,)))
                yield from ((c.W[len(S)][z][len(set(Z) & set(S))], Z, W) for W in windows(Z, c.h) if p.i in W)
    def rest(p, S): return ((sum(w * p.copy(Z, W) for w, Z, W in p.terms(S) if w) + 2**28 * p.c.kb) // (2**29 * p.c.kb)).reshape(-1, 256)
    def first(p, j, z, pick=0):
        """Windows depend on places alone. With a members under both parties and b between them, the first set takes the lowest members of each range."""
        lo, hi = sorted((p.i, j)); found = []
        for a in range(min(lo, z - 2) + 1):
            for b in range(min(hi - lo - 1, z - 2 - a) + 1):
                Z = (*range(a), lo, *range(lo + 1, lo + 1 + b), *range(hi, hi + z - 1 - a - b))
                found += [(Z, W) for W in [[W for W in windows(Z, p.c.h) if lo in W and hi in W]] if W and Z[-1] < p.c.N]
        return [(Z, W[pick]) for Z, W in sorted(found)[:1]]
    def drawn(p, pick=0):
        sums = [p.copy((j,), (j,)) if j == p.i else sum(p.copy(*x) for z in range(2, p.c.m + 1) for x in p.first(j, z, pick)) for j in range(p.c.N)]
        sums += [p.rest(S).ravel() for S in idle_once(p.c, p.i)]
        return H('drawn', p.c.cd, p.salt, le(p.i, 2), (np.concatenate(sums) % 2**32).astype('<u4').tobytes()).read(64)
def idle_once(c, i):
    o = [j for j in range(c.N) if j != i]; run = c.m - 1
    return [range(c.N)] + [sorted(set(range(c.N)) - {o[(a + x) % len(o)] for x in range(run)}) for a in range(0, len(o), run)]
def check(r, x, D):  # KeyCheck, and the test on the length of section J3
    kappa = J.key_check(r, x, D); need(kappa, 'KeyCheck')
    for part, w in ((x[:L], r.w1), (x[L:], r.w2)): need(int((part**2).sum()) >= 256 * len(part) * (w * D)**2 * r.v // 10**9 // 2, 'a short rest')
    return kappa
def lagrange(i, S, x=0): return prod((j + 1 - x) * pow(j - i, -1, PP) for j in S if j != i) % PP  # the weight of f(i + 1) in f(x)
centred = lambda x: (x + PP // 2) % PP - PP // 2
full = lambda x: x.reshape(-1, 256).any(1).all()  # no polynomial is zero

# ---- sections 4 and 5: the dealer, record, store and keys
def deal(c, did, fresh, who, order=1, fault=lambda shares, s1: shares, under=None):
    """Gives the record, the stores of the parties in who, all shares and the key. Controls set order and fault, and the tests of other crates set the seed of A (under)."""
    need(any(fresh), 'zero bytes'); key = H('deal', did, c.cd, fresh).read(64); draw = lambda a, G, n: H('deal-draw', key, bytes([a]), le(mask(G), 4)).read(n)
    sid, salt, rho = cut(draw(0, (), 160), 64); rho = under or rho; party = lambda i, sets: Party(c, i, sid, salt, draw(1, (i,), 32), [draw(1, G, 32) for G in sets])
    s = sum(party(i, []).part(draw(3, (i,), 64)) for i in range(c.N)).reshape(-1, 256); t = (np.array(J.times(J.matrix(c.rows[0], rho), s[:L])) + s[L:]) % q
    d = H('deal-shares', key); f = [np.array([d.below(PP) for _ in range(256 * L)]) for _ in range(c.T - 1)][::order] + [s[:L].ravel() % PP]; shares = []
    for i in range(c.N):
        y = 0
        for a in f: y = (y * (i + 1) + a) % PP
        shares.append(y)
    shares = fault(shares, f[-1]); at = lambda x, n: sum(lagrange(i, range(n), x) * shares[i] for i in range(n)) % PP  # from the first n shares
    for x, y in [(0, f[-1])] + [(i + 1, shares[i]) for i in range(c.T, c.N)]: need(all(at(x, c.T) == y), 'the shares')
    need(full(at(0, c.T - 1) - f[-1]), 'a low degree'); need(all(map(full, shares)), 'a zero polynomial')
    t1 = (t + 4095) >> 13; t0 = t - (t1 << 13)
    record = bytes([len(c.rows), *[r.number for r in c.rows]]) + le(len(c.sets), 4) + b''.join(le(S, 4) for S in c.sets) + c.cd + did + sid + salt + rho
    record += put(((t1 << 13) + 4096 - t0).ravel().tolist(), 23); stores = {}
    for i in who:
        p = party(i, c.held((i,))); body = b''.join(draw(2, (i, j), 32) for j in range(c.N) if j != i) + p.own + b''.join(p.seeds.values())
        body += put(shares[i].tolist(), 20) + p.drawn(); kid = H('id', record).read(64); stores[i] = body + H('store', kid, le(i, 2), body).read(32) + kid[:14] + le(i, 2)
    return record, stores, shares, s
def read(record, kid, did):
    """Reads a record under the names kid and did, which do not come from its bytes. Gives the class, sid and the salt."""
    k = num(record[:1]); count = num(record[1 + k:5 + k]); at = 5 + k + 4 * count; need(len(record) == at + 288 + 736 * K, 'length')
    need(H('id', record).read(64) == kid, 'kid'); need(record[at + 64:at + 128] == did, 'did')
    forms = [Class(record[1:1 + k], [num(x) for x in cut(record[5 + k:at], 4)], *form) for form in ((), TOSSED)]; c = [c for c in forms if c.cd == record[at:at + 64]]; need(c, 'cd')
    v = np.array(get(record[at + 288:], 256 * K, 23, None)); t1 = v >> 13; t = (t1 << 13) + 4096 - v % 8192
    need(t.min() >= 0 and t.max() < q, 'the range of t'); need(all(len(set(x)) >= 128 for x in t1.reshape(-1, 256).tolist()), 'a flat t1')
    return c[0], *cut(record[at + 128:at + 256], 64)
def keys(record, kid, i, store, n, S):
    """Reads record and store, and runs Keys. Gives the own key, the scaled share and kappa."""
    c, sid, salt = read(record, kid, b'\4' * 64); a = 32 * (c.N + comb(c.N - 1, c.h - 1)); need(len(store) == a + 640 * L + 112, 'length')
    need(store[-16:] == kid[:14] + le(i, 2), 'name'); store = store[:-16]
    need(H('store', kid, le(i, 2), store[:-32]).read(32) == store[-32:], 'tag'); share = np.array(get(store[a:-96], 256 * L, 20, PP)); need(full(share), 'a zero polynomial')
    need(all(map(any, cut(store[32 * (c.N - 1):a], 32))), 'a zero seed')
    need(list(S) == sorted(set(S)) and i in S and n in [r.number for r in c.rows] and len(S) == row(n).size and S[0] >= 0 and S[-1] < c.N and (not c.sets or mask(S) in c.sets), 'the set')
    pairs, rest = store[:32 * (c.N - 1)], cut(store[32 * (c.N - 1):a], 32); p = Party(c, i, sid, salt, rest[0], rest[1:]); need(p.drawn() == store[-96:-32], 'Drawn')
    own = H('own', kid, le(i, 2), pairs).read(32); by = cut(pairs, 32); by.insert(i, own)
    need(len({bytes(32), *[by[j] for j in S]}) == len(S) + 1 and by.count(own) == 1, 'keys')
    return own, np.append(centred(c.D * lagrange(i, S) % PP * share), [0] * (256 * K)), check(row(n), p.rest(S), c.D)

def main(path):
    V = J.vectors(path); seen, bad = set(), []
    dg = lambda b: hashlib.shake_256(b).hexdigest(32); wide = lambda x: dg(np.asarray(x, '<i8').tobytes())
    def say(what, ok): print('pass' if ok else 'FAIL', what, flush=True); bad.extend([] if ok else [what])
    def line(what, value): seen.add(what); say(what, V[what] == value)
    def refused(f, *x):
        try: f(*x); return 'accepted'
        except Refused as e: return str(e)
    table3 = [[int(v) for v in numbers(l.split('|', 2)[2])] for l in TEXT.split('**Table 3.**')[0].strip().split('\n')[-3:]]; sizes = {}
    for n in ROWS:
        r, c = row(n), Class([n], []); line(f'row {n}', f'm0 {r.m0} b {r.b} n1 {r.N1} constant {r.C}'); line(f'record {n}', dg(r.record))
        line(f'steps {n}', str(list(c.steps.values()))); line(f'weights {n}', str([w[1:] for w in c.W[r.size].values()])); line(f'class {n}', c.cd.hex())
        seeds = [bytes([x % 251]) * 32 for x in range(comb(c.N - 1, c.h - 1))]; p = Party(c, 1, b'\1' * 64, b'\2' * 64, b'\xff' * 32, seeds)
        line(f'root of 1 and 2 at {n}', p.root((1, 2)).hex()); line(f'drawn at {n}', p.drawn().hex()); line(f'part at {n}', wide(p.part(b'\3' * 64)))
        S = (0, 1, *range(c.N + 2 - r.size, c.N)); x = p.rest(S); line(f'rest at {n}', wide(x)); say(f'the rest at {n} passes the check', refused(check, r, x, c.D) == 'accepted')
        idle = c.N - r.size; line(f'middle rest at {n}', wide(Party(c, c.N // 2, p.sid, p.salt, p.own, seeds).rest(range(idle - idle // 2, c.N - idle // 2))))
        say(f'sums at {n} stay under 2^52', all(sum(w * max(map(reach, c.steps[len(Z)])) for w, Z, _ in p.terms(range(size))) + 2**28 * c.kb < 2**52 for size in (c.T, c.N)))
        if (r.size, c.N) == (17, 25): sizes[c.h] = [len(seeds), 32 * (c.N + len(seeds)) + 640 * L + 112, len(list(p.terms(S)))]
        if c.N == 10:  # the shortcut for the first set, against the walk over all sets
            walk = lambda j, z: [(Z, W) for Z in combinations(range(10), z) for W in windows(Z, c.h) if 1 in W and j in W][:1]
            say(f'the first sets at {n} are those of a walk', all(p.first(j, z) == walk(j, z) for j in range(10) if j != 1 for z in (2, 3, 4)))
        if n == 148:
            say('control, the last window in Drawn', p.drawn(-1).hex() != V['drawn at 148'])
            say('control, a rest for another set', wide(p.rest(range(7))) != V['rest at 148'])
            p = Party(c, 1, p.sid, p.salt, p.own, seeds[:-1] + [bytes(32)]); say('control, one changed seed', wide(p.rest(S)) != V['rest at 148'])
    say('Table 3', [list(v) for v in zip(*[sizes[h] for h in (3, 4, 5)])] == table3)
    flip = lambda b, at: b[:at] + bytes([b[at] ^ 1]) + b[at + 1:]
    for rows, sets in (([148], []), ([142, 145], [2**17 - 1, 2**25 - 1])):
        c, n = Class(rows, sets), rows[0]; record, stores, shares, s = deal(c, b'\4' * 64, b'\5' * 64, [1]); store, S = stores[1], range(c.T)
        kid = H('id', record).read(64); own, share, kappa = keys(record, kid, 1, store, n, S); line(f'kid of a deal at {n}', kid.hex()); line(f'store of party 1 at {n}', dg(store))
        line(f'own key of party 1 at {n}', own.hex()); line(f'share of party 1 at {n}', wide(share)); line(f'kappa of party 1 at {n}', dg(np.array(kappa, '<i4').tobytes()))
        total = lambda S, of: centred(sum(c.D * lagrange(i, of) % PP * shares[i] for i in S))
        say(f'the scaled shares at {n} sum to D s_1', all(total(S, S) == centred(c.D * s[:L].ravel())))
        say(f'control, shares at {n} under the weights of another set', not all(total(S, range(c.N)) == centred(c.D * s[:L].ravel())))
        tagged = lambda body, kid=kid: body + H('store', kid, le(1, 2), body).read(32) + kid[:14] + le(1, 2); end, head = len(store) - 112, len(record) - 736 * K
        def named(record): kid = H('id', record).read(64); return record, kid, 1, tagged(store[:-48], kid), n, S  # another record, with its own name and a store under it
        v = get(record[head:], 256 * K, 23, None); with_t = lambda x: named(record[:head] + put(v[:-len(x)] + x, 23)); few = lambda m: [(j % m << 13) + 4096 for j in range(256)]
        other = named(flip(record, len(record) - 1))
        for what, why, x in (('a changed byte of t', 'kid', (other[0], kid, 1, store, n, S)), ('a store of another record', 'name', (record, kid, *other[2:])),
                             ('a changed cd', 'cd', named(flip(record, head - 288))), ('a changed did', 'did', named(flip(record, head - 224))),
                             ('a longer record', 'length', named(record + b'\0')), ('a value q in t', 'the range of t', with_t([q - 1 + 4095])),
                             ('a value -1 in t', 'the range of t', with_t([4097])), ('127 values in a polynomial of t1', 'a flat t1', with_t(few(127))),
                             ('a changed share', 'tag', (record, kid, 1, flip(store, end - 1), n, S)), ('another party', 'name', (record, kid, 2, store, n, S)),
                             ('a changed own seed under a true tag', 'Drawn', (record, kid, 1, tagged(flip(store[:-48], 32 * (c.N - 1))), n, S)),
                             ('two equal pair keys under a true tag', 'keys', (record, kid, 1, tagged(store[32:64] + store[32:-48]), n, S)),
                             ('a share past the prime', 'a value is too large', (record, kid, 1, tagged(store[:end - 3] + b'\xff' * 3 + store[end:-48]), n, S)),
                             ('a zero polynomial in the share', 'a zero polynomial', (record, kid, 1, tagged(store[:end - 640] + bytes(640) + store[end:-48]), n, S)),
                             ('an own seed of zeros', 'a zero seed', (record, kid, 1, tagged(store[:32 * (c.N - 1)] + bytes(32) + store[32 * c.N:-48]), n, S)),
                             ('a last shared seed of zeros', 'a zero seed', (record, kid, 1, tagged(store[:end - 640 * L - 32] + bytes(32) + store[end - 640 * L:-48]), n, S)),
                             ('a set without the party', 'the set', (record, kid, 1, store, n, range(2, c.T + 2))),
                             ('a row that is not listed', 'the set', (record, kid, 1, store, {148: 140, 142: 141}[n], S))):
            say(f'control at {n}, {what}', refused(keys, *x) == why)
        say(f'a record at {n} may hold 0 and q - 1 in t, and 128 values in a polynomial of t1', all(refused(read, *with_t(x)[:2], b'\4' * 64) == 'accepted' for x in ([4096], [q - 1 + 4096], few(128))))
        last = lambda new: lambda shares, s1: [np.append(y[:-256], new(i + 1, y[-256:], shares[-1][-256:], s1[-256:]) % PP) for i, y in enumerate(shares)]  # a fault in the last polynomial
        for what, why, new in (('a changed last share', 'the shares', lambda x, y, top, s1: y + (x == c.N)), ('shares of another key', 'the shares', lambda x, y, top, s1: y + 1),
                               ('shares of degree T - 2', 'a low degree', lambda x, y, top, s1: s1 + pow(x, c.T - 2, PP)), ('a zero polynomial in the last share', 'a zero polynomial', lambda x, y, top, s1: y - top * pow(c.N, -1, PP) % PP * x)):
            say(f'control at {n}, a deal with {what}', refused(deal, c, b'\4' * 64, b'\5' * 64, [], 1, last(new)) == why)
    line('class of 142 and 145 in the tossed form', Class([142, 145], [], *TOSSED).cd.hex())
    tossed, its = deal(Class([148], [], *TOSSED), b'\4' * 64, b'\5' * 64, [1])[:2]
    say('a deal in the tossed form gives keys', refused(keys, tossed, H('id', tossed).read(64), 1, its[1], 148, range(7)) == 'accepted')
    say('control, a set that is not listed', refused(keys, record, kid, 1, store, 142, range(1, 18)) == 'the set')
    say('control, a deal on zero bytes', refused(deal, c, bytes(64), bytes(64), []) == 'zero bytes')
    say('control, rows of two classes', refused(Class, [141, 142], []) == 'one class')
    say('control, coefficients in rising order', dg(deal(Class([148], []), b'\4' * 64, b'\5' * 64, [1], -1)[1][1]) != V['store of party 1 at 148'])
    say('each line is formed', set(V) == seen); print(len(bad), 'failed'); return int(bool(bad))

if __name__ == '__main__': sys.exit(main(sys.argv[1]))
