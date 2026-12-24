#!/usr/bin/env python3
"""Pingo with helpers: a second program, written from specs/glaze-helped.md and specs/pingo.md.

Run: python3 glaze_helped.py VECTORS   forms each line from the inputs in the file, and exits 0 if all agree. It also
tests that the sum of the shares of each turn has the image of the sum of all pieces (any fraction passes), and runs controls that must change a line.
Rows are read from Tables 1 and 2 of the text. Sample comes from code/rime/reference, and ExpandA from nilas.py.
Left out are the parcels, the key check, the certificate, most of (G0) and (A1), and all steps of a pool after its name.
"""
import ast, hashlib, os, re, sys
from functools import cache
from itertools import combinations
from types import SimpleNamespace
import numpy as np
from Cryptodome.Hash import cSHAKE256
from cryptography.hazmat.primitives.asymmetric import mldsa, mlkem
from nilas import ExpandA, Power2Round, Q, matvec, mu_of, pack

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.append(HERE + '/../../code/rime/reference')
from core import sample_from

le = lambda x, n: int(x).to_bytes(n, 'little', signed=x < 0)
group = lambda G: le(sum(1 << i for i in G), 8)
left = lambda x: bytes([max(1, -(-x.bit_length() // 8))]) + x.to_bytes(max(1, -(-x.bit_length() // 8)), 'big')
stream = lambda label, data: cSHAKE256.new(data, b'pingo/' + label.encode())
Hk = lambda label, *parts: stream('key-' + label, b''.join(parts))
H = lambda label, *parts: stream(label, b''.join(left(8 * len(p)) + p for p in parts))
short = lambda data: hashlib.shake_256(data).hexdigest(32)
fixed = lambda purpose, i, counter: hashlib.shake_256(b'harness/seed' + le(counter, 8) + f'vectors/{purpose}/{i}'.encode()).digest(64)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b, strict=True))

# ---- section 3: rows
TEXT = open(HERE + '/../glaze-helped.md').read()
cells = lambda a, b: [[c.strip() for c in l.split('|')[1:-1]] for l in TEXT.split(a)[1].split(b)[0].split('\n') if re.match(r'\| (ramp|teams|triangle|stock)', l)]
numbers = lambda cell: [int(v.replace(',', '')) for v in re.findall(r'\d[\d,]*', cell)]
def row(kind, n, active):
    form, kind = 129 if kind == 'closed' else 1, {'stock': 'stock triangle', 'closed': 'teams'}.get(kind, kind)
    one = next(c for c in cells('**Table 1.**', '**Table 2.**') if (c[0], int(c[1]), int(c[3])) == (kind, n, active))
    two = next(c for c in cells('**Table 2.**', '## 4.') if c[0] == kind and ('triangle' in kind or numbers(c[1]) == [n, active]))
    f, sizes = int(one[2]), [numbers(part) for part in two[5].split('. ') if part != 'none']
    nine = [2 * f + 1, n, f, active, *numbers(one[4]), *numbers(one[5]), round(float(one[6]) * 10**4), round(float(one[7]) * 100), int(one[8])]
    return SimpleNamespace(form=form, kind=kind.split()[-1], stock='stock' in kind, T=2 * f + 1, N=n, f=f, A=active, nine=nine, L=int(two[3]),
                           piece=numbers(two[4]) or [0, 0], sizes={s[0]: (s[1:3], s[3:]) for s in sizes})

# ---- section 4: the key
def head(r, approvers, lists):
    slots = [[s, *w, *(beta + [0] * 7)[:7]] for s, (w, beta) in sorted(r.sizes.items())]
    key = r.piece + [0, 0] + sum((slots + [[0] * 10] * 3)[:3], [])
    first = bytes([4, r.form, ['ramp', 'teams', 'triangle'].index(r.kind), r.stock]) + le(approvers, 2) + le(0, 2) + le(10, 2)
    return first + b''.join(le(x, 8) for x in r.nine + key) + b''.join(map(group, lists))
def enrol(seed):
    identity = mldsa.MLDSA87PrivateKey.from_seed_bytes(stream('enrol-identity', seed).read(32))
    kem = mlkem.MLKEM1024PrivateKey.from_seed_bytes(stream('enrol-kem', seed).read(64))
    return identity.public_key().public_bytes_raw() + kem.public_key().public_bytes_raw()
def gaussian(v, s):
    x = sample_from(SimpleNamespace(n1=1280, n2=1536), s.read(320 * 136), (v[0], 1), (v[1], 1)); assert x is not None
    return np.array(x, np.int64).reshape(-1)
def stock(s): return np.array([4 - h for b in s.read(4000) for h in (b & 15, b >> 4) if h < 9][:2816], np.int64)
def below_q(s, count):
    out = []
    while len(out) < count:
        b = s.read(3 * (count - len(out)))
        out += [v for i in range(0, len(b), 3) if (v := int.from_bytes(b[i:i + 3], 'little') & 0x7FFFFF) < Q]
    return np.array(out, np.int64)

class Key:
    def __init__(k, r, approvers, lists, number, plant):
        k.r, k.plant, N = r, plant, r.N
        if r.kind == 'ramp': g1 = N - r.A + 1; k.pieces = {G: G[m % g1] for m, G in enumerate(combinations(range(N), g1))}
        else: k.pieces = {G: G[0] for G in (map(tuple, lists) if r.kind == 'teams' else [*map(tuple, lists[:-1]), *combinations(lists[-1], 2)])}
        k.g = max(max(map(len, k.pieces)), r.T - r.f)
        k.head, lasting = head(r, approvers, lists), [fixed('party', i, 0) for i in range(N)]
        k.did = did = Hk('description', k.head, *map(enrol, lasting)).read(64)
        run = [Hk('run', lasting[i], did, le(i, 2), fixed('run', i, number)).read(64) for i in range(N)]
        coin = [Hk('draw', run[i], b'\0', le(0, 4)).read(64) for i in range(N)]
        k.sid = sid = Hk('view', did, *(Hk('coin', did, le(i, 2), coin[i]).read(64) for i in range(N))).read(64)
        k.seeds, held = {}, [0] * N
        for m, G in enumerate(combinations(range(N), k.g)):
            dealer = G[(m + (plant == 'dealer')) % k.g]
            k.seeds[G] = Hk('draw', run[dealer], b'\1', le(held[dealer], 4)).read(32)
            for i in G: held[i] += 1
        toss = Hk('toss', sid, *coin); rho, k.salt = toss.read(32), toss.read(64)
        step = 1 if r.stock else pow(2**10, -1, Q)
        k.image = image = lambda x: (matvec(ExpandA(rho), (x * step % Q).reshape(11, 256)[:5]).reshape(-1) + x[1280:] * step) % Q
        entries, fr, t = [], np.zeros(2816, np.int64), np.zeros(1536, np.int64)
        for i in range(N):
            p = sum((k.piece(G) for G, carrier in k.pieces.items() if carrier == i), np.zeros(2816, np.int64))
            img, frac = image(p), p.copy()
            for j in set(range(N)) - {i}:
                img += (1 if j > i else -1) * k.masks(min(i, j), max(i, j))[0]
                frac += (1 if j > i else -1) * k.masks(min(i, j), max(i, j))[1]
            op = (b'' if r.stock else pack(frac % 2**10, 10)) + pack(img % Q, 23)
            pad = Hk('commit', sid, le(i, 2), Hk('draw', run[i], b'\3', k.root((i,))).read(64))
            entries.append(pad.read(64) + xor(op, pad.read(len(op))))
            fr, t = (fr + frac) % 2**10 * (not r.stock), (t + img) % Q
        k.fr, k.t = fr, (t - image(fr)) % Q
        k.record = did + sid + Hk('list', sid, *entries).read(64) + k.salt + rho + (b'' if r.stock else pack(fr, 10)) + pack(k.t, 23)
        k.kid, k.pk = Hk('id', k.record).read(64), rho + pack(Power2Round(k.t)[0], 10)
    @cache
    def root(k, G):
        rest = [j for j in range(k.r.N) if j not in G]
        around = sorted(tuple(sorted(G + x)) for x in combinations(rest, k.g - len(G)))
        return Hk('root', k.sid, group(G), *(k.seeds[x] for x in around)).read(64)
    @cache
    def piece(k, G):
        s = Hk('piece', k.salt, group(G if k.plant == 'piece' else set(range(k.r.N)) - set(G)), k.root(G))
        return stock(s) if k.r.stock else gaussian(k.r.piece, s)
    @cache
    def estimate(k, G): return sum(k.piece(x) for x in k.pieces if set(G) <= set(x)) + gaussian(k.r.sizes[len(G)][0], Hk('noise', k.salt, group(G), k.root(G)))
    @cache
    def masks(k, i, j):
        name = k.salt, group((i, j)), k.root((i, j))
        return below_q(Hk('mask', *name), 1536), np.frombuffer(Hk('fraction', *name).read(2 * 2816), '<u2').astype(np.int64)
    def sigma(k, G): G = tuple(sorted(set(G))); return Hk('sigma', k.kid, group(G), k.root(G)).read(32)
    def string(k, i):
        seeds = b''.join(s for G, s in k.seeds.items() if i in G)
        return le(i, 2) + k.record + seeds + Hk('store', k.kid, le(i, 2), seeds).read(32)
    def share_and_rest(k, i, A):
        share = sum(k.r.L // len(set(G) & A) * k.piece(G) for G in k.pieces if i in G)
        groups = [G for s in k.r.sizes for G in combinations(range(k.r.N), s) if i in G]
        known = sum((k.r.sizes[len(G)][1][len(set(G) & A) - 1] * k.estimate(G) for G in groups), np.zeros(2816, np.int64))
        return share, share - ((k.r.L * known + 2**19) >> 20)

# ---- sections 5 and 6: a signer set, and names of the session
def lines(name, given, plant=None):
    kind, n, active = name.split(); r = row(kind, int(n), int(active))
    S, A, V, lists = given['signer set'], given['named set'], given['approvers'], given['lists']
    assert name == f'{kind} {r.N} {r.A}' and type(given['run']) is int, 'the name of the key or the number of the run has another form'
    assert type(lists) is list and len(lists) == {'ramp': 0, 'teams': r.A, 'triangle': r.f}[r.kind], 'the row has another number of lists'
    assert all(type(x) is list and all(type(i) is int and 0 <= i < r.N for i in x) for x in (S, A, V, *lists)), 'a set is not a list of integers from 0 to N - 1'
    assert all(len(set(x)) == len(x) for x in (S, A, V, sum(lists, []))), 'a party stands twice in a set or in two lists'
    assert all(x == sorted(x) for x in (S, A, V, *lists)) and len(given) == 5, 'a set does not rise, or an input has no use'
    k = Key(r, len(V), lists, given['run'], plant)
    places = sorted(S) if plant == 'places' else A + [i for i in S if i not in A]
    turns = [places[:r.A]] if A or r.A == r.T else [[places[(j + a) % r.T] for a in range(r.A)] for j in range(r.T)]
    D, shares, rests, seeds = r.L * (1 if r.stock else 2**10), b'', b'', b''
    for p, i in enumerate(places):
        for turn in (turn for turn in turns if i in turn and plant != 'places'):
            share, rest = k.share_and_rest(i, set(turn))
            shares += (share[:1280] % Q * pow(D, -1, Q) % Q).astype('<u4').tobytes(); rests += rest.astype('<i8').tobytes()
        sets = sorted((U for U in combinations(range(r.T), r.f) if p not in U), key=lambda U: sum(1 << u for u in U))
        seeds += b''.join(k.sigma((i, j)) for j in range(r.N)) + b''.join(k.sigma([places[x] for x in range(r.T) if x not in U]) for U in sets)
    for turn in turns if plant is None else []:
        total = sum(k.share_and_rest(i, set(turn))[0] for i in turn)
        assert not (total % r.L).any() and (k.image(total // r.L - k.fr) == k.t).all(), 'shares sum to the key plus its fraction'
    request = b''.join(le(x, 2) for x in S + [10, 6] + A)
    pid = H('pool', k.kid, request, b''.join(H('fresh', fixed('name', i, 0)).read(32) for i in places)).read(64)
    mu = mu_of(hashlib.shake_256(k.pk).digest(64), b'vectors', b'a message')
    assert r.form == 1 or set(V) <= set(S), 'a closed key has its approvers among the signers'
    named = b'' if plant == 'approvers' else group(V)
    out = {'head of the description': k.head.hex(), 'did': k.did.hex(), 'level': str(k.g), 'string of party 1': short(k.string(1)),
           'kid': k.kid.hex(), 'public key': short(k.pk), 'places': str(places), 'shares': short(shares), 'rests': short(rests),
           'pair keys by party and then set seeds by rising U, for each place': short(seeds), 'pid': pid.hex(),
           'ct': H('helped-content', b'\1' * 64, le(3, 2), mu, named, b'\2' * 64 * r.A, b'\3' * 64).read(64).hex()}
    for j in set(V) - set(S):
        keys = (H('helped-approval', k.sigma((i, j)), k.kid, mu, le(j, 2), le(i, 2)).read(32) for i in sorted(turns[3 % len(turns)][:r.f + 1]))
        out[f'approval keys of {j} for the keepers'] = b''.join(keys).hex()
    return out

def main():
    given, kept, names, bad = {}, {}, set(), 0
    for line in open(sys.argv[1]):
        if not line.startswith('#'):
            whole, value = line.strip().split(' = ')
            if whole in names: sys.exit('FAIL a name stands twice in the file')
            names.add(whole); name, what = whole.split(', ', 1)
            if name.startswith('input '): given.setdefault(name[6:], {})[what] = ast.literal_eval(value)
            else: kept.setdefault(name, {})[what] = value
    if given.keys() != kept.keys(): sys.exit('FAIL a key has inputs and no results, or results and no inputs')
    for name in kept:
        made = lines(name, given[name])
        differ = [what for what in made.keys() | kept[name].keys() if made.get(what) != kept[name].get(what)]
        print(name, 'differs at ' + '; '.join(differ) if differ else f'agrees on {len(made)} lines'); bad += bool(differ)
    for plant, name, what in (('dealer', 'ramp 5 3', 'kid'), ('piece', 'stock 5 3', 'public key'), ('places', 'stock 5 3', 'pid'), ('approvers', 'stock 5 3', 'ct')):
        seen = lines(name, given[name], plant)[what] != kept[name][what]
        print('control', plant, 'seen' if seen else 'NOT seen'); bad += not seen
    sys.exit(bool(bad) or not kept)

if __name__ == '__main__': main()
