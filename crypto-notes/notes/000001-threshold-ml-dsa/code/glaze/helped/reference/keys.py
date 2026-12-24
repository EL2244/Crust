"""Rows, descriptions, key generation, Shape and what a signer derives: sections 3 and 4 of specs/pingo.md, 3 to 5 of
glaze-helped.md, 2 and 3 of glaze-helped-ahead.md, 3, 4 and 13 of glaze-helped-dealt.md, and the dealer and sets of the tests."""
import hashlib
import re
from functools import cache
from itertools import combinations, product
from math import comb, isqrt
from types import SimpleNamespace

import mpmath
import numpy as np
from base import KEYGEN, NOTE, H, Hk, cut, group, le, num, stream, xor
import fips
import glaze_helped
from fips import q

mpmath.mp.prec = 320
DELTA = mpmath.log(2) / 256
VARPI = 2**14 / DELTA
KINDS = ["ramp", "teams", "triangle"]
floor, ceil, nearest = (lambda x, f=f: int(f(x)) for f in (mpmath.floor, mpmath.ceil, mpmath.nint))
members = lambda x: [i for i in range(64) if x >> i & 1]


# Rows

def table(file, n):
    """The lines of a table, each as a list of cells."""
    text = open(f"{NOTE}/specs/{file}.md").read().split(f"**Table {n}.**")[1].split("\n\n")[1]
    return [[c.strip() for c in line.split("|")[1:-1]] for line in text.split("\n")[2:]]


def whole(cell): return [int(x.replace(",", "").replace(".", "")) for x in re.findall(r"\d[\d,]*(?:\.\d+)?", cell)]


def lines(version, dealt):
    """Kind, N, f, T', bits of a cell, dev1, dev2, 10^4 B, 100 Lambda, n_E, and the derived numbers that the text prints."""
    if dealt:
        for c in table("glaze-helped-dealt", 1):
            x = sum(map(whole, c), [])
            yield "ramp", 25, 12, 25, *x[:5], 15, dict(zip("Bt v0 v1 far half Theta V2".split(), x[5:], strict=True))
        for n, c, b, big in (5, 11, 410, 87), (7, 10, 420, 105):
            yield "ramp", n, n // 2, n, c, 115000, 20250, b, big, 12, {}
        return
    rows = [(c[0], *sum(map(whole, c[1:]), [])) for c in table("glaze-helped", 1)]
    if version == 5:
        more = [(c[0], *sum(map(whole, c[1:]), [])) for c in table("glaze-helped-ahead", 1)]
        rows = [x for x in rows if x[3] == x[2] + 1] + [(*x[:3], x[2] + 1, *x[3:]) for x in more]
    for x in rows:
        yield *x[:4], 10, *x[4:9], dict(zip("Bt v0 v1 far extra".split(), x[9:], strict=True))


def law(kind, N, A, dealt):
    """L, the variances of a piece, and for each listed size the variances of a noise and the weights."""
    if dealt:
        return 1, {25: [4181399, 175486], 5: [18119394, 760437], 7: [13589545, 570328]}[N], {}
    rows = table("glaze-helped", 2) + [["ramp"] + c for c in table("glaze-helped-ahead", 2)]
    c = next(c for c in rows if c[0] == kind and ("triangle" in kind or whole(c[1]) == [N, A]))
    return int(c[3]), whole(c[4]) or [0, 0], {s[0]: (s[1:3], s[3:]) for s in map(whole, c[5].split(". ")) if s}


def row(version, form, kind, N, A, T0=0, a=0, cell=10, lists=None):
    """A row with all that a description fixes beside the keys. kind is ramp, teams, triangle or stock triangle, and A is T'.
    Without lists the row takes those of the tests, on consecutive numbers."""
    dealt = (version, form) == (4, 2)
    _, _, f, _, _, dev1, dev2, B, big, nE, printed = next(x for x in lines(version, dealt) if (*x[:2], *x[3:5]) == (kind, N, A, cell))
    r = SimpleNamespace(version=version, form=form, dealt=dealt, kind=kind.split()[-1], stock="stock" in kind, N=N, T=2 * f + 1, f=f,
                        A=A, T0=T0, a=a, cell=cell, dev1=dev1, dev2=dev2, nE=nE, nine=[2 * f + 1, N, f, A, dev1, dev2, B, big, nE])
    r.L, r.piece, r.sizes = law(kind, N, A, dealt)
    r.D = r.L if r.stock else r.L << 10
    r.Bt, r.v0, r.v1 = floor(VARPI * B / 10**4), ceil(big / DELTA / 100), ceil((big + 600) / DELTA / 100)
    r.far = 256 * ((r.v0 + r.v1 + 8192) // 512)
    r.extra = 44 + next(e for e in range(64) if 10**4 * 4**e > 2574**2 * comb(r.T - 1, f))
    r.V1, r.V2, r.width = dev1**2 // A, dev2**2 // A + -4**(23 - cell) // 12, (q - 1) >> cell
    if dealt:
        r.half, r.Theta = nearest(r.Bt**2 * DELTA / 16), floor(2**25 * (1 + mpmath.mpf(232) * r.Bt / 10**4 / 2**14 + 12 / DELTA / 10**6))
    else:
        r.half, r.Theta = nearest(2**34 * r.Bt**2 * DELTA), floor(2**63 * (1 + mpmath.mpf(226) * r.Bt / 10**4 / 2**14 + 1 / DELTA / 10**5))
    assert all(getattr(r, name) == x for name, x in printed.items())
    if lists is None:
        count = {"ramp": 0, "teams": A, "triangle": f}[r.kind]
        each = N // A if r.kind == "teams" else 2
        lists = [range(each * m, each * m + each if m + 1 < count else N) for m in range(count)]
    r.lists = [tuple(x) for x in lists]
    if r.kind == "ramp":
        r.pieces = {G: G[m % len(G)] for m, G in enumerate(combinations(range(N), N - A + 1))}
    else:
        r.pieces = {G: G[0] for G in (r.lists if r.kind == "teams" else [*r.lists[:-1], *combinations(r.lists[-1], 2)])}
    r.g = a + 1 if dealt else N - f if version == 5 else max(*map(len, r.pieces), r.T - f)
    return r


def head(r):
    """The description without the keys."""
    slots = [[s, *w, *(beta + [0] * 7)[:7]] for s, (w, beta) in sorted(r.sizes.items())] + [[0] * 10] * 3
    first = bytes([r.version, r.form, KINDS.index(r.kind), r.stock]) + le(r.T0, 2) + le(r.a, 2) + le(r.cell, 2)
    return first + b"".join(le(x, 8) for x in r.nine + r.piece + [0, 0] + sum(slots[:3], [])) + b"".join(map(group, r.lists))


def read_head(d):
    """The row of a description, after (G0) (a) to (d) and the test on the level."""
    version, form, kind, stock = d[:4]
    (T0, a, cell), (T, N, f, A) = map(num, cut(d[4:10], 2)), map(num, cut(d[10:42], 8))
    lists = [members(num(x)) for x in cut(d[354:354 + 8 * [0, A, f][kind]], 8)]
    assert (version, form) in ((4, 1), (4, 129), (4, 2), (5, 1), (5, 2), (5, 3))
    assert 1 <= a <= min(6, f) if (version, form) == (4, 2) else a == 0
    assert T0 == 0 if version == 5 else f + 1 <= T0 <= N and (form != 129 or T0 <= T < N)
    assert len(set(sum(lists, []))) == len(sum(lists, [])) and set(sum(lists, [])) <= set(range(N))
    assert kind != 1 or all(lists) and len(sum(lists, [])) == N
    assert kind != 2 or [len(x) for x in lists] == [2] * (f - 1) + [3]
    r = row(version, form, "stock " * stock + KINDS[kind], N, A, T0, a, cell, lists)
    assert d.startswith(head(r)) and max(2, *map(len, r.pieces), *r.sizes, 0 if r.dealt else T - f) <= r.g <= N - f
    return r


def can_be_active(r):
    if r.kind == "ramp":
        return list(combinations(range(r.N), r.A))
    picks = [combinations(x, 2 if len(x) == 3 and r.kind == "triangle" else 1) for x in r.lists]
    return [tuple(sorted(sum(x, ()))) for x in product(*picks)]


def places(S, named):
    """The parties of a signer set by place."""
    return list(named) + [i for i in S if i not in named]


def turns(r, S, named):
    """The active parties of each turn, by slot, after the tests on S and (A1) or (D1)."""
    assert len(S) == r.T and list(S) == sorted(set(S)) and S[-1] < r.N
    if r.kind == "ramp" and r.version == 4:
        assert not named
        return [[S[(j + a) % r.T] for a in range(r.A)] for j in range(r.T if r.A < r.T else 1)]
    assert set(named) <= set(S) and tuple(named) in can_be_active(r)
    return [list(named)]


def sets(r, turn):
    """The signer set and the named set of pool number turn in the tests."""
    if r.kind == "ramp" and r.version == 5:
        return tuple(sorted((turn + a) % r.N for a in range(count)) for count in (r.T, r.A))
    named = []
    for x in r.lists:
        picked = x[turn % len(x)]
        named += [i for i in x if i != picked] if r.kind == "triangle" and len(x) == 3 else [picked]
    others, idle = [i for i in range(r.N) if i not in named], r.T - len(named)
    return sorted(named + [others[(turn * idle + a) % len(others)] for a in range(idle)]), named


# Shape

COS = [nearest(2**120 * mpmath.cospi(mpmath.mpf(j) / 256)) for j in range(512)]
WAVES = np.array([[COS[(2 * k + 1) * t % 512] for t in range(128)] for k in range(128)], object)
roots = np.vectorize(isqrt, otypes=[object])


def Eval(a): return 2 * WAVES.dot(a) - (a[0] << 120)
def Back(a): return a.dot(WAVES)
def adjoint(a): return np.concatenate([a, [0], -a[:0:-1]])


def times(a, b):
    """The product in Z[X]/(X^256 + 1)."""
    c = np.convolve(a, b)
    return c[:256] - np.append(c[256:], 0)


def key_check(r, x):
    """Lines 1 to 6 of Shape."""
    assert np.abs(x[:1280]).max() <= 128 * r.D and np.abs(x[1280:]).max() <= 32 * r.D  # (K1)
    S = [sum(times(y, np.append(y[0], -y[:0:-1]))[:128] for y in part.reshape(-1, 256)).astype(object) for part in (x[:1280], x[1280:])]
    G = Eval(sum((s << 120) // (r.D**2 * V) for s, V in zip(S, (r.V1, r.V2)))) >> 120
    omega2 = max(mpmath.mpf(32 * 1183**2) / r.V1, mpmath.mpf(1200**2) / r.V2)
    goal = np.maximum(roots(np.maximum(G + 512, 0) * ceil(VARPI**2 / (1 - omega2)) >> 56) + 1, ceil(2**22 * VARPI))
    kappa = (Back(goal) + 2**158) >> 159
    kappa[0] += (max(goal - (Eval(kappa) >> 88)) + 2**32) >> 32
    assert np.abs(kappa).max() <= 2**18  # (K2)
    s = times(*[adjoint(kappa).astype(np.int64)] * 2).astype(object)
    R = r.Bt**2 - 49 * s[0]
    assert R >= 0 and 4476**2 * s[1:].dot(s[1:]) <= (100 * R)**2  # (K3)
    return G, kappa


def Shape(r, x):
    """kappa, inv and phi, on 256 coefficients each."""
    G, kappa = key_check(r, x)
    i = (nearest(2**96 * VARPI) << 96) // (Eval(kappa) >> 24)
    j = i**2 >> 96
    root = roots((2**96 - (G * j >> 120)) << 96)
    return adjoint(kappa).astype(np.int64), list(adjoint(Back(i) >> 127)), list(adjoint(Back((j << 96) // (2**96 + root)) >> 127))


# The key

class Key(glaze_helped.Key):
    """Roots, pieces, estimates, masks of pairs, sigma, the stored string, shares and rests are those of the parent class."""
    plant = None

    def __init__(k, r, did, sid, salt, rho, seeds):
        k.row = k.r = r
        k.pieces, k.g, k.did, k.sid, k.salt, k.rho, k.seeds, k.A = r.pieces, r.g, did, sid, salt, rho, seeds, fips.expand_a(65, rho)

    def image(k, x):
        """A x_1 + x_2 mod q."""
        return (fips.times_a(k.A, x[:1280]) + x[1280:]) % q

    def seal(k, lst, fr, t):
        """Line 12, and the public key."""
        k.fr, k.t, (k.t1, k.t0) = fr, t, fips.power2round(t)
        k.record = k.did + k.sid + lst + k.salt + k.rho + (b"" if k.r.stock else fips.pack(fr, 10)) + fips.pack(t, 23)
        k.kid, k.pk = Hk("id", k.record).read(64), fips.pk_encode(k.rho, k.t1)
        k.tr_pk = hashlib.shake_256(k.pk).digest(64)
        return k

    def sigma(k, G): return k.seed_of(tuple(sorted(set(G))))

    @cache
    def seed_of(k, G):
        assert 1 <= len(G) <= k.g
        return super().sigma(G)

    def turn(k, i, active): return k.turn_of(i, frozenset(active))

    @cache
    def turn_of(k, i, active):
        """share, rest and kappa are arrays of 1,280, 2,816 and 256 values, and inv and phi are lists of 256 integers."""
        share, rest = k.share_and_rest(i, active)
        kappa, inv, phi = Shape(k.r, rest)
        return SimpleNamespace(share=share[:1280] % q * pow(k.r.D, -1, q) % q, rest=rest, D=k.r.D, kappa=kappa, inv=inv, phi=phi)


def deal(r, seed):
    """The dealer of the tests."""
    draw = lambda what: H("helped-deal", seed, head(r), what).read(64)
    root = draw(b"seeds")
    seeds = {G: H("helped-deal-seed", root, le(m, 4)).read(32) for m, G in enumerate(combinations(range(r.N), r.g))}
    k = Key(r, Hk("description", head(r)).read(64), draw(b"sid"), draw(b"salt"), draw(b"rho")[:32], seeds)
    total, grid = sum(map(k.piece, r.pieces)), 0 if r.stock else 10
    return k.seal(bytes(64), total % 2**grid, k.image(total >> grid))


def generate(r, fixed, meter, number=0):
    """Run number of key generation on the seeds of the tests, with each message on the meter."""
    N, two = r.N, lambda i: le(i, 2)
    everyone, pairs = range(N), [(i, j) for i in range(N) for j in range(N) if i != j]

    def messages(values, parts): return [values[i] + b"".join(parts[i, j] for j in everyone if j != i) for i in everyone]
    def replies(values, parts): return [b"".join(values) + b"".join(parts[i, j] for i in everyone if j != i) for j in everyone]

    lasting = [fixed.get("party", i, 0, 64) for i in everyone]
    identity = [fips.keygen(87, stream("enrol-identity", s).read(32)) for s in lasting]
    kem = [fips.kem_keygen(*cut(stream("enrol-kem", s).read(64), 32)) for s in lasting]
    description = head(r) + b"".join(identity[i][0] + kem[i][0] for i in everyone)
    did = Hk("description", description).read(64)
    meter.begin(KEYGEN)

    # Round 1
    shown = cut(description[len(head(read_head(description))):], 4160)
    assert [len(x) for x in shown] == [4160] * N and len({x[:2592] for x in shown}) == len({x[2592:] for x in shown}) == N  # (G0) (e)
    assert all(fips.kem_key_valid(x[2592:]) for x in shown)
    assert all(shown[i] == identity[i][0] + kem[i][0] for i in everyone)  # (G1)
    run = [Hk("run", lasting[i], did, two(i), fixed.get("run", i, number, 64)).read(64) for i in everyone]
    draw = lambda i, kind, x, size: Hk("draw", run[i], bytes([kind]), x).read(size)
    coin = [draw(i, 0, le(0, 4), 64) for i in everyone]
    cm = [Hk("coin", did, two(i), coin[i]).read(64) for i in everyone]
    seeds, held, boxed = {}, [0] * N, {p: [] for p in pairs}
    for m, G in enumerate(combinations(everyone, r.g)):
        dealer = G[m % r.g]
        seeds[G] = draw(dealer, 1, le(held[dealer], 4), 32)
        for j in G:
            held[j] += 1
            if j != dealer:
                boxed[dealer, j].append(G)
    ss, ct, parcel = {}, {}, {}
    for i, j in pairs:
        ss[i, j], ct[i, j] = fips.kem_encaps(shown[j][2592:], draw(i, 2, le(j, 4), 32))
        x, inside = (did, two(i), two(j), cm[i], ct[i, j], ss[i, j]), b"".join(seeds[G] for G in boxed[i, j])
        box = xor(inside, Hk("pad", *x).read(len(inside)))
        parcel[i, j] = ct[i, j] + box + Hk("tag", *x, box).read(32)
    meter.round(everyone, b"", messages(cm, parcel))

    # Round 2
    reply, taken = replies(cm, parcel), {}
    assert all(cut(reply[i], 64)[i] == cm[i] for i in everyone)  # (G2)
    for j, i in pairs:
        c, box, tag = parcel[j, i][:1568], parcel[j, i][1568:-32], parcel[j, i][-32:]
        taken[j, i] = fips.kem_decaps(kem[i][1], c)
        x = did, two(j), two(i), cm[j], c, taken[j, i]
        assert tag == Hk("tag", *x, box).read(32)  # (G2)
        assert cut(xor(box, Hk("pad", *x).read(len(box))), 32) == [seeds[G] for G in boxed[j, i]]
    sid = Hk("view", did, *cm).read(64)
    toss = Hk("toss", sid, *coin)
    rho, salt = toss.read(32), toss.read(64)
    k = Key(r, did, sid, salt, rho, seeds)
    root = lambda i, j: k.root((min(i, j), max(i, j)))
    same = {(i, j): Hk("same", sid, two(i), two(j), ct[j, i], taken[j, i], root(i, j)).read(32) for i, j in pairs}
    meter.round(everyone, reply, messages(coin, same))

    # Round 3
    assert all(Hk("coin", did, two(l), coin[l]).read(64) == cm[l] for l in everyone)  # (G3)
    assert all(same[j, i] == Hk("same", sid, two(j), two(i), ct[i, j], ss[i, j], root(i, j)).read(32) for i, j in pairs)  # (G4)
    for rest in {k.share_and_rest(i, set(A))[1].tobytes() for A in can_be_active(r) for i in A}:
        key_check(r, np.frombuffer(rest, np.int64))  # (G5)
    step, split = (1, 0) if r.stock else (pow(2**10, -1, q), 3520)
    sd, sent = [draw(i, 3, k.root((i,)), 64) for i in everyone], []
    for i in everyone:
        frac = sum((k.piece(G) for G, carrier in r.pieces.items() if carrier == i), np.zeros(2816, np.int64))
        img = k.image(frac * step % q)
        for j in set(everyone) - {i}:
            x, y = k.masks(min(i, j), max(i, j))
            img, frac = (img + x, frac + y) if j > i else (img - x, frac - y)
        op, s = fips.pack(frac, 10)[:split] + fips.pack(img % q, 23), Hk("commit", sid, two(i), sd[i])
        sent.append(s.read(64) + xor(op, s.read(len(op))))
    meter.round(everyone, replies(coin, same), sent)

    # Rounds 4 and 5
    reply = b"".join(sent)
    assert all(cut(reply, split + 4480)[i] == sent[i] for i in everyone)  # (G6)
    meter.round(everyone, reply, sd)
    fr, t = np.zeros(2816, np.int64), 0
    for l in everyone:
        s = Hk("commit", sid, two(l), sd[l])
        assert s.read(64) == sent[l][:64]  # (G7)
        op = xor(sent[l][64:], s.read(split + 4416))
        img = fips.unpack(op[split:], 23)
        assert img.max() < q  # (G7)
        fr, t = fr if r.stock else (fr + fips.unpack(op[:split], 10)) % 2**10, t + img
    k.seal(Hk("list", sid, *sent).read(64), fr, (t - k.image(fr * step % q)) % q)
    signed = [fips.sign(identity[i][1], b"pingo/certify", k.kid + two(i), draw(i, 4, k.kid, 32)) for i in everyone]
    meter.round(everyone, b"".join(sd), signed)

    # Load
    k.description, k.certificate = description, b"".join(signed)
    meter.round(everyone, k.certificate)
    size = 4704 if r.stock else 8224
    for i in everyone:
        s = k.string(i)
        assert s[:2] == two(i) and s[2:66] == did and Hk("id", s[2:2 + size]).read(64) == k.kid
        assert fips.unpack(s[size - 4414:size + 2], 23).max() < q
        assert fips.verify_listed(shown[i][:2592], b"pingo/certify", k.kid + two(i), signed[i])  # (G8)
        assert len(s) == 34 + size + 32 * comb(N - 1, r.g - 1) and s[-32:] == Hk("store", k.kid, two(i), s[2 + size:-32]).read(32)  # (G9)
    return k
