"""One ML-DSA-87 key through three committees on small groups, at full size (proofs/glaze-renewal.md).

Run: python3 renewal_run.py   (from code/calc/variants; needs numpy, scipy, numba and a stock ML-DSA verifier; about three minutes)
Generation 0 makes the key from parts at 17 of 25 on fours. Two renewals follow, to 13 of 19 on triples and to 17 of 25 on fives. All classes have the widths
(0.7, 0.45) and the factor 3. Parcels, the test in the field of p'^11 elements, shares, pair keys and masked responses run modulo p' = 2^20 - 3, on bytes.
Ideal: the rounds that give seeds and salt, the KEM and signatures (strings of their true lengths), the test of an attempt (plain normal latents, a dealt coin, no proof).
Copies, the noise of a part and the dither are rounded normal values. Rows are stand-ins with no centred row, from the quick fit of _block_keys_model.py.
The honest parts of generation 0 stand for a deal, and no test reads the kind of its strings. There is no Kept or trigger. A stock verifier reads each signature, and a control on shares counts each string that passes the tests of Combine.
"""
from functools import cache
from hashlib import shake_256

from _block_keys_model import Line, gr, price, variances
from _few import rime
from _group_keys import *

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, TWIST, rng = _mldsa.Q, _mldsa.ZETAS, np.exp(1j * np.pi * np.arange(256) / 256), np.random.default_rng(11)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
ps, rho, P, E, FACTOR = _mldsa.SETS[87], np.repeat([0.7, 0.45], [1792, 2048]), 2 ** 20 - 3, 11, 3
ROWS = {(17, 25, 4): (115000, 22750, 1188, 4633, 19), (13, 19, 3): (112500, 21250, 1072, 3669, 16), (17, 25, 5): (112500, 22500, 1143, 4461, 18)}
_steer.FILTER.update({87: 1507})
H = lambda *parts, size=64: shake_256(repr(parts).encode()).digest(size)
stream = lambda *parts: np.random.default_rng(list(H(*parts, size=32)))
below = lambda size, *parts: stream(*parts).integers(0, P, size)
pack = lambda x: _mldsa.pack(x, 20)
short = lambda x: pack(np.append(x, 0))[:28]
unpack = lambda b: (np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, 20).astype(np.int64) << np.arange(20)).sum(1)
ok = True


def check(what, holds):
    global ok
    ok = ok and bool(holds)
    print("  ok  " if holds else "  FAIL", what, flush=True)


def lagrange(points, at):
    out = []
    for x in points:
        num = den = 1
        for y in points:
            if y != x:
                num, den = num * (at - y) % P, den * (x - y) % P
        out.append(num * pow(den, -1, P) % P)
    return np.array(out, np.int64)


# The field of P^11 elements, as polynomials modulo x^11 + x + b.
def times(a, b, f):
    c = [0] * (2 * E - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += int(x) * int(y)
    for k in range(2 * E - 2, E - 1, -1):
        c[k - E + 1] -= c[k]
        c[k - E] -= f * c[k]
    return [x % P for x in c[:E]]


def irreducible(f):
    def power(a):
        out, e = [1] + [0] * (E - 1), P
        while e:
            out, a, e = times(out, a, f) if e & 1 else out, times(a, a, f), e >> 1
        return out

    def coprime(a):
        b = [f, 1] + [0] * (E - 2) + [1]
        while any(a):
            while a[-1] == 0:
                a = a[:-1]
            while len(b) >= len(a):
                t = b[-1] * pow(a[-1], -1, P) % P
                b = [(x - t * y) % P for x, y in zip(b, [0] * (len(b) - len(a)) + a)][:-1]
            a, b = b, a
        return len(b) == 1

    x = [0, 1] + [0] * (E - 2)
    ladder = [x]
    for _ in range(E):
        ladder.append(power(ladder[-1]))
    return ladder[E] == x and coprime([(a - b) % P for a, b in zip(ladder[1], x)])


F = next(b for b in range(1, 500) if irreducible(b))
KEM, SIGNERS = {}, {}


def keys(table):
    secret = rng.bytes(32)
    table[H("public", secret)] = secret
    return secret, H("public", secret)


def encaps(ek):
    ct = rng.bytes(1568)
    KEM[ek, ct] = rng.bytes(32)
    return ct, KEM[ek, ct]


sign = lambda sk, *m: H("signed", sk, m, size=4627)
valid = lambda vk, sig, *m: sig == sign(SIGNERS[vk], *m)


class Committee:
    """A description with its birth: keys of the places, seeds and salt. Each deal files a sharing under its name."""

    def __init__(c, t, n, h, parent=None):
        c.key, c.t, c.n, c.line = KEYS[t, n, h], t, n, Line(gr.Row(gr.F87, (700, 450), t, n, t, *ROWS[t, n, h], 11), 0)
        c.ek, (c.sk, c.vk) = [H("public", rng.bytes(32)) for _ in range(n)], zip(*[keys(SIGNERS) for _ in range(n)])
        c.did = H("description", t, n, h, FACTOR, c.ek, c.vk, parent and parent.did)
        c.seeds, c.sid, c.salt = {g: rng.bytes(32) for size in (1, h) for g in combinations(range(n), size)}, rng.bytes(64), rng.bytes(64)
        c.root, c.shares = cache(c.root), {}
        c.width = {z: np.repeat([sqrt(ceil(FACTOR * a * Fr(str(r)) ** 2 * 4 ** GRID)) for r in (0.7, 0.45)], [1792, 2048]) for z, a in c.key.alpha.items()}

    def root(c, i, g):
        assert i in g
        others, more = [x for x in range(c.n) if x not in g], c.key.h - len(g) if len(g) > 1 else 0
        return shake_256(c.sid + repr(g).encode() + b"".join(c.seeds[tuple(sorted(g + x))] for x in combinations(others, more))).digest(64)

    def pair(c, i, j): return c.root(i, tuple(sorted((i, j))))
    def copy(c, i, z, x): return np.rint(stream("copy", c.salt, z, x, c.root(i, x)).standard_normal(3840) * c.width[len(z)]).astype(np.int64)

    def rest(c, i, s):
        """The dithered rest, a multiple of 1 / D."""
        k = c.key
        d, over, total = 2520, lcm(*k.kappa.values()), np.zeros(3840, np.int64)
        for (z, x), w in k.rest(i, s, k.weights(len(s))).items():
            whole = w * 2 ** BITS * d * over
            assert whole.denominator == 1
            total += int(whole) * c.copy(i, z, x)
        dither = np.rint(stream("dither", c.salt, i, s, c.root(i, (i,))).standard_normal(3840) * sqrt(W) * 2 ** GRID).astype(np.int64)
        unit = 2 ** (BITS + GRID) * over
        return (total + dither * 2 ** BITS * over + unit // 2) // unit / d

    def mask(c, kid, i, s, label):
        return sum((1 if j > i else -1) * below(1792, "mask", label, H("pair", kid, min(i, j), max(i, j), c.pair(i, j), size=32)) for j in s if j != i)

    def first(c, seed, ahat):
        """Generation 0: parts, points under pair roots and masked images."""
        n, step = c.n, c.key.m * 2 ** GRID
        parts = [(c.copy(i, (i,), (i,)) + np.rint(rng.standard_normal(3840) * step * sqrt(W)).astype(np.int64) + step // 2) // step for i in range(n)]
        share = np.zeros((n, 1792), np.int64)
        for i in range(n):
            derived = [(i + a) % n for a in range(1, c.t)]
            values = np.array([parts[i][:1792] % P] + [below(1792, "point", c.salt, i, j, c.pair(i, j)) for j in derived])
            for j in range(n):
                share[j] += lagrange([0] + [x + 1 for x in derived], j + 1) @ values % P
        hide = lambda i: sum((1 if j > i else -1) * stream("image", c.salt, c.pair(i, j)).integers(0, Q, 2048) for j in range(n) if j != i)
        image = sum((_mldsa.mat_vec(ahat, a[:1792], ZETAS) + a[1792:] + hide(i)) % Q for i, a in enumerate(parts)) % Q
        kid = H("id", c.did, c.sid, c.salt, seed, image.tobytes())
        c.shares[kid] = share % P
        return sum(parts), image, kid

    def parcel(c, i, kid, new, name, lie=None):
        """The one message of dealer i. A lie is a point (place, offset) or, with no place, an offset on the whole share."""
        links = [encaps(ek) for ek in new.ek]
        value = lambda label, j: below(1792, label, new.did, kid, i, j, *links[j])
        derived = [j for j in range(new.n) if (j - i) % new.n < new.t - 1]
        own = c.shares[kid][i] + (lie[1] if lie and lie[0] is None else 0)
        values, e = np.array([own % P] + [value("point", j) for j in derived]), {}
        for j in range(new.n):
            point = lagrange([0] + [x + 1 for x in derived], j + 1) @ values + (lie[1] if lie and lie[0] == j else 0)
            e[j] = b"" if j in derived else pack((point + value("cover", j)) % P)
        hashes = [H("part", links[j][0], e[j]) for j in range(new.n)]
        return dict(i=i, ct=[x[0] for x in links], e=e, hashes=hashes, sig=sign(c.sk[i], "deal", c.did, new.did, name, kid, i, H("list", hashes)))

    def take(c, j, old, kid, name, parcels, degree=None, drop=None):
        """Round 4 at place j: its share and its value for the test."""
        dealers = [x["i"] for x in parcels]
        assert dealers == sorted(set(dealers)) and len(dealers) >= old.t and 0 <= dealers[0] and dealers[-1] < old.n
        points = []
        for x in parcels:
            i, ct, e = x["i"], x["ct"][j], x["e"][j]
            derives = (j - i) % c.n < c.t - 1
            assert len(x["hashes"]) == c.n and x["hashes"][j] == H("part", ct, e) and len(e) == (0 if derives else 4480)
            assert valid(old.vk[i], x["sig"], "deal", old.did, c.did, name, kid, i, H("list", x["hashes"]))
            value = below(1792, "point" if derives else "cover", c.did, kid, i, j, ct, KEM[c.ek[j], ct])
            assert derives or unpack(e).max() < P
            points.append(value if derives else (unpack(e) - value) % P)
        points, at = np.array(points), [i + 1 for i in dealers]
        kept = [a for a, i in enumerate(dealers) if i != drop]
        share = lagrange([at[a] for a in kept], 0) @ points[kept] % P
        dv = H("deal view", c.did, c.sid, kid, dealers, [H("list", x["hashes"]) for x in parcels])
        words, coins, v = len(dealers) - (degree or old.t), stream("weights", dv), [0] * E
        if words:
            gamma, theta = coins.integers(0, P, (1792, E)), coins.integers(0, P, (words, E))
            for x, g in zip(at, points):
                u = pow(int(np.prod([(x - y) % P for y in at if y != x], dtype=object)) % P, -1, P)
                eta = np.array([u * pow(x, k, P) % P for k in range(words)]) @ theta % P
                v = [(a + b) % P for a, b in zip(v, times(eta, g @ gamma % P, F))]
        return share, dv, np.array(v) if words else None

    def deal(c, old, kid, name, dealers, lies={}, degree=None, other=None):
        """Rounds 4 and 5 at all places. It gives the new name, or None if the test fails. The place other takes the weights of a set with one dealer less."""
        parcels = [old.parcel(i, kid, c, name, lies.get(i)) for i in dealers]
        got = [c.take(j, old, kid, name, parcels, degree, dealers[0] if j == other else None) for j in range(c.n)]
        v = [x[2] for x in got]
        if v[0] is not None:
            base = np.array([np.zeros(E, np.int64)] + v[:c.t - 1])
            if any((lagrange(range(c.t), j + 1) @ base % P != v[j]).any() for j in range(c.t - 1, c.n)):
                return None
        new = H("id", c.did, c.sid, H("lst", got[0][1], [x is not None and short(x) for x in v]), c.salt, name)
        cert = [sign(c.sk[j], "stored", c.did, new, name, old.did, j) for j in range(c.n)]
        assert len({x[1] for x in got}) == 1 and all(valid(c.vk[j], cert[j], "stored", c.did, new, name, old.did, j) for j in range(c.n))
        c.shares[new], c.sizes = np.array([x[0] for x in got]), (parcels, v)
        return new


def signing(c, sets, kid, true, false, each):
    """Random sets sign under kid. On each attempt that signs, the sharings in true must sign too, and those in false must not."""
    row, t = c.line.row, c.t
    rest = np.array([c.rest(i, s) for s in sets for i in s])
    seen, off = ((rest / rho) ** 2).mean(1) / (FACTOR * c.key.variance(t)), max((secret - rest[a * t:a * t + t].sum(0)).std() for a in range(len(sets)))
    check("variance of %d rests over the model %.4f, from %.3f to %.3f; deviation of the key less the rests %.1f" % (len(rest), seen.mean(), seen.min(), seen.max(), off), abs(seen.mean() - 1) < 0.01)
    var, big_b, level = np.repeat([float(v) for v in variances(c.line)[0]], [7, 8])[:, None], row.big_b, row.level / 1000
    x = fft(rest.reshape(-1, 15, 256))
    gamma = (abs(x) ** 2 / var).sum(1)
    kappa = np.sqrt(gamma / (1 - float(row.omega2)))
    need = (60 * (kappa ** 2).mean(1) + 54.9 * (kappa ** 2).std(1)) / big_b ** 2
    check("the key check reads %.2f of its bound in the mean and %.2f at most; control, at 0.87 B it refuses %d" % (need.mean(), need.max(), (need > 0.75).sum()), need.max() < 1 and (need > 0.75).any())
    phi, steer = (1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma, _steer.Key(ps, ahat, t0, row.dev2, flips=6)
    count, also = dict(attempts=0, passed=0, signed=0, verified=0), dict.fromkeys(list(true) + list(false) + ["another message", "weights of another set", "one response left out"], 0)
    for a, s in enumerate(sets):
        mine, goal = slice(a * t, a * t + t), count["signed"] + each
        while count["signed"] < goal:
            count["attempts"] += 1
            g, n0 = rng.standard_normal((t, 257)), rng.standard_normal((t, 15, 256)) * np.sqrt(var)
            pull = fft(g[:, :256]) / kappa[mine] - phi[mine] * (x[mine].conj() * fft(n0) / var).sum(1)
            y, msg = np.rint(n0 + ifft(x[mine] * pull[:, None]) + 16 * rng.standard_normal(n0.shape)).astype(np.int64).reshape(t, -1), rng.bytes(16)
            cells = sum((_mldsa.mat_vec(ahat, u[:1792], ZETAS) + u[1792:]) % Q // 4092 for u in y)
            offset, w1, ctilde, ch = _steer.steer(steer, _mldsa.message_hash(pk, b"", msg), (cells * 4092 + t * 2046) % Q)
            kc = ifft(kappa[mine] * fft(ch))
            score = -((kc * g[:, :256]).sum(1) + np.sqrt(big_b ** 2 - (kc ** 2).sum(1)) * g[:, 256]) - big_b ** 2 / 2
            if not level <= score.sum() + rng.exponential() < level + 3.5:
                continue
            count["passed"] += 1

            def made(name, shares, by=s, skip=0):
                z = [(u[:1792] + _mldsa.times(ch, w * shares[i] % P) + c.mask(name, i, s, msg)) % P for i, u, w in zip(s, y, lagrange([i + 1 for i in by], 0))]
                return _steer.combine(ps, ahat, t1, w1, ctilde, ch, offset + (sum(z[skip:]) + P // 2) % P - P // 2)

            sig = made(kid, c.shares[kid])
            if sig:
                count["signed"] += 1
                count["verified"] += _mldsa.stock_verify(ps, pk, b"", msg, sig)
                also["another message"] += _mldsa.stock_verify(ps, pk, b"", msg + b"x", sig)
                also["weights of another set"] += bool(made(kid, c.shares[kid], sets[a - 1]))
                also["one response left out"] += bool(made(kid, c.shares[kid], skip=1))
                for what, (name, shares) in {**true, **false}.items():
                    also[what] += made(name, shares) == sig if what in true else bool(made(name, shares))
    mean, model = count["attempts"] / count["signed"], price(c.line)[2]
    check("%s; %.0f attempts for a signature, model %.0f +- %.0f" % (count, mean, model, model / sqrt(count["signed"])), count["verified"] == count["signed"] and abs(mean - model) < 3 * model / sqrt(count["signed"]))
    for what, x in also.items():
        check("%s: %d of %d" % (what if what in true else "control, " + what, x, count["signed"]), x == (count["signed"] if what in true else 0))


draw = lambda c: [tuple(sorted(rng.choice(c.n, c.t, replace=False).tolist())) for _ in range(2)]
print("The field: x^11 + x + %d is irreducible modulo %d" % (F, P))
check("control, the constants 0 and 1 are refused, and so is each of 40 constants that give a root", not any(irreducible(b) for b in [0, 1] + [-(x ** E + x) % P for x in range(2, 42)]))
old, seed = Committee(17, 25, 4), rng.bytes(32)
ahat = _mldsa.expand_a(ps, seed)
secret, image, kid = old.first(seed, ahat)
t1, t0 = _mldsa.power2round(image)
pk, name, stolen = _mldsa.pk_encode(seed, t1), H("key", seed, image.tobytes()), old.shares[kid].copy()
print("Generation 0: 17 of 25 on fours, deviation of the key %.1f" % secret.std())
check("the public key is the image of the sum of all parts", (image == (_mldsa.mat_vec(ahat, secret[:1792], ZETAS) + secret[1792:]) % Q).all())
signing(old, draw(old), kid, {}, {}, 6)
for e, size in enumerate(((13, 19, 3), (17, 25, 5)), start=1):
    new = Committee(*size, old)
    sets, everyone, few = draw(new), list(range(old.n)), sorted(rng.choice(old.n, old.t, replace=False).tolist())
    j = min(set(sets[0]) & set(sets[1]))
    liar, one = next(i for i in few if (j - i) % new.n >= new.t - 1), np.eye(1, 1792, 5, np.int64)[0]
    print("Generation %d: %d of %d on groups of %d, from %d dealers" % (e, *size, old.n))
    made = new.deal(old, kid, name, everyone)
    check("all places pass the test, and each set interpolates to the key", made and all((lagrange([i + 1 for i in s], 0) @ new.shares[made][list(s)] % P == secret[:1792] % P).all() for s in sets))
    parcels, v = new.sizes
    size_of = lambda x, to: sum(len(x["ct"][a]) + len(x["e"][a]) for a in to) + 64 * new.n + len(x["sig"])
    print("   bytes: a parcel %d; parcels at one place %d at most; a value of the test %d" % (size_of(parcels[0], range(new.n)), max(sum(size_of(x, [a]) for x in parcels) for a in range(new.n)), len(short(v[0]))))
    for what, how in (("a false point of one dealer", dict(lies={liar: (j, one)})), ("a false share of one dealer", dict(lies={liar: (None, one)})), ("a dual word for one degree less, on honest parcels", dict(degree=old.t - 1))):
        check("control, %s fails the test" % what, new.deal(old, kid, name, everyone, **how) is None)
    check("control, a false share fails the test among T + 1 dealers", new.deal(old, kid, name, sorted(few + [min(set(everyone) - set(few))]), lies={liar: (None, one)}) is None)
    held = lambda x: (x, new.shares.get(x))
    true = {"a second deal on the same seeds, from T dealers with no test, gives the same signature": held(new.deal(old, kid, name, few))}
    false = {"the false point that T dealers left": held(new.deal(old, kid, name, few, lies={liar: (j, one)})),
             "the false share that T dealers left": held(new.deal(old, kid, name, few, lies={liar: (None, one)})),
             "one place on the weights of another set of dealers": held(new.deal(old, kid, name, everyone, other=j)),
             "one share from the second deal": (made, np.where(np.arange(new.n)[:, None] == j, true[next(iter(true))][1], new.shares[made])),
             "one share of generation 0": (made, np.where(np.arange(new.n)[:, None] == j, stolen[:new.n], new.shares[made]))}
    check("among T dealers no test runs, and both lies are stored under a certificate", all(x[0] for x in false.values()))
    if new.t == 17:
        false["shares of generation 0 at up to nine places"] = made, np.where(np.isin(np.arange(new.n), sets[0][:4] + sets[1][-4:] + (j,))[:, None], stolen, new.shares[made])
    old.seeds.clear(), old.shares.clear(), old.root.cache_clear()
    signing(new, sets, made, true, false, 6)
    old, kid = new, made
print("all checks and controls hold" if ok else "FAILED")
