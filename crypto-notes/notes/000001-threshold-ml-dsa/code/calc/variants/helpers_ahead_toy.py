"""Pingo with helpers ahead as a toy (proofs/pingo-helpers-ahead.md, sections 1, 2 and 7): signers 1, 2, 3 and helpers 4, 5.

Run: python3 helpers_ahead_toy.py   (about a minute)

Real, at true sizes: key, latents, scores, masks, relation and folding of _shared_first_toy.py (312 entries, ten levels), whose first part is read from that file,
and the steps of the plain form in both fields: roots, the toss with its echo, deposits, the bits chi, the mark of a series, Open and Answer.
Ideal or left out: key generation, the coin with its window, commitments, approvals and paths (a list of digests stands for a root). A challenge is a hash of toss,
block and attempt, and 32 random bytes under the lock stand for a response. Of the form with a secret coin only the first deposits are made, on dealt powers.
The cheaters compute on a copy of the seeds that holds no seed or key without a corrupt holder. Only the judges read true values.
Each move runs with one rule left out by all parties, where it must gain, and under all rules, where it must not. Two more moves need copies of a state (limit 2).
"""
from functools import lru_cache, reduce
from itertools import count
from operator import xor
from pathlib import Path

exec((Path(__file__).absolute().parent / "_shared_first_toy.py").read_text().split("secret, part = keygen()")[0].split('"""', 2)[2])

HELPERS, SETS, ALL, LIE = (4, 5), list(G.seed), tuple(G.S), round(3 / STEP)
CUTS = np.cumsum([len(SIZES), 21, 13])  # the places of a prover: masks of entries, field masks, sums of bits
EACH, MOD = int(CUTS[-1]), 2**256 + 2**10 + 2**5 + 2**2 + 1
obj, plus, inv = lambda x: np.array(list(x), dtype=object), lambda xs: reduce(xor, xs, 0), lambda x: pow(int(x) % P, -1, P)
number, centred = lambda bits_: sum(int(x) << l for l, x in enumerate(bits_)), lambda x: (x + 4096) % 8192 - 4096
G.own = {i: rng.bytes(32) for i in G.S}


def mul(a, b):
    """The product in GF(2^256)."""
    out = 0
    while b:
        out, a, b = out ^ a * (b & 1), a << 1, b >> 1
        a ^= MOD * (a >> 256)
    return out


def power(a, n): return reduce(lambda out, bit: mul(mul(out, out), a if bit == "1" else 1), bin(n)[2:], 1)


over = lambda a: power(a, 2**256 - 2)
SPOT = [0] + [power(3, j * (2**256 - 1) // 255) for j in ALL]  # places in GF(2^8)
assert power(2, 2**256) == 2 != power(2, 2**128) and len(set(SPOT)) == 6  # so the modulus is irreducible


@lru_cache(None)
def lag(xs, j, x=0): return int(np.prod([(x - u) * inv(j - u) for u in xs if u != j], dtype=object) % P)
@lru_cache(None)
def lag2(xs, j, x=0): return reduce(mul, [mul(SPOT[x] ^ SPOT[u], over(SPOT[j] ^ SPOT[u])) for u in xs if u != j], 1)
def at_zero(points): return sum(lag(tuple(points), j) * y for j, y in points.items()) % P
def words(*label, n=1): return (lambda s: [int.from_bytes(s[32 * t:32 * t + 32], "little") for t in range(n)])(H(*label, size=32 * n))


def basis(xs, j):
    """The coefficients of the polynomial with the value 1 at j and zeros at the other places."""
    c = [1]
    for u in xs:
        if u != j:
            c = [((c[e - 1] if e else 0) - u * (c[e] if e < len(c) else 0)) * inv(j - u) % P for e in range(len(c) + 1)]
    return obj(c)


class Held(Group):
    """The seeds, pair keys and own keys of the parties in C. A read of any other one raises KeyError."""

    def __init__(s, C):
        s.__dict__.update(G.__dict__)
        s.seed = {U: x for U, x in G.seed.items() if not set(C) <= set(U)}
        s.pair, s.own = {x: y for x, y in G.pair.items() if set(x) & set(C)}, {i: G.own[i] for i in C}

    def value(s, j, make, known_to=None):
        [s.seed[U] for U in SETS if j not in U and known_to not in U]
        return super().value(j, make, known_to)


def shared(g, j, *label): return int(g.value(j, lambda s: field(s, *label))[0] % P)


def twin(g, j, make, known=False):
    """The point of j in the second field, or its part from the seeds that g holds. make(U, seed) gives a piece."""
    return plus(mul(lag2((0, *U), 0, j), make(U, g.seed[U])) for U in SETS if j not in U and (U in g.seed or not known))


def wide(g, j, *label): return twin(g, j, lambda U, s: words(s, "two", *label)[0])
def packed(g, j, name, known=False): return twin(g, j, lambda U, s: plus(number(b & 1 for b in H(s, "bits", name, p, size=13)) << 13 * (p - 1) for p in ACTIVE if p not in U), known)
def shift_of(*label): return field("shift", *label)[0] % M


@lru_cache(64)
def twist(*label): return rotation(*label)[0]
@lru_cache(64)
def whole(*label): return obj(np.rint(twist(*label) * 2**24).astype(np.int64).ravel().tolist()).reshape(257, 257)


def challenge(*label):
    g, c = np.random.default_rng(words("challenge", *label)[0]), np.zeros(256, dtype=np.int64)
    c[g.choice(256, 49, replace=False)] = g.choice([-1, 1], 49)
    return c


def claim(x, kappa, sums, x0, pub, w):
    """The batch of all relations, where the score reads the series bits through chi."""
    X, Y, Z = vectors(x, kappa, sums, x0, pub, w)
    more = sum(2**l * c * (1 - 2 * y) for l, (c, y) in enumerate(zip(pub["chi"], sums - 2 * x[PLACE["parity"]])))
    return X, Y, (Z + 4 * SCALE * (w[6] - w[7]) * more) % P


class Refused(Exception):
    """An honest party refuses a message."""


class Pool:
    """One pool of series with m blocks of K attempts. C holds the corrupt signers, and drop names the rule that is left out."""

    def __init__(s, pid, C, drop, series=1, m=1, K=1, coin=False):
        s.pid, s.C, s.drop, s.m, s.coin, s.V, s.memo = pid, C, drop, m, coin, Held(C), {}
        s.K, s.spent, s.turn, s.true, s.response = K, {i: set() for i in ACTIVE}, {}, {}, {}
        if coin:  # the ideal step: points of lambda z^u at degree f
            lam, z = shared(G, 0, "blind", pid), shared(G, 0, "first coin", pid, 0)
            s.mu = [{j: (lam * pow(z, u, P) + x * j + y * j * j) % P for j in ALL} for u in range(1, 16) for x, y in [field(rng.bytes(32), n=2)]]
        s.drawn, s.leaf = {}, {}
        for i, b, k in ((i, b, k) for i in ACTIVE for b in range(series * m) for k in range(K)):  # step 3
            t = s.drawn[i, b, k] = latent(None, 0)
            s.leaf[i, b, k] = rng.bytes(32), list(obj([*t["a"].tolist(), t["u"]]) - CENTRE[:258] + s.masks(0, i, b // m, i)[:258])
        s.kappa = {i: part[i]["kappa"] + s.g(i).kappa_mask(0, i, pid) for i in ACTIVE}
        s.roots = {x: H("leaf", pid, x, y) for x, y in s.leaf.items()}
        s.lst = H("list", pid, H("digest", [list(x) for x in s.kappa.values()], s.roots))
        s.tau = {j: shared(s.g(j), j, "toss", s.lst) for j in ALL}  # step 4

    def g(s, j): return s.V if j in s.C else G
    def once(s, key, make): return s.memo[key] if key in s.memo else s.memo.setdefault(key, make())
    def series(s, n): return "series", s.pid, n
    def name(s, b, k): return b % s.m if s.drop == "numbers" else b, k
    def attempt(s, b, k): return "attempt", s.pid, *s.name(b, k)
    def turn_of(s, line): return H("turn", s.lst, line)
    def mac(s, by, j, i, tr): return H(s.g(by).pair[min(i, j), max(i, j)], "echo", s.pid, j, i, "toss", tr)

    def masks(s, j, p, n, by):
        """The point at j of the vector r of prover p in series n, as the party by computes it."""
        g, x = s.g(by), s.series(n)
        return s.once(("r", j, p, n, by), lambda: np.concatenate([g.mask(j, p, x), g.fold_mask(j, p, x), g.parity(j, p, x)]))

    def ready(s, line=None):
        """The reply to the toss and the echo. The helpers get the true polynomial, and the signers get line if it is given."""
        true = [int(x) for x in sum(s.tau[j] * basis(ACTIVE, j) for j in ACTIVE) % P]
        lines = {j: line if line and j in ACTIVE else true for j in ALL}
        tr = {j: s.turn_of(x) for j, x in lines.items()}
        for j in set(ALL) - set(s.C):
            if sum(x * j**e for e, x in enumerate(lines[j])) % P != s.tau[j]:
                raise Refused("its point is off the polynomial")
        for i in set(ACTIVE) - set(s.C):
            if s.drop != "echo" and any(s.mac(j, j, i, tr[j]) != s.mac(i, j, i, tr[i]) for j in ALL if j != i):
                raise Refused("the echo is refused")
        s.tr = tr[1]
        return s

    def screen(s, j, n): return shared(s.g(j), j, "screen", s.pid, n) * (s.drop != "screen"), wide(s.g(j), j, "screen", s.pid, n)

    def factor(s, j, n, i):
        return 1 if s.drop == "factors" else shared(s.g(j), j, "factor", s.pid, 0 if s.drop == "series in the factor" else n, i), wide(s.g(j), j, "factor", s.pid, n, i)

    def terms(s, j, kind, n):
        """The weighted products of holder j at the places of a kind (0 the pool, 1 a series, 2 a block), in the order of Table 4 of specs/glaze-helped-ahead.md."""
        g = s.g(j)
        lam, lam2 = shared(g, j, "blind", s.pid), wide(g, j, "blind", s.pid)
        if kind == 0:
            one, two = lam * np.concatenate([[1], *(g.kappa_mask(j, p, s.pid) for p in ACTIVE)]), [lam2]
        elif kind == 2:
            one, two = obj([]), [mul(lam2, packed(g, j, s.attempt(n, k))) for k in range(s.K)]
        elif s.coin:  # the first places of the first signer: 17 sums for rows, then the masks of the entries from 257 on
            r, mu = s.masks(j, 1, n, j), obj([lam] + [x[j] for x in s.mu])
            w = obj(basis(range(16), t) @ mu % P for t in range(16))
            one, two = np.concatenate([np.concatenate([r[:257], obj([0] * 15)]).reshape(17, 16) @ w, lam * r[257:len(SIZES)]]), []
        else:
            (a, a2), nu = s.screen(j, n), [s.factor(j, n, i) for i in ACTIVE]
            one = np.concatenate([*(lam * s.masks(j, p, n, j) for p in ACTIVE), obj(x * a for x, _ in nu)])
            two = [mul(lam2, packed(g, j, s.series(n)))] + [mul(x, a2) for _, x in nu]
        return lag(ALL, j) * one % P, [mul(lag2(ALL, j), y) for y in two]

    def values(s, j, kind, n):
        """The deposit of a helper, or the value of a signer: its terms, plus or less its hand pads."""
        def make():
            one, two = s.terms(j, kind, n)
            place = n if s.drop == "kind" else kind if s.drop == "block in the place" and kind == 2 else (kind, n)
            for a, b in ([(j, l) for l in ACTIVE] if j in HELPERS else [(h, j) for h in HELPERS]) * (s.drop != "hand pads"):
                key = s.g(j).pair[b, a]
                one = (one + (1 if j == a else -1) * obj(field(key, "hand", s.pid, a, b, place, n=len(one)))) % P
                two = [x ^ y for x, y in zip(two, words(key, "hand two", s.pid, a, b, place, n=len(two)))]
            return one, two
        return s.once(("values", j, kind, n), make)

    def kept(s, kind, n):
        """The sums of the deposits, which the coordinator keeps."""
        x = [s.values(j, kind, n) for j in HELPERS]
        return sum(y[0] for y in x) % P, [plus(y) for y in zip(*(y[1] for y in x))]

    def zero(s, i, *label):
        keys = [(1 if i < l else -1, s.g(i).pair[min(i, l), max(i, l)]) for l in ACTIVE if l != i]
        return sum(sign * field(key, "pad", *label)[0] for sign, key in keys), plus(words(key, "pad two", *label)[0] for _, key in keys)

    def score(s, i, b, k):
        """Steps 5 to 7: the latent under the toss, the true score, and the score under its mask."""
        def make():
            label, t = (s.tr, *s.name(b, k), i), s.drawn[i, b, k]
            shell = max(l for l in range(16) if (t["u"] + shift_of(*label)) % M <= BOUND[l])
            tail = rng.uniform(TAILS[shell + 1] if shell < 15 else 0, TAILS[shell])
            t.update(shell=shell, radius=chi.isf(CUT + (1 - CUT) * tail, 257), O=twist(*label), shift=shift_of(*label))
            s.true[i, b, k] = score(part[i], nonce(part[i], t)[1], challenge(s.tr, b, k))
            return (s.true[i, b, k] - s.g(i).rho(i, s.attempt(b, k))) % 2**13
        return s.once(("score", i, b, k), make)

    def public(s, i, b, k, o, bits_):
        label = (s.tr, *s.name(b, k), i)
        return dict(c=challenge(s.tr, b, k), shift=shift_of(*label), O=whole(*label), B=BI, view=(s.tr, b, k, bits_), o=o, chi=bits_, coin=s.attempt(b, k),
                    half=round(SCALE * (BI / UNIT)**2 / 2 / STEP), tol=int(SCALE * (margin(B) - 0.001 * B) / STEP))

    def step(s, i, b, now, then):
        if i not in s.C and s.turn.get((i, b)) != now:
            raise Refused("a step out of order")
        s.turn[i, b] = then

    def take(s, b):
        """The start of step 8: each signer tests the series and marks it. With the rule left out the mark comes only with the proof."""
        for i in ACTIVE:
            if i not in s.C and b // s.m in s.spent[i]:
                raise Refused("the series is spent")
            s.spent[i] |= set() if s.drop == "one act" else {b // s.m}
            s.step(i, b, None, "prove")

    def prove(s, i, b, k, says=None, move=0):
        """The rest of step 8. A cheater may claim the score says, or move its score and make up for it in chi."""
        n, o = b // s.m, s.score(i, b, k)
        s.step(i, b, "prove", "open")
        s.spent[i].add(n)
        r, rho, value = s.masks(0, i, n, i), s.g(i).rho(i, s.attempt(b, k)), s.true[i, b, k] if says is None else says
        sums, held, o = r[CUTS[1]:], (rho - move) % 2**13, (value + move - rho) % 2**13
        pub = s.public(i, b, k, o, [int(x % 2) ^ held >> l & 1 for l, x in enumerate(sums)])
        x = witness(i, part[i], s.drawn[i, b, k], value, pub)
        x[PLACE["parity"]], x[PLACE["carry"]] = sums // 2, [(o + held - value) // 2**13]
        v, fm = x - CENTRE + r[:CUTS[0]], r[CUTS[0]:CUTS[1]]
        h = first_coin(s.series(n), i, pub, v, ())
        X, _, _, _, sent = fold(*claim(x, part[i]["kappa"], sums, fm[20], pub, field(h, n=37)), h, fm)
        s.turn[i, b, "sent"] = m = dict(o=o, chi=pub["chi"], salt=s.leaf[i, b, k][0], v=list(v), sent=sent, x=X)
        return m

    def check(s, run, p, r, rk):
        """The check value of the proof of p at the masks r and rk. It is affine in them."""
        m, (a, fm, sums) = run["proofs"][p], np.split(r, CUTS)[:3]
        pub = s.public(p, run["b"], run["k"], m["o"], m["chi"])
        h = first_coin(s.series(run["n"]), p, pub, obj(m["v"]), ())
        X, Y, Z, h, _ = fold(*claim(obj(m["v"]) + CENTRE - a, s.kappa[p] - rk, sums, fm[20], pub, field(h, n=37)), h, fm, m["sent"])
        return (field(h, m["x"])[0] * (X - m["x"]) + m["x"] * Y - Z) % P

    def weigh(s, run, get):
        """The weights of the view, applied to the lists that get(kind, number) gives."""
        (pool, pool2), (x, x2), out = get(0, 0), get(1, run["n"]), 0
        for t, p in enumerate(ACTIVE):
            low = s.once(("low", run["vw"], p), lambda: s.check(run, p, obj([0] * EACH), obj([0] * 128)))
            out += run["gamma"][p] * (s.check(run, p, x[EACH * t:EACH * t + EACH], pool[1 + 128 * t:129 + 128 * t]) - low + low * pool[0])
        return out % P, get(2, run["b"])[1][run["k"]] ^ x2[0] ^ mul(run["chi"], pool2[0])

    def proofs(s, b, k=0, **lie):
        run = dict(b=b, k=k, n=b // s.m, proofs={i: s.prove(i, b, k, **(lie if i == 1 else {})) for i in ACTIVE})
        run.update(vw=H("view", s.tr, b, k, run["proofs"]), chi=plus(number(m["chi"]) << 13 * (p - 1) for p, m in run["proofs"].items()))
        return run | dict(gamma=dict(zip(ACTIVE, field(run["vw"], n=3))))

    def opened(s, run):
        """Step 9. Gives the run with the sums e and e' that the coordinator forms."""
        b, (e, e2) = run["b"], s.weigh(run, s.kept)
        for i in ACTIVE:
            s.step(i, b, "open", "answer")
            if i not in s.C and not (run["proofs"][i] == s.turn[i, b, "sent"] and all(
                    H("leaf", s.pid, (p, b, run["k"]), (m["salt"], m["v"][:258])) == s.roots[p, b, run["k"]] and all(abs(x) < y for x, y in zip(m["v"], G.range))
                    and len(m["chi"]) == 13 and set(m["chi"]) <= {0, 1} and 0 <= m["o"] < 2**13 for p, m in run["proofs"].items())):
                raise Refused("a test of step 9")
            (one, two), (a, a2), (pad, pad2) = s.weigh(run, lambda *x: s.values(i, *x)), s.screen(i, run["n"]), s.zero(i, run["vw"], "open")
            e, e2 = (e + one - lag(ACTIVE, i) * a + pad) % P, e2 ^ two ^ mul(lag2(ACTIVE, i), a2) ^ pad2
        return run | dict(e=e, e2=e2)

    def keys(s, i, last):
        label = 0 if s.drop == "view in the keys" else last
        return field(s.g(i).own[i], "key", label)[0], words(s.g(i).own[i], "key two", label)[0]

    def lock(s, last, i, keys): return words("lock", last, i, keys[:1] if s.drop == "second field" else keys)[0]

    def answered(s, run, e=None, e2=None):
        """Step 10 on the sums that the coordinator returns. Gives the run with the sums toward each signer and the locked responses."""
        e, e2, n = run["e"] if e is None else e % P, run["e2"] if e2 is None else e2, run["n"]
        last, (x, x2) = H("view two", run["vw"], e, e2), s.kept(1, n)
        sums, locked = {i: [x[3 * EACH + i - 1], x2[i]] for i in ACTIVE}, {}
        for l in ACTIVE:
            s.step(l, run["b"], "answer", "done")
            key, (y, y2) = s.keys(l, last), s.values(l, 1, n)
            for i in ACTIVE:
                (nu, nu2), (pad, pad2) = s.factor(l, n, i), s.zero(l, last, i)
                sums[i][0] = (sums[i][0] + e * lag(ACTIVE, l) * nu + y[3 * EACH + i - 1] + (i == l) * key[0] + pad) % P
                sums[i][1] ^= mul(e2, mul(lag2(ACTIVE, l), nu2)) ^ y2[i] ^ (i == l) * key[1] ^ pad2
            s.response[l, run["b"]] = words(rng.bytes(32))[0]
            locked[l] = s.response[l, run["b"]] ^ s.lock(last, l, key)
        return run | dict(last=last, sums={i: tuple(y) for i, y in sums.items()}, locked=locked)

    def call(s, b, reply=lambda run: {}, **lie):
        s.take(b)
        run = s.opened(s.proofs(b, **lie))
        return s.answered(run, **reply(run))

    def delta(s, run):
        """The check value, as cheater 1 forms it from its own masks. The other proofs are true."""
        return run["gamma"][1] * s.check(run, 1, s.masks(0, 1, run["n"], 1) % P, s.V.kappa_mask(0, 1, s.pid)) % P

    def left(s, run): return (run["sums"][1][0] - s.keys(1, run["last"])[0]) % P  # the sum toward cheater 1, less its key

    def opens(s, run, keys=None):
        """A judge: the responses of all honest signers show under these keys, or under the sums."""
        return all(run["locked"][i] ^ s.lock(run["last"], i, (keys or run["sums"])[i]) == s.response[i, run["b"]] for i in ACTIVE if i not in s.C)

    def false(s, run, keys=None):
        """A judge: they show, and the score that signer 1 sent lies over two nats above its true score."""
        return s.opens(run, keys) and STEP * (centred(run["proofs"][1]["o"] + G.rho(1, s.attempt(run["b"], run["k"]))) - s.true[1, run["b"], run["k"]]) > 2


secret, part = keygen()
TWO = (1, 2)


def clear(drop):
    s = Pool("screen", TWO, drop).ready()
    return s.false(s.call(0, lambda run: dict(e=0), says=LIE))


def own_key(drop):
    s = Pool("factors", TWO, drop).ready()
    run = s.call(0, says=LIE)
    return s.false(run, {3: ((run["sums"][3][0] - s.left(run)) % P, run["sums"][3][1])})


def lies(s, lam, blocks):
    """With the blind the coordinator takes blind times check value off e."""
    return all(s.false(s.call(b, lambda run: dict(e=run["e"] - lam * s.delta(run)), says=LIE)) for b in blocks)


def two_series(drop):
    """A lie on the true e shows factor times blind times check value, and true proofs on e + 1 show the factor."""
    s = Pool("two series", TWO, drop, 4).ready()
    one, two = s.call(0, says=LIE), s.call(1, lambda run: dict(e=run["e"] + 1))
    return lies(s, s.left(one) * inv(s.left(two) * s.delta(one)), (2, 3))


def bare(drop):
    s = Pool("hand pads", TWO, drop).ready()
    point_ = s.values(4, 1, 0)[0][2 * EACH:2 * EACH + 257] * inv(s.values(4, 0, 0)[0][0])
    mask = at_zero({1: s.masks(1, 3, 0, 1)[:257], 2: s.masks(2, 3, 0, 2)[:257], 4: point_})
    s.take(0)
    return not any((obj(s.proofs(0)["proofs"][3]["v"][:257]) - mask - s.drawn[3, 0, 0]["a"]) % P)


def chosen(drop):
    """The coordinator tries polynomials through the point of the honest signer, until the shift puts cheater 1 into shell 13, which a fair toss allows once in 2^17."""
    s = Pool("echo", TWO, drop)
    lines = ([wish, (s.tau[3] - wish) * inv(3) % P, 0] for wish in count())
    s.ready(next(x for x in lines if (s.drawn[1, 0, 0]["u"] + shift_of(s.turn_of(x), 0, 0, 1)) % M <= BOUND[13]))
    return s.opens(s.call(0)) and s.drawn[1, 0, 0]["shell"] >= 13


def race(drop):
    """Calls on two blocks of one series come side by side, the first with a lie. Both test the series before either has proved."""
    s = Pool("race", TWO, drop, 2, 2).ready()
    s.take(0), s.take(1)
    one, two = s.opened(s.proofs(0, says=LIE)), s.opened(s.proofs(1))
    return lies(s, (one["e"] - two["e"]) * inv(s.delta(one)), (2,))


def free(drop):
    s = Pool("second field", TWO, drop).ready()
    return s.false(s.call(0, move=LIE))


def differences(drop):
    """Attempt k of the first block of twelve series. The guess of an honest score is the sent value less the mean of the twelve."""
    s = Pool("numbers", TWO, drop, 12, 1, 20).ready()
    o = np.array([[s.score(3, b, k) for b in range(12)] for k in range(20)])
    d, true = centred(o - o[:, :1]), np.array([[s.true[3, b, k] for b in range(12)] for k in range(20)])
    error = np.sqrt(((d - d.mean(axis=1, keepdims=True) - (BI / UNIT)**2 / 2 / STEP - true)**2).mean())
    return error < true.std() / 2, "an error of %d steps, where scores have the deviation %d" % (round(error), round(true.std()))


def one_pad(drop):
    """The deposits for attempt 0 of two blocks. Their sum is the blind times a value with 13 unknown bits at each helper, and the four points of the blind have degree two."""
    s = Pool("place", TWO, drop, 2).ready()
    d = {j: mul(s.values(j, 2, 0)[1][0] ^ s.values(j, 2, 1)[1][0], over(lag2(ALL, j))) for j in HELPERS}
    known, phi = {j: packed(s.V, j, s.attempt(0, 0), True) ^ packed(s.V, j, s.attempt(1, 0), True) for j in HELPERS}, {j: lag2((0, *TWO), 0, j) for j in HELPERS}
    lam = {j: wide(s.V, j, "blind", s.pid) for j in TWO}
    c, c4 = plus(mul(lag2((1, 2, 4), j, 5), lam[j]) for j in TWO), mul(lag2((1, 2, 4), 4, 5), d[4])
    gap = lambda w: (lambda y4, y5: mul(d[5], y4) ^ mul(c, mul(y4, y5)) ^ mul(c4, y5))(known[4] ^ mul(phi[4], w), known[5] ^ mul(phi[5], w))
    low = gap(0)
    step = [gap(1 << 26 + l) ^ low for l in range(13)]  # gap is affine in the bits
    fits = [x for x in range(2**13) if plus(y for l, y in enumerate(step) if x >> l & 1) == low]
    if len(fits) != 1:
        return False, "%d values of the bits fit" % len(fits)
    lam[4] = mul(d[4], over(known[4] ^ mul(phi[4], fits[0] << 26)))
    lam = plus(mul(lag2((1, 2, 4), j), y) for j, y in lam.items())
    off = lambda run: number(run["proofs"][1]["chi"]) ^ number(s.masks(0, 1, 0, 1)[CUTS[1]:] % 2) ^ s.V.rho(1, s.attempt(0, 0))
    return lam == wide(G, 0, "blind", s.pid) and s.false(s.call(0, lambda run: dict(e2=run["e2"] ^ mul(lam, off(run))), move=LIE))


def same_number(coin):
    """One cheater at the first place and no message. The pool less series 0, place by place, beside the points of its own masks."""
    def start(drop):
        s = Pool("kind %s" % coin, (1,), drop, coin=coin).ready()
        n = 18 if coin else 257
        d = {j: (s.values(j, 0, 0)[0][:n] - s.values(j, 1, 0)[0][:n]) * inv(lag(ALL, j)) % P for j in HELPERS}
        r, rk = {j: s.masks(j, 1, 0, 1) for j in HELPERS}, {j: np.append(1, s.V.kappa_mask(j, 1, s.pid)) for j in HELPERS}
        lam = {j: d[j][17] * inv(rk[j][17] - r[j][257]) % P if coin else d[j][0] * inv(1 - r[j][0]) % P for j in HELPERS}
        return s, d, r, rk, lam, at_zero({1: shared(s.V, 1, "blind", s.pid), **lam})

    def blind(drop):
        s, *_, lam = start(drop)
        return lam == shared(G, 0, "blind", s.pid)

    def kappa(drop):
        s, d, r, _, lam, _ = start(drop)
        mask = at_zero({1: s.V.kappa_mask(1, 2, s.pid), **{j: d[j][129:] * inv(lam[j]) + r[j][129:257] for j in HELPERS}})
        n = sum((s.kappa[2] - mask - part[2]["kappa"]) % P == 0)
        return n == 128, "%d of 128 coefficients" % n

    def coin_(drop):
        s, d, r, rk, lam, blind_ = start(drop)
        mu = {j: solve(r[j][:256].reshape(16, 16), lam[j] * rk[j][:16] - d[j][:16]) @ obj(range(16)) for j in HELPERS}  # the sums of rows give the points of lambda l_t(z)
        return at_zero({1: s.mu[0][1], **mu}) * inv(blind_) % P == shared(G, 0, "first coin", s.pid, 0)
    return blind, coin_ if coin else kappa


def solve(A, y):
    A = np.concatenate([A, y[:, None]], axis=1) % P
    for t in range(len(A)):
        A[t] = A[t] * inv(A[t, t]) % P
        A = (A - np.outer(A[:, t] * (np.arange(len(A)) != t), A[t])) % P
    return A[:, -1]


def old_keys(drop):
    s = Pool("keys", TWO, drop, 2).ready()
    shown = s.call(0)["sums"]
    return s.false(s.call(1, says=LIE), shown)


def two_opens(copy):
    """A copy of signer 3 from before step 8 proves and opens in a second block of the series."""
    s = Pool("two opens", TWO, None, 2, 2).ready()
    s.take(0)
    one = s.opened(s.proofs(0, says=LIE))
    s.spent[3] -= {0} if copy else set()
    s.take(1)
    return lies(s, (one["e"] - s.opened(s.proofs(1))["e"]) * inv(s.delta(one)), (2,))


def two_answers(copy):
    """Copies of signer 3 from before step 10 answer on e and on e + 1, which shows factor and screen, and then on minus the screen."""
    s = Pool("two answers", TWO, None).ready()
    s.take(0)
    run, again = s.opened(s.proofs(0, says=LIE)), lambda: s.turn.update({(3, 0): "answer"} if copy else {})
    one = s.left(s.answered(run))
    again()
    nu = s.left(s.answered(run, run["e"] + 1)) - one
    again()
    return s.false(s.answered(run, run["e"] - one * inv(nu)))


def play(move, drop):
    globals()["rng"] = np.random.default_rng(7)
    try:
        out = move(drop)
    except Refused as why:
        return False, str(why)
    return out if isinstance(out, tuple) else (bool(out), "")


def say(text, found, wanted):
    print(text, ", ".join("%s%s" % (x, y and " (%s)" % y) for x, y in found), flush=True)
    assert [bool(x) for x, _ in found] == wanted


honest = lambda C: lambda drop: (lambda s: all(s.opens(s.call(b)) for b in (0, 2)))(Pool("true", C, drop, 2, 2).ready())
lie = lambda reply, **x: lambda drop: (lambda s: s.opens(s.call(0, reply, **x)))(Pool("false", TWO, drop).ready())
say("true proofs open all locks with the helpers absent, in two series:", [play(honest(()), None)], [True])
say("signers 1 and 2 are corrupt. The lock of signer 3 opens on a claim of three nats; the same under a shifted e; on a score moved by three nats under a false chi:",
    [play(x, None) for x in (lie(lambda run: {}, says=LIE), lie(lambda run: dict(e=run["e"] + 12345), says=LIE), lie(lambda run: {}, move=LIE))], [False] * 3)
print("Moves, with the rule left out and under all rules")
for drop, text, move in (
        ("screen", "the screen a: the cheaters return e = 0, and a claim of three nats passes", clear),
        ("factors", "the factors: signer 1 reads blind times check value from its own key, then the honest key, and the claim passes", own_key),
        ("series in the factor", "one series for each factor: two series give the blind, and the claim passes in two more", two_series),
        ("hand pads", "hand pads: a bare deposit gives the honest direction, all 257 values", bare),
        ("echo", "the echo of the toss: a true proof passes in a shell of chance 2^-17, on a shift that the cheaters picked", chosen),
        ("one act", "the series is taken in one act: two racing calls give the blind, and the claim passes in another series", race),
        ("second field", "the check in the second field: a score moved by three nats passes under a false chi", free),
        ("numbers", "blocks numbered through the pool: differences of twelve scores under one mask show the honest score", differences),
        ("block in the place", "the block in the place of Y: two deposits of each helper give the second blind, and a false chi passes", one_pad),
        ("kind", "the kind in a place, beside one cheater: the blind shows with no message", same_number(False)[0]),
        ("kind", "the same: kappa of the honest signer 2 shows", same_number(False)[1]),
        ("kind", "the same with a secret coin: the blind shows", same_number(True)[0]),
        ("kind", "the same: the folding coin z of series 0 shows", same_number(True)[1]),
        ("view in the keys", "keys read the view: the keys of a true run open the lock of a false one", old_keys)):
    say("  %s:" % text, [play(move, drop), play(move, None)], [True, False])
print("Outside the model: moves under all rules, with copies of the honest signer and with none")
say("  two Opens in one series give the blind, and the claim passes in another series:", [play(two_opens, True), play(two_opens, False)], [True, False])
say("  two Answers in one series give the screen, and a third one opens the lock on the claim:", [play(two_answers, True), play(two_answers, False)], [True, False])
say("True proofs open all locks with each of the eleven rules left out:", [play(honest(()), x) for x in ("screen", "factors", "series in the factor", "hand pads", "echo", "one act", "second field", "numbers", "block in the place", "kind", "view in the keys")], [True] * 11)
