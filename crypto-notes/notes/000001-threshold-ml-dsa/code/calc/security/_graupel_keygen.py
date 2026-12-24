"""Rounds 23 to 32 of Graupel's key generation on messages, with named rules that a play can drop.

Real: sections 3 and 5 to 7 of specs/graupel-keygen.md, that is the draws of Table 3 with their samplers, the opening
under masks, the upload of rows and of t, dealt points, the four coins, the checks K1 to K6 at their bounds over the
prime of the engine and its cubic extension, pads on the digest, echoes, the stored record and the mark.
Ideal: rounds 0 to 22. An engine hands each party its pair keys and additive shares of the secrets, of the masks, of
17 keys and of their products. It draws the key until the key bit is 1, and sets both bits. Messages are arrays, and
labels, framing, tags and the commitment of round 30 take forms of this file.
Smaller: the table holds the 24 rows under the opening key that lie in its own ring, and the gamma row, under a key sk
of that ring. So there are seven long groups and the tie, and claims on rows at eight primes, while K1 and K2 keep their
bounds. The ring has 60 components as specified, or fewer (_graupel_ring.py), and with one the signing-key row is empty.
Left out: sk^2, the seed rows, the trial block, the loader's test, the test of forms (C3), and the host's store, with
its note before round 24 and its test at the write that no share stands. Form B adds its two echoes alone.
Signing on the key runs on _graupel.py, whose stand-in for the evaluation takes Gamma from the stored gamma row.

A play reads messages and the states of corrupt parties. Engine.secret is for judges.
"""
import copy
import math

from _graupel import *
from _graupel_ring import _chain, _HI, _LO, _intt, _mix, _ntt, njit

PM = 16476570255361
W = np.array([3478207438] + [141967651] * 127, dtype=object)
W_INT, CENTRE = np.array([207] + [8] * 127), 116906
ROWS = [("signing-key", 0, CHAIN)] + [("zero", r, CHAIN) for r in range(3)] + [("lock", r, LOCK) for r in range(20)] + [("gamma", 0, CHAIN)]
GROUPS = [range(0, 4)] + [range(4 + 4 * j, 8 + 4 * j) for j in range(5)] + [range(24, 25)]
TIE, BOUND_LONG, BOUND_TIE = len(GROUPS), 42193**2, 2**75
KG_RULES = {
    "K1": "K1, projections are short", "K4": "K4, digit sums are short and meet the totals",
    "K5": "K5, the lists lie on one polynomial", "K6": "K6, the MAC check",
    "three primes": "the tie lies modulo three primes", "plain masks": "masks of claims on shares stay as drawn",
    "claims coin": "the claims read the third coin", "errors key": "errors come from a key on the digest",
    "small rows": "the coins have keys of their own",
}


def trits(p):
    return next(k for k in range(40) if 3**k >= p)


CLAIMS = [("rows", i) for i in LOCK for _ in range(5)] + [("t", None)] * 6 + [("shares", i) for i in CHAIN for _ in range(10)]
PRIME = [q if i is None else QS[i] for _, i in CLAIMS]
START = np.cumsum([0] + [trits(p) for p in PRIME])
ON_SHARES = len(CLAIMS) - 60


# The field of MAC keys, F_p[Y] / (Y^3 - r). Elements are arrays whose last axis has three entries.
@njit(cache=True)
def _mulmod(a, b, p):
    out = np.empty(a.shape, dtype=np.int64)
    for k in range(len(a)):
        t = np.uint64(np.float64(a[k]) * np.float64(b[k]) / np.float64(p))
        r = np.int64(np.uint64(a[k]) * np.uint64(b[k]) - t * np.uint64(p))
        out[k] = r % p
    return out


class Field:
    def __init__(self, p=PM, r=7):
        self.p, self.r = p, r

    def times(self, a, b):
        a, b = np.broadcast_arrays(np.asarray(a, dtype=np.int64) % self.p, np.asarray(b, dtype=np.int64) % self.p)
        return _mulmod(np.ascontiguousarray(a).ravel(), np.ascontiguousarray(b).ravel(), self.p).reshape(a.shape)

    def mul(self, a, b):
        a, b = np.asarray(a), np.asarray(b)
        m = lambda i, j: self.times(a[..., i], b[..., j])
        return np.stack([m(0, 0) + self.r * (m(1, 2) + m(2, 1)), m(0, 1) + m(1, 0) + self.r * m(2, 2), m(0, 2) + m(1, 1) + m(2, 0)], -1) % self.p

    def total(self, a):
        return np.asarray(a).reshape(-1, 3).astype(object).sum(axis=0).__mod__(self.p).astype(np.int64)

    def element(self, macs):
        """From the products of a key with three values, its product with the element that they form."""
        return self.total(self.mul(macs, np.eye(3, dtype=np.int64)))


F = Field()


@njit(cache=True)
def _small(M, x, p):
    """M x mod p, for entries -1, 0 and 1 and columns of x below 2^44."""
    out = np.zeros((M.shape[0], x.shape[1]), dtype=np.int64)
    for c in range(x.shape[1]):
        for k in range(M.shape[0]):
            s = 0
            for t in range(M.shape[1]):
                s += M[k, t] * x[t, c]
            out[k, c] = s % p
    return out


@njit(cache=True)
def _small_t(M, y, p):
    """The transpose of M times y, mod p."""
    out = np.zeros((y.shape[1], M.shape[1]), dtype=np.int64)
    for k in range(M.shape[0]):
        for c in range(y.shape[1]):
            for t in range(M.shape[1]):
                out[c, t] += M[k, t] * y[k, c]
    return out.T % p


@njit(cache=True)
def _digits(w, count):
    out = np.empty((count, len(w)), dtype=np.int8)
    for t in range(len(w)):
        x = w[t]
        for k in range(count):
            d = (x + 1) % 3 - 1
            out[k, t] = d
            x = (x - d) // 3
    return out


def apply(M, x, p=PM):
    return _small(M, np.ascontiguousarray(np.asarray(x, dtype=np.int64).reshape(M.shape[1], -1)), p).reshape((len(M),) + np.shape(x)[1:])


def joined(digit_sums, p):
    return sum(3**k * int(x) for k, x in enumerate(digit_sums)) % p


def balanced(x, p):
    return _digits(np.array([int(centred(x, p))]), trits(p))[:, 0].astype(np.int64)


# Table 3.
def _error_table():
    with mpmath.workdps(120):
        g = [mpmath.exp(-mpmath.mpf(25 * k * k) / 1296) for k in range(61)]
        mass = [int(mpmath.floor(mpmath.mpf(2)**128 * x / (1 + 2 * mpmath.fsum(g[1:])))) for x in g]
    tail = [sum(mass[k + 1:]) for k in range(60)]
    assert tail[0] == 0x75F84F7E13E28A8466513D7E4328647B and tail[59] == 18475363
    return np.array([t >> 64 for t in tail], dtype=np.uint64), np.array([t & 2**64 - 1 for t in tail], dtype=np.uint64)


_ERROR = _error_table()
STEPS = samplers.noisy_weights("y")[:19]


def wide(stream, first, last, n):
    """Chain(first; last)."""
    return chain(stream, STEPS[:first] + list(last), n)


def row_error(stream, n):
    return _chain(np.frombuffer(stream.read(16 * n), dtype="<u8"), np.ones(1, dtype=np.int64), *_ERROR)


class Layout:
    """Places in the long row: the secrets, the two bits and the bare masks."""

    def __init__(self, R):
        sizes = [("sk", R.n), ("ok", R.n), ("g", 80 * R.c), ("gok", 5 * R.n), ("s", 2816), ("a", 128), ("bits", 2),
                 ("m", 512 * (TIE + 2)), ("m2", 512), ("m3", 512), ("n", int(START[-1])), ("Gamma", 128)]
        ends = np.cumsum([n for _, n in sizes]).tolist()
        self.at = {name: slice(end - n, end) for (name, n), end in zip(sizes, ends)}
        self.size, self.secrets, self.bare = ends[-1], slice(0, self.at["a"].stop), slice(self.at["m"].start, ends[-1])

    def __getitem__(self, name):
        return self.at[name]


class Engine:
    """The ideal rounds 0 to 22 of one run of T of N."""

    def __init__(self, T, N, label, components=6):
        R = self.ring = Ring(components)
        L = self.layout = Layout(R)
        self.T, self.N, self.sid = T, N, seed("sid " + label, 64)
        rng = np.random.default_rng(list(seed("engine " + label, 16)))
        half_sum = lambda n: rng.integers(0, 2, n) - rng.integers(0, 2, n)
        while True:
            s = rng.integers(-4, 5, (11, 256))
            a = block.key_a(s)[:128]
            if 171500 * int(a[0]) + int((a[1:]**2).sum()) <= 82261899999:
                break
        ok, g, sk = half_sum(R.n).reshape(R.c, 256), half_sum(80 * R.c).reshape(5, -1), half_sum(R.n) * (rng.integers(0, 8, R.n) == 0)
        spread = np.zeros((5, R.c, 256), dtype=np.int64)
        spread[:, :, :16] = g.reshape(5, R.c, 16)
        gok = [centred(R.co1(R.ev1(x, 0) * R.ev1(ok, 0) % QS[0], 0), QS[0]) for x in spread]
        row = rng.integers(0, PM, L.size)
        row[:L["bits"].stop] = np.concatenate([sk, ok.ravel(), g.ravel(), np.ravel(gok), s.ravel(), a, [1, 1]]) % PM
        self.shares = deal_rows(F, rng, N, row, rng.integers(0, PM, (16, 3)))
        self.secret = dict(s=s, ok=ok, g=g, sk=sk.reshape(R.c, 256), a=a, e_seed=np.rint(rng.normal(0, 319.27, (3, 240, 256))).astype(np.int64))
        self.pair = {(i, j): seed(f"pair {label} {i} {j}", 32) for i in range(1, N + 1) for j in range(i + 1, N + 1)}
        self.label, self.public = label, Public(R, L, T, N, self.sid)

    def party(self, i, kind=None, **options):
        pairs = {j: self.pair[min(i, j), max(i, j)] for j in range(1, self.N + 1) if j != i}
        return (kind or Maker)(i, self.public, self.shares[i], pairs, seed(f"hk {self.label} {i}", 64), **options)

    def loaded(self, stored):
        """The stored table as signers load it. The stand-in reads Gamma from the gamma row."""
        R, pub = self.ring, self.public
        c1 = pub.halves(stored["seed"])[24]
        phase = crt(R.co((R.ev(stored["rows"][24]) + R.mul(c1, R.ev(self.secret["sk"]))) % MODS)[:, 0, :128])
        gamma = centred((2 * P4 * phase + Q) // (2 * Q), P4).astype(np.int64)
        inside = StandIn(R, dict(self.secret, Gamma=gamma, seed=stored["seed"]))
        return Loaded(R, stored["table"], stored["group"][-64:], inside), gamma


def coin_bytes(omega):
    return np.asarray(omega, dtype="<u8").tobytes()


def digest(dg, *parts):
    return Hash("keygen/digest", dg, *[np.ascontiguousarray(p).tobytes() for p in parts])


class Public:
    """Steps on public values, which all parties compute alike."""

    def __init__(self, R, L, T, N, sid):
        self.R, self.L, self.T, self.N, self.sid, self.memo = R, L, T, N, sid, Memo(12)

    @staticmethod
    def seeds(omega):
        number = lambda n: sum(int(x) * PM**k for k, x in enumerate(omega[:n]))
        return (number(10) % 2**256).to_bytes(32, "little"), (number(12) % 2**512).to_bytes(64, "little")[:32]

    def halves(self, table_seed):
        return self.memo.get_or(("halves", table_seed), lambda: [half(self.R, table_seed, *row) for row in ROWS])

    def phi(self, table_seed, x, gamma):
        """phi_r(x, gamma) of each row, by coefficient."""
        R, L, out = self.R, self.L, []
        key = {name: R.ev(x[L[name]].reshape(R.c, 256), LOCK) for name in ("ok", "sk")}
        for (name, r, primes), c1 in zip(ROWS, self.halves(table_seed)):
            mods = np.array([QS[i] for i in primes]).reshape(-1, 1, 1)
            load = np.zeros((len(primes), R.c, 256), dtype=np.int64)
            if name == "signing-key" and R.c >= 5:
                load[:, :5] = x[L["s"]][:1280].reshape(1, 5, 256) % mods
            elif name == "gamma":
                load[:, 0, :128] = np.asarray(gamma, dtype=np.int64)[None] % mods[:, 0]
            elif name == "lock" and r // 2 % 2:
                load[:] = x[L["gok"]].reshape(5, R.c, 256)[r // 4][None] % mods
            elif name == "lock":
                load[:, :, :16] = x[L["g"]].reshape(5, R.c, 16)[r // 4][None] % mods
            scale = np.array([self.scale(name, r, i) for i in primes]).reshape(-1, 1, 1)
            out.append((load * scale - R.co(R.mul(c1, key["sk" if name == "gamma" else "ok"][:len(primes)], primes), primes)) % mods)
        return out

    @staticmethod
    def scale(name, r, i):
        """The factor of a row's payload at prime number i."""
        den = {"signing-key": q, "gamma": P4}.get(name)
        return ((2 * Q + den) // (2 * den) if den else QP if name == "lock" and i // 3 == r % 2 else 0) % QS[i]

    def image(self, rho, s):
        s = np.asarray(s).reshape(11, 256) % q
        return (times_a(self.memo.get_or(("A", rho), lambda: mldsa.expand_a(rho)), s[:5]) + s[5:]) % q

    def projection(self, omega):
        def make():
            n, shifts = max(4 * self.R.n, 512 * (TIE + 2)), np.arange(0, 8, 2, dtype=np.uint8)
            out = np.empty((512, n), dtype=np.int8)
            for k in range(512):
                two = (np.frombuffer(G("keygen/projection", self.sid, coin_bytes(omega), k).read(n // 4), dtype=np.uint8)[:, None] >> shifts).ravel()
                out[k] = (two & 1) * (1 - 2 * (two >> 1 & 1).astype(np.int8))
            return out
        return self.memo.get_or(("Pi", coin_bytes(omega)), make)

    def transposed(self, c1, u, i):
        """The transpose of the product by c1 (evaluation form), applied to u, summed over the given rows, mod q_i."""
        R = self.R
        p, zetas, f, m7, m7i, m11, m11i = R.at[i]
        star = lambda a: np.concatenate([a[:, :1], (p - a[:, :0:-1]) % p], axis=1)
        total = np.zeros((R.c, 256), dtype=np.int64)
        for c, x in zip(c1, u):
            x = np.ascontiguousarray(star(x.reshape(R.c, 256)))
            _ntt(x, p, zetas)
            _mix(x, m11i, R.b7, 1, p)
            _mix(x, m7i, 1, R.b11, p)
            total = (total + x * c) % p
        _mix(total, m7, 1, R.b11, p)
        _mix(total, m11, R.b7, 1, p)
        _intt(total, p, zetas, f)
        return star(total).ravel()

    def draws(self, omega, c, tie_primes):
        """The weights alpha (by group) and beta of claim c."""
        (kind, i), p, stream = CLAIMS[c], PRIME[c], G("keygen/claim", self.sid, coin_bytes(omega), c)
        if kind != "rows":
            return None, uniform(stream, p, 1536 if kind == "t" else self.R.n)
        groups = [b for b, rows in enumerate(GROUPS) if i in ROWS[rows[0]][2]] + [TIE] * (i < tie_primes)
        return dict(zip(groups, uniform(stream, p, len(groups)).tolist())), uniform(stream, p, 512)

    def claims(self, omega, pi_coin, rho, table_seed, tie_primes):
        """For each claim: its places in the long row, the digits of its weights there, alpha, beta and Pi^T beta."""
        return self.memo.get_or(("claims", coin_bytes(omega), coin_bytes(pi_coin), table_seed, tie_primes),
                                lambda: [self._claim(omega, c, self.projection(pi_coin), rho, table_seed, tie_primes) for c in range(len(CLAIMS))])

    def _claim(self, omega, c, Pi, rho, table_seed, tie_primes):
        R, L, (kind, i), p = self.R, self.L, CLAIMS[c], PRIME[c]
        alpha, beta = self.draws(omega, c, tie_primes)
        if kind == "shares":
            return L["ok"], _digits(centred(beta, p), trits(p)), alpha, beta, None
        if kind == "t":
            star = lambda a: np.concatenate([a[..., :1], -a[..., :0:-1]], axis=-1)
            back = star(intt_q((mldsa.expand_a(rho) * ntt_q(star(beta.reshape(6, 256)))[:, None] % q).sum(axis=0) % q))
            return L["s"], _digits(centred(np.concatenate([back.ravel(), beta]), q), trits(q)), alpha, beta, None
        u, w, halves = _small_t(Pi, beta.reshape(512, 1), p)[:, 0], np.zeros(L.size, dtype=np.int64), self.halves(table_seed)
        under = {"ok": ([], []), "sk": ([], [])}
        for b, a in alpha.items():
            at = L["m"].start + 512 * b
            w[at:at + 512] = a * beta % p
            if b == TIE:
                w[at + 512:at + 1024] = a * beta % p * 2**16 % p
                w[L["Gamma"]] = (w[L["Gamma"]] + a * u[:128] % p * 2**24) % p
                w[L["a"]] = -(a * u[:128] % p) * (W % p).astype(np.int64) % p
                continue
            for n, r in enumerate(GROUPS[b]):
                name, number, primes = ROWS[r]
                x = a * u[n * R.n:(n + 1) * R.n] % p
                for part, value in zip(under["sk" if name == "gamma" else "ok"], (halves[r][primes.index(i)], x)):
                    part.append(value)
                x = -x * self.scale(name, number, i) % p
                if name == "signing-key" and R.c >= 5:
                    w[L["s"].start:L["s"].start + 1280] = x[:1280]
                elif name == "gamma":
                    w[L["Gamma"]] = (w[L["Gamma"]] + x[:128]) % p
                elif name == "lock" and number // 2 % 2:
                    w[L["gok"]].reshape(5, R.n)[number // 4] += x
                elif name == "lock":
                    w[L["g"]].reshape(5, R.c, 16)[number // 4] += x.reshape(R.c, 256)[:, :16]
        for name, (c1, x) in under.items():
            w[L[name]] = self.transposed(c1, x, i)
        return slice(0, L.size), _digits(centred(w, p), trits(p)), alpha, beta, u

    def totals(self, claims, pr, rows, t):
        """The public totals of the claims on rows and on t."""
        out = []
        for (kind, i), p, (_, _, alpha, beta, u) in zip(CLAIMS[:ON_SHARES], PRIME, claims):
            dot = lambda x, y: int((x * (y % p) % p).sum())
            if kind == "t":
                out.append(dot(beta, t.ravel()) % p)
                continue
            c0 = lambda b: np.concatenate([rows[r][ROWS[r][2].index(i)].ravel() for r in GROUPS[b]])
            out.append(sum(a * (dot(beta, pr[b]) - (0 if b == TIE else dot(u[:len(GROUPS[b]) * self.R.n], c0(b)))) for b, a in alpha.items()) % p)
        return out

    def weights(self, omega, count):
        return uniform(G("keygen/forms", self.sid, coin_bytes(omega), 0), PM, 3 * count).reshape(count, 3)

    def form(self, omega, pi_coin, claims, key):
        """The weighted sum of all forms: a coefficient for each place of the long row, and a constant."""
        def make():
            L, Pi, wt = self.L, self.projection(pi_coin), self.weights(omega, 1026 + int(START[-1]))
            c = np.zeros((L.size, 3), dtype=np.int64)
            c[L["bits"]], c[L["m2"]], c[L["m3"]], c[L["n"]] = wt[:2], wt[2:514], wt[514:1026], wt[1026:]
            c[L["m"]] = _small_t(Pi[:, :512 * (TIE + 2)], wt[2:514], PM)
            near = _small_t(Pi[:, :128], wt[514:1026], PM)
            c[L["Gamma"]], c[L["a"]] = near, -near * W_INT[:, None] % PM
            for k, (at, digits, *_) in enumerate(claims):
                c[at] = (c[at] + _small_t(digits, wt[1026 + START[k]:1026 + START[k + 1]], PM)) % PM
            return c, -CENTRE * near[0] % PM
        return self.memo.get_or(("form", coin_bytes(omega), key), make)


def deal_rows(field, rng, N, row, coins):
    """Additive shares of the long row, the coins, 17 keys and the products of values and keys."""
    keys, out = rng.integers(0, field.p, (17, 3)), {i: {} for i in range(1, N + 1)}
    held = dict(row=row, coins=coins, keys=keys, row_mac=field.times(row[:, None], keys[0][None]),
                coin_mac=field.times(coins[:, :, None], keys[1:, None, :]), coin_long=field.times(coins.reshape(48, 1), keys[0][None]))
    for name, value in held.items():
        parts = [rng.integers(0, field.p, value.shape) for _ in range(N - 1)]
        for i, part in enumerate(parts + [(value - sum(parts)) % field.p], 1):
            out[i][name] = part
    return out


def check_share(field, shares, c, less, coins, on_coins=None):
    """The check share of section 6.3. The long row's value has the coefficients c on the masks, and less is its public part
    less the returned value. With on_coins the returned coins enter the long row under these weights, and no small row serves."""
    share = field.total(field.mul(c, shares["row_mac"]))
    if on_coins is not None:
        share = share + field.total(field.mul(on_coins, shares["coin_long"]))
        less = less - field.total(field.times(on_coins, coins[:, None]))
    else:
        for k in range(16):
            share = share + field.element(shares["coin_mac"][k]) - field.mul(coins[3 * k:3 * k + 3], shares["keys"][k + 1])
    return (share + field.mul(less % field.p, shares["keys"][0])) % field.p


def weights_at(points, x, p):
    """Lagrange weights at x for values at the given points."""
    return [math.prod((x - b) * pow(a - b, -1, p) % p for b in points if b != a) % p for a in points]


class Maker:
    """One party of a key generation, from round 23 on. Each round takes the reply to the one before."""

    def __init__(self, i, public, shares, pairs, hk, drop=(), echoes=False, source=None):
        assert set(drop) <= set(KG_RULES), drop
        self.i, self.pub, self.sh, self.pair, self.hk, self.drop = i, public, dict(shares), pairs, hk, frozenset(drop)
        self.echoes, self.source = echoes, source or Source(f"source of maker {i}")
        self.uploads, self.dg, self.stored, self.mark = i <= public.T, public.sid, None, False
        self.tie_primes = 2 if "three primes" in self.drop else 3
        early, self.dither = (PRF(hk, "keygen/" + name, public.sid).read(64) for name in ("early", "dither"))
        self.own = np.zeros(public.L.size, dtype=np.int64)
        if self.uploads:
            self.draw(lambda line, n: PRF(early, "keygen/draw", line, n))

    def draw(self, stream):
        """Lines 1 to 6 of Table 3 and steps 1 and 2 of round 23."""
        L, own = self.pub.L, self.own
        own[L.secrets] = wide(stream(1, 0), 12, [5018819977], L.secrets.stop)
        nu = wide(stream(2, 0), 19, [650 * 2**43], 128).astype(object)
        own[L["Gamma"]] = ((2**30 * W * own[L["a"]].astype(object) + nu + 2**53) >> 54).astype(np.int64)
        own[L["m"]] = np.concatenate([wide(stream(3, b), 3, [60, 6], 512) for b in range(TIE)]
                                     + [wide(stream(4, 0), 6, [6962], 512), wide(stream(4, 1), 5, [6747], 512)])
        own[L["m2"]], own[L["m3"]] = wide(stream(5, 0), 9, [5764803], 512), wide(stream(5, 1), 10, [49407927], 512)
        n = own[L["n"]]
        for c, p in enumerate(PRIME):
            at = slice(START[c], START[c + 1])
            n[at] = wide(stream(6, c), 12, [5018819977], trits(p))
            if c < ON_SHARES or "plain masks" in self.drop:
                n[at] -= balanced(joined(n[at], p), p)

    def clone(self):
        twin = copy.copy(self)
        twin.sh = dict(self.sh)
        return twin

    def check(self, rule, holds):
        if not holds and rule not in self.drop:
            raise Refuse(rule)

    def zero_share(self, label, n):
        total = np.zeros(n, dtype=np.int64)
        for j, k in self.pair.items():
            u = uniform(PRF(k, "keygen/" + label, min(self.i, j), max(self.i, j), self.dg), PM, n)
            total = (total + (u if self.i < j else -u)) % PM
        return total

    def padded(self, number, values):
        return (values + self.zero_share(f"late {number}", len(values))) % PM

    def tags(self, name, view):
        return {j: PRF(k, "keygen/echo", self.pub.sid, name, self.i, j, view).read(32) for j, k in self.pair.items()}

    def test_tags(self, name, view, got):
        if any(got.get(j) != PRF(k, "keygen/echo", self.pub.sid, name, j, self.i, view).read(32) for j, k in self.pair.items()):
            raise Refuse("echo " + name)

    def coin(self, k):
        return self.sh["coins"][4 * k - 4:4 * k].ravel()

    def round23(self):
        return dict(padded=self.padded(23, np.concatenate([self.sh["row"] - self.own, self.coin(1)]) % PM))

    def echo(self, name):
        """Rounds 23a and 25a of form B (proofs/resets-graupel.md, section 6)."""
        return dict(tags=self.tags(name, self.dg))

    def take23(self, reply):
        L, pub, opened = self.pub.L, self.pub, reply["sum"]
        if (opened[L["bits"]] != 1).any():
            raise Refuse("bits")
        self.dg, self.o, self.omega = digest(self.dg, opened), centred(opened[L.secrets], PM), {1: opened[L.size:]}
        self.rho, self.seed = pub.seeds(self.omega[1])
        self.gamma0 = ((W * self.o[L["a"]].astype(object) + 2**23) >> 24).astype(np.int64)
        self.move = np.zeros(L.size, dtype=np.int64)  # a shared value is its mask plus this public move
        self.move[L.bare] = -opened[L.bare]
        self.move[L["Gamma"]] += self.gamma0
        self.value = (self.sh["row"] + (self.move if self.i == 1 else 0)) % PM

    def errors(self):
        key = self.source(64) if "errors key" in self.drop else PRF(self.dither, "keygen/errors", self.dg).read(64)
        return [row_error(PRF(key, "keygen/draw", 7, r), self.pub.R.n).reshape(-1, 256) for r in range(len(ROWS))]

    def stream(self, name, dealer, receiver):
        key = self.pair[receiver if self.i == dealer else dealer]
        s = PRF(key, "keygen/" + name, self.pub.sid, dealer, receiver, self.dg)
        return np.array([uniform(s, p, self.pub.R.n + 60) for p in QS[:6]])

    def following(self, j):
        return [(j - 1 + k) % self.pub.N + 1 for k in range(1, self.pub.T)]

    def round24(self, tags=None):
        pub, L = self.pub, self.pub.L
        if not self.uploads:
            return {}
        if self.echoes:
            self.test_tags("upload", self.dg, tags)
        self.e = self.errors()
        bare = pub.memo.get_or(("own phi", self.seed, self.own.tobytes()), lambda: pub.phi(self.seed, self.own, self.own[L["Gamma"]]))
        rows = [(x + e[None]) % np.array([QS[i] for i in r[2]]).reshape(-1, 1, 1) for x, e, r in zip(bare, self.e, ROWS)]
        n = self.own[L["n"]]
        masks = [sum(3**k * int(x) for k, x in enumerate(n[START[c]:START[c + 1]])) for c in range(ON_SHARES, len(CLAIMS))]
        at, values = [0] + self.following(self.i), [np.concatenate([self.own[L["ok"]][None] % MODS[:, 0], rns(masks)], axis=1)]
        values += [self.stream("point", self.i, j) for j in at[1:]]
        point = lambda x: np.array([sum(w * v[k] % p for w, v in zip(weights_at(at, x, p), values)) % p for k, p in enumerate(QS[:6])])
        self.own_point = point(self.i)
        far = [j for j in self.pair if j not in at]
        return dict(rows=rows, t=pub.image(self.rho, self.own[L["s"]]),
                    points={j: (point(j) + self.stream("encrypt", self.i, j)) % MODS[:, 0] for j in far})

    def round25(self, reply):
        pub, L, n = self.pub, self.pub.L, self.pub.R.n
        f = 0
        for j in range(1, pub.T + 1):
            f = f + (self.own_point if j == self.i else self.stream("point", j, self.i) if self.i in self.following(j)
                     else reply["points"][j] - self.stream("encrypt", j, self.i))
        self.f, self.fn = (f % MODS[:, 0])[:, :n], (f % MODS[:, 0])[:, n:]
        self.ok = (self.f + self.o[L["ok"]][None]) % MODS[:, 0]
        self.dg = digest(self.dg, *reply["rows"], reply["t"])
        base = pub.memo.get_or(("phi", self.seed, self.o.tobytes()), lambda: pub.phi(self.seed, self.o, self.gamma0))
        self.rows = [(x + y) % np.array([QS[i] for i in r[2]]).reshape(-1, 1, 1) for x, y, r in zip(base, reply["rows"], ROWS)]
        self.t = (pub.image(self.rho, self.o[L["s"]]) + reply["t"]) % q
        return dict(padded=self.padded(25, self.coin(2)))

    def take25(self, reply):
        self.dg, self.omega = digest(self.dg, reply["sum"]), {**self.omega, 2: reply["sum"]}

    def tie(self, gamma, a):
        return (2**24 * gamma.astype(object) - W * a.astype(object))

    def projections(self, Pi):
        L, own = self.pub.L, self.own
        m = own[L["m"]].reshape(-1, 512)
        out = [centred(apply(Pi[:, :len(rows) * self.pub.R.n], np.concatenate([self.e[r].ravel() for r in rows])), PM) + m[b]
               for b, rows in enumerate(GROUPS)]
        return out + [Pi[:, :128].astype(object) @ self.tie(own[L["Gamma"]], own[L["a"]]) + m[TIE] + 2**16 * m[TIE + 1]]

    def round26(self, tags=None):
        L, Pi, out = self.pub.L, self.pub.projection(self.omega[2]), {}
        if self.uploads:
            if self.echoes:
                self.test_tags("project", self.dg, tags)
            pr = self.projections(Pi)
            if any(not -2**(w - 1) <= x.min() <= x.max() < 2**(w - 1) for x, w in zip(pr, [16] * TIE + [38])):
                raise Refuse("own widths")
            out["pr"] = np.array(pr, dtype=np.int64)
        v = self.value
        u = v[L["Gamma"]] - W_INT * v[L["a"]] - (self.i == 1) * CENTRE * (np.arange(128) == 0)
        both = np.concatenate([apply(Pi[:, :512 * (TIE + 2)], v[L["m"]]) + v[L["m2"]], apply(Pi[:, :128], u % PM) + v[L["m3"]]])
        return dict(out, padded=self.padded(26, both % PM))

    def round27(self, reply):
        T, L, Pi = self.pub.T, self.pub.L, self.pub.projection(self.omega[2])
        self.dg, self.lengths, self.pr = digest(self.dg, reply["pr"], reply["sum"]), reply["sum"], reply["pr"].copy()
        self.pr[TIE] += (Pi[:, :128].astype(object) @ self.tie(self.gamma0, self.o[L["a"]])).astype(np.int64)
        norm = lambda x: 128 * sum(int(v)**2 for v in x)
        self.check("K1", all(norm(x) <= 88 * T * (BOUND_TIE if b == TIE else BOUND_LONG) for b, x in enumerate(self.pr)))
        self.check("K2", norm(centred(self.lengths[:512], PM)) <= 88 * T * 2**63)
        self.check("K3", norm(centred(self.lengths[512:], PM)) <= 88 * T * 2**69)
        return dict(padded=self.padded(27, self.coin(3)))

    def round28(self, reply):
        self.dg, self.omega = digest(self.dg, reply["sum"]), {**self.omega, 3: reply["sum"]}
        self.claims = self.pub.claims(self.omega[2 if "claims coin" in self.drop else 3], self.omega[2], self.rho, self.seed, self.tie_primes)
        sums = np.concatenate([apply(digits, self.value[at]) for at, digits, *_ in self.claims]) + self.value[self.pub.L["n"]]
        return dict(padded=self.padded(28, sums % PM), tags=self.tags("weights", self.dg))

    def round29(self, reply):
        self.test_tags("weights", self.dg, reply["tags"])
        self.dg, self.sums = digest(self.dg, reply["sum"]), reply["sum"]
        J = centred(self.sums, PM)
        self.join = [joined(J[START[c]:START[c + 1]], p) for c, p in enumerate(PRIME)]
        self.check("K4", all(int(x)**2 <= 183 * 2**70 * self.pub.T for x in J)
                   and self.join[:ON_SHARES] == self.pub.totals(self.claims, self.pr, self.rows, self.t))
        y = [(int((self.claims[c][3] * self.f[CLAIMS[c][1]] % PRIME[c]).sum()) + int(self.fn[CLAIMS[c][1], c - ON_SHARES])) % PRIME[c]
             for c in range(ON_SHARES, len(CLAIMS))]
        self.listed = np.array(y)
        return dict(padded=self.padded(29, self.coin(4)), listed=self.listed)

    def at_zero(self):
        """The values at 0 that K5 takes from the digit sums."""
        o = self.o[self.pub.L["ok"]]
        return [(self.join[c] - int((self.claims[c][3] * (o % PRIME[c]) % PRIME[c]).sum())) % PRIME[c] for c in range(ON_SHARES, len(CLAIMS))]

    def round30(self, reply):
        pub, lists = self.pub, reply["listed"]
        if (lists[self.i] != self.listed).any():
            raise Refuse("own entry")
        self.dg, self.omega = digest(self.dg, reply["sum"], *[lists[j] for j in sorted(lists)]), {**self.omega, 4: reply["sum"]}
        points, first = {0: self.at_zero(), **lists}, list(range(pub.T))
        fits = all(sum(w * int(points[a][k]) for w, a in zip(weights_at(first, x, PRIME[c]), first)) % PRIME[c] == points[x][k]
                   for k, c in enumerate(range(ON_SHARES, len(CLAIMS))) for x in range(pub.T, pub.N + 1))
        self.check("K5", fits)
        c, constant = pub.form(self.omega[4], self.omega[2], self.claims, (self.seed, coin_bytes(self.omega[3]), self.drop))
        returned = np.concatenate([[1, 1], self.lengths, self.sums])
        wt = pub.weights(self.omega[4], len(returned) + 48)
        less = (F.total(F.times(c, self.move[:, None])) + constant - F.total(F.times(wt[:len(returned)], returned[:, None]))) % PM
        coins = np.concatenate([self.omega[k] for k in (1, 2, 3, 4)])
        share = check_share(F, self.sh, c, less, coins, wt[-48:] if "small rows" in self.drop else None)
        self.delta = (share + self.zero_share("check", 3)) % PM
        self.rnd = PRF(self.dither, "keygen/check-rnd", self.dg, self.delta.tobytes()).read(32)
        return dict(listed=G("keygen/commit", pub.sid, self.i, self.delta.tobytes(), self.rnd).read(64), tags=self.tags("key-commit", self.dg))

    def round31(self, reply):
        self.test_tags("key-commit", self.dg, reply["tags"])
        self.cms = reply["listed"]
        if self.cms[self.i] != G("keygen/commit", self.pub.sid, self.i, self.delta.tobytes(), self.rnd).read(64):
            raise Refuse("own entry")
        self.dg = Hash("keygen/digest", self.dg, *[self.cms[j] for j in sorted(self.cms)])
        return dict(listed=(self.delta, self.rnd), tags=self.tags("key-open", self.dg))

    def round32(self, reply):
        pub, opened = self.pub, reply["listed"]
        self.test_tags("key-open", self.dg, reply["tags"])
        if any(G("keygen/commit", pub.sid, j, d.tobytes(), r).read(64) != self.cms[j] for j, (d, r) in opened.items()):
            raise Refuse("opening")
        self.check("K6", not F.total([d for d, _ in opened.values()]).any())
        handle = digest(self.dg, *[opened[j][0] for j in sorted(opened)])
        data = [b"".join(pack(x[k], QS[i]) for k, i in enumerate(r[2])) for x, r in zip(self.rows, ROWS)]
        pk = mldsa.pk_encode(self.rho, mldsa.power2round(self.t)[0])
        group = handle + bytes([pub.T, pub.N]) + pk + table.table_hash(self.seed + b"".join(data))
        pairs = [PRF(self.pair[j], "stored", pub.sid, min(self.i, j), max(self.i, j)).read(32) if j != self.i else bytes(32)
                 for j in range(1, pub.N + 1)]
        share = pack_q(self.ok)
        ck = PRF(self.hk, "coin-key", handle, Hash("record", share, b"".join(pairs))).read(32)
        self.stored = dict(group=group, i=self.i, share=share, pair=pairs, ck=ck, pk=pk, t=self.t, seed=self.seed,
                           rows=self.rows, table=self.seed + b"".join(data[:24]))
        return dict(tags=self.tags("stored", Hash("key", group)))

    def finish(self, reply):
        self.test_tags("stored", Hash("key", self.stored["group"]), reply["tags"])
        self.mark = True


def replies(sent):
    """What an honest coordinator returns to each party: sums, lists, and the tags and points addressed to it."""
    common = {}
    for field, name in (("padded", "sum"), ("pr", "pr"), ("t", "t")):
        parts = [m[field] for m in sent.values() if field in m]
        if parts:
            common[name] = {"padded": lambda x: x % PM, "pr": lambda x: x, "t": lambda x: x % q}[field](sum(parts))
    rows = [m["rows"] for m in sent.values() if "rows" in m]
    if rows:
        common["rows"] = [sum(x) % np.array([QS[i] for i in r[2]]).reshape(-1, 1, 1) for x, r in zip(zip(*rows), ROWS)]
    if all("listed" in m for m in sent.values()):
        common["listed"] = {j: m["listed"] for j, m in sent.items()}
    private = lambda field, i: {j: m[field][i] for j, m in sent.items() if i in m.get(field, {})}
    return {i: dict(common, tags=private("tags", i), points=private("points", i)) for i in sent}


def run(parties, on_sent=None, on_replies=None, keep=None, last=33):
    """Rounds 23 to 32 and the last tags. on_sent(round, messages) and on_replies(round, replies) may change their second
    argument. keep maps a round to a dict, which receives copies of the parties taken before the reply to this round.
    Gives the messages and replies by round. A refusal raises Refuse."""
    log = {}

    def step(number, sent):
        if on_sent:
            on_sent(number, sent)
        back = replies(sent)
        if on_replies:
            on_replies(number, back)
        if keep and number in keep:
            keep[number].update({i: p.clone() for i, p in parties.items()})
        log[number] = (sent, back)
        return back

    back = step(23, {i: p.round23() for i, p in parties.items()})
    for number in range(24, last):
        if number in (24, 26):
            for i, p in parties.items():
                (p.take23 if number == 24 else p.take25)(back[i])
            name = "upload" if number == 24 else "project"
            tags = step(name, {i: p.echo(name) if p.echoes else {} for i, p in parties.items()})
            back = step(number, {i: getattr(p, f"round{number}")(tags[i]["tags"]) for i, p in parties.items()})
        else:
            back = step(number, {i: getattr(p, f"round{number}")(back[i]) for i, p in parties.items()})
    if last == 33:
        for i, p in parties.items():
            p.finish(back[i])
    return log


def outcome(*args, **options):
    """The check at which a run ends, or None if all parties store and mark."""
    try:
        run(*args, **options)
    except Refuse as refused:
        return str(refused)


def signers(engine, parties, S, **options):
    """Signers of _graupel.py on the stored records, their coordinator, and the Gamma of the stored table."""
    loaded, gamma = engine.loaded(parties[S[0]].stored)
    return {i: Party(parties[i].stored, loaded, **options) for i in S}, Coordinator(parties[S[0]].stored["group"]), gamma
