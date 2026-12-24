"""Seeded Graupel on messages: points, tags, cookies, the checked opening, batches and builds, with named rules to drop.

Real: the openings, steps and checks of seeded Graupel in the form with a coordinator, FIPS 204's
key and verifier, Graupel's block from step 2 on, its test, window, widths, filters and pick modulo 16,381. Parties are
functions of their keys, their approvals and the request.
Ideal: the residues of a block are uniform, and a stand-in encrypts the plaintexts in ring-LWE ciphertexts of degree 256 on
the six primes, with no security and no read-out. The noise test is a coin on the block's name. Streams of seeds are
generators on a hash of seed and label, the sampler's table has 62 bits, and HMAC stands for KMAC and for signatures.
Left out: loaders and check A0, byte encodings, slices, several attempts at once, the checked claim on z and the cap of a
batch. kd hashes the run, the key, the corrections, the engine and J, mu and bid come from a Request that all roles trust, and each taken value has a cookie of its own.
A Group holds all keys. A play reads messages, public values and the keys of corrupt roles. The field secret, plain and
the counts of false values are for the stand-in and for judges.
"""
import hmac
import itertools
from functools import lru_cache

from numba import njit

from _graupel import *
from _graupel_clear import attempts, residues

PW, RING, N = 16381, Ring(1), 256
RULES = {
    "sender": "a tag names its sender", "receiver": "a tag names its receiver", "count": "a value needs T - 1 tags, not e",
    "parties": "the coordinator's tag does not count", "approval": "a party takes nothing before it approves",
    "set": "each stream of a seed names its set", "claim": "the forms hash the claim", "failed": "earlier attempts fail on taken values",
    "context": "the context is kd", "digest": "draws name the digest of the ciphertexts",
    "signed": "points of a resharing are signed", "task": "the polynomial of a resharing names the task",
}


def digest(*parts):
    h = hashlib.shake_256()
    for x in parts:
        if isinstance(x, np.ndarray):
            x = x.tobytes() if x.dtype != object else repr(x.tolist()).encode()
        elif isinstance(x, tuple):
            x = digest(*x)
        x = x if isinstance(x, bytes) else str(x).encode()
        h.update(len(x).to_bytes(4, "little") + x)
    return h.digest(32)


def rng_of(*parts):
    return np.random.default_rng(int.from_bytes(digest(*parts), "little"))


def mac(key, *parts):
    return hmac.digest(key, digest(*parts), "sha256")[:24]


def prime_above(x):
    return next(y for y in itertools.count(x + 1) if all(y % k for k in range(2, int(y**0.5) + 1)))


# The ring of degree 256, on arrays (6, rows, 256).
def lift(a):
    return np.asarray(a, dtype=np.int64)[None] % MODS


def ev(a):
    return np.array([RING.ntt_rows(a[i], i) for i in CHAIN])


def fractions(e):
    """Values over Q as fractions of 2^64, from evaluation form."""
    a = np.array([RING.intt_rows(e[i], i) for i in CHAIN])
    p = MODS.astype(np.uint64)
    y = RING.mul(a, np.array([pow(Q // x, -1, x) for x in QS[:6]]).reshape(6, 1, 1)).astype(np.uint64) << np.uint64(32)
    return (((y // p) << np.uint64(32)) + ((y % p) << np.uint64(32)) // p).sum(axis=0, dtype=np.uint64)


def times(c, v):
    return intt_q(ntt_q(v) * ntt_q(c) % q)


# The sampler of Graupel's section 10.
TABLE = np.array([sum(samplers.MU[abs(k)] if k else 2**128 - 2 * sum(samplers.MU[1:]) for k in range(-155, x + 1)) - 1 >> 66
                  for x in range(-155, 156)], dtype=np.int64)
WIDTH = {use: (params.NOISY[use][1], np.array(samplers.noisy_weights(use), dtype=np.int64)) for use in ("y", "y-prime", "v")}
EDGE = 155 * int(WIDTH["v"][1].sum())


@njit(cache=True)
def _sums(s, n, w, table, guide):
    out, a, b, c, d = np.empty(n, np.int64), s[0], s[1], s[2], s[3]
    for i in range(n):
        t = 0
        for j in range(20):
            x = b * np.uint64(5)
            r, y = ((x << np.uint64(7)) | (x >> np.uint64(57))) * np.uint64(9), b << np.uint64(17)
            c ^= a
            d ^= b
            b ^= c
            a ^= d
            c ^= y
            d = (d << np.uint64(45)) | (d >> np.uint64(19))
            u = np.int64(r >> np.uint64(2))
            k = guide[u >> 50]
            while table[k] < u:
                k += 1
            t += w[j] * (k - 155)
        out[i] = t
    return out


def round_q(phase, k, noise):
    lo = (phase & np.uint64(2**32 - 1)) * np.uint64(q)
    hi = (phase >> np.uint64(32)) * np.uint64(q) + (lo >> np.uint64(32))
    rest = (((hi & np.uint64(2**32 - 1)) << np.uint64(32)) | (lo & np.uint64(2**32 - 1))) >> np.uint64(64 - k)
    return ((hi >> np.uint64(32)).astype(np.int64) + ((rest.astype(np.int64) + noise + (1 << k - 1)) >> k)) % q


def round_to(phase, m, noise):
    return np.array([(((int(phase) * m >> 9) + int(noise) + (1 << 54)) >> 55) % m], dtype=object)


def rd(w):
    return (2 * PW * (w % q) + q) // (2 * q) % PW


@njit(cache=True)
def _scores(table, w, cost):
    out = np.empty(table.shape[0], np.int64)
    for k in range(table.shape[0]):
        t = 0
        for i in range(table.shape[1]):
            t += cost[table[k, i] + w[i]]
        out[k] = t
    return out


class Program:
    """What one evaluator identifier must fix. A subclass is another build."""

    ciphertexts, step, table = 0, 1, TABLE

    def __init__(self):
        self.guide = np.searchsorted(self.table, np.arange(1 << 12, dtype=np.int64) << 50)

    def noise(self, use, n, *label):
        return _sums(np.frombuffer(digest(*label), dtype=np.uint64), n, WIDTH[use][1], self.table, self.guide)

    def product(self, c, s):
        return times(c, s)


TRUE = Program()


# Polynomials through points.
def cover(n, e, f):
    left, out, sets = set(itertools.combinations(range(1, n + 1), f)), [], list(itertools.combinations(range(1, n + 1), e))
    while left:
        out.append(max(sets, key=lambda B: sum(s in left for s in itertools.combinations(B, f))))
        left -= set(itertools.combinations(out[-1], f))
    return sorted(out)


@lru_cache(None)
def g_at(B, i, m):
    r = 1
    for b in B:
        r = r * (b - i) * pow(b, -1, m) % m
    return r


@lru_cache(None)
def weights(S, x, m):
    out = []
    for j in S:
        top = bottom = 1
        for i in S:
            if i != j:
                top, bottom = top * (x - i) % m, bottom * (j - i) % m
        out.append(top * pow(bottom, -1, m) % m)
    return out


def combine(ws, vs, m):
    return sum(int(a) * v % m for a, v in zip(ws, vs)) % m


def value_at(points, S, x, m):
    return points[x] % m if x in S else combine(weights(S, x, m), [points[i] for i in S], m)


FOLD = np.random.default_rng(5).integers(1, 1 << 13, 1 << 13)


def fitting(points, e, need, m):
    """e + 1 senders whose polynomial passes through need of the points, and all senders on it. None if there is none."""
    ids = sorted(points)
    folded = {i: int(FOLD[:len(points[i])] @ points[i]) % m for i in ids}
    for out in itertools.chain.from_iterable(itertools.combinations(ids, k) for k in range(len(ids) - need + 1)):
        on = [i for i in ids if i not in out]
        S = tuple(on[:e + 1])
        if all(sum(w * folded[s] for w, s in zip(weights(S, j, m), S)) % m == folded[j] for j in on[e + 1:]):
            if all(np.array_equal(value_at(points, S, j, m), points[j] % m) for j in on[e + 1:]):
                return S, on


class Request:
    def __init__(self, g, messages, batch=False):
        self.messages, self.batch, self.ctx = messages, batch, b"" if "context" in g.drop else g.kd
        self.mus = [mldsa.mu_of(g.pk, mldsa.format_message(m, self.ctx)) for m in messages]
        self.bid = digest("batch" if batch else "single", g.kd, *self.mus)


class Group:
    """All holders of one key. corrupt lists the last f parties. void: one block in so many fails its noise test.
    equal: so many seeds that cheaters hold are one seed. edge: for a test of the guard, all holders of these seeds take this
    multiple of the sampler's support as their draw for v and b."""

    def __init__(self, n, f, e, label, drop=(), old=None, checked=False, J=None, void=8, equal=0, guard=None, edge=0, forward_all=True):
        assert set(drop) <= set(RULES)
        self.n, self.f, self.e, self.T, self.drop = n, f, e, e + f + 1, frozenset(drop)
        self.checked, self.void, self.edge, self.forward_all = checked, void, edge, forward_all
        self.sets, self.parties, self.corrupt = cover(n, e, f), range(1, n + 1), set(range(n - f + 1, n + 1))
        self.J = J or (19 if len(self.sets) <= 56 else 22)
        self.need = e + 1 if "count" in drop else self.T
        self.seeds = {B: digest(label, "seed", B) for B in self.sets}
        self.held = [B for B in self.sets if self.corrupt - set(B)]
        for B in self.held[:equal]:
            self.seeds[B] = self.seeds[self.held[0]]
        self.mk = {(i, j): digest(label, "mac", min(i, j), max(i, j)) for i in range(n + 1) for j in range(n + 1)}
        self.ck = {i: digest(label, "cookie", i) for i in self.parties}
        self.run, self.memo, self.approved, self.build = digest(label, "run"), {}, set(), {}
        self.guard = guard or prime_above(max(62 * len(self.sets) + 2, n))
        self.ok_of = {B: ev(np.array([rng_of(self.named(B), self.run, "ok", p).integers(0, p, (1, N)) for p in QS[:6]])) for B in self.sets}
        self.s1_of = {B: rng_of(self.named(B), self.run, "s1").integers(0, q, (5, N)) for B in self.sets}
        self.count = dict.fromkeys(("false", "named", "framed", "wrong", "opened", "invalid"), 0)
        if old:
            for field in ("secret", "pk", "t", "a_hat", "offsets", "ct_gamma"):
                setattr(self, field, getattr(old, field))
            return
        s = self.secret = draw_secrets(seed(label, 64), RING)
        s["ok"], self.pk, self.t, self.a_hat = ev(lift(s["ok"])), s["pk"], s["t"], mldsa.expand_a(s["pk"][:32])
        self.ct_gamma = self.encrypt(np.array([s["Gamma"] + [0] * 128]), P4, rng_of(s["seed"], "gamma"))
        A = intt_q(self.a_hat[:, :2])
        first, second = ([rd(samplers.xpow(A[:, k], x)).ravel() for x in range(count)] for k, count in ((0, 512), (1, 16)))
        self.offsets = np.array([(a + b) % PW for b in second for a in first], dtype=np.uint16)
        self.fix((s["ok"] - sum(self.ok_of.values())) % MODS, (s["s"][:5] - sum(self.s1_of.values())) % q)

    COST = np.maximum(0, np.abs((np.arange(2 * PW) % PW + 512) % 1024 - 512) - 390)**2

    def fix(self, ok_0, s1_0, engine="one"):
        self.ok_of[()], self.s1_of[()] = ok_0, s1_0
        self.kd = digest(self.run, self.pk, self.ct_gamma[0], ok_0, s1_0, engine, self.J)
        self.memo.clear()

    def named(self, B):
        return (self.seeds[B],) if "set" in self.drop else (self.seeds[B], B)

    def cached(self, key, make):
        """Values that are functions of keys and labels are computed once for all holders."""
        if key not in self.memo:
            self.memo[key] = make()
        return self.memo[key]

    # The stand-in for the evaluation.
    def encrypt(self, m, t, rng, factor=None):
        body = RING.mul(lift(m), np.array([Q // t % p for p in QS[:6]]).reshape(6, 1, 1))
        body = (body + lift(np.rint(m * (Q % t / t) + rng.normal(0, 3.2, m.shape)).astype(np.int64))) % MODS
        c1 = np.array([rng.integers(0, p, m.shape) for p in QS[:6]])
        ct = (ev(body) - RING.mul(c1, self.secret["ok"])) % MODS, c1
        return ct if factor is None else tuple(RING.mul(h, lift(factor)) for h in ct)

    def plain(self, name):
        return self.cached(("plain", name), lambda: attempts(residues(np.frombuffer(digest(self.secret["seed"], name), dtype=np.uint64).copy())))

    def evaluate(self, name, k, build):
        def make():
            (x, head, cell), rng = (a[k] for a in self.plain(name)), rng_of(self.secret["seed"], name, k, build.ciphertexts)
            heads, hot = np.zeros((2, N), dtype=np.int64), np.zeros((1, N), dtype=np.int64)
            heads[0], heads[1, 0], hot[0, cell] = centred(40 * block.u_of(x, self.secret["s"]), P4), centred(head, P4), 1
            scale = np.array([params.TUNED["K1"]] * 5 + [params.TUNED["K2"]] * 6)[:, None]
            ct = dict(x=self.encrypt(x, P4, rng, scale), heads=self.encrypt(heads, P4, rng), hot=self.encrypt(hot, P, rng), name=name)
            ct["dg"] = digest(*(h for key in ("x", "heads", "hot") for h in ct[key]), *self.ct_gamma)
            return ct
        return self.cached(("evaluate", name, k, build.ciphertexts), make)

    def phase(self, ct, B):
        y = RING.mul(ct[1], self.ok_of[B])
        return fractions(y if B else (y + ct[0]) % MODS)

    def ct_v(self, ct, c):
        a, e = (ev(lift(block.star(x)[None])) for x in (c, np.concatenate([block.e_of(c), np.zeros(128, dtype=np.int64)])))
        return tuple((h[:, 1:] - RING.mul(h[:, :1], a) - RING.mul(g, e)) % MODS for h, g in zip(ct["heads"], self.ct_gamma))

    def ct_b(self, ct, v):
        r = ev(lift(block.star(np.concatenate([block.refused(v), np.zeros(224, dtype=np.int64)]))[None]))
        return tuple(RING.mul(h, r) for h in ct["hot"])

    # The pieces' messages. at is the label of the attempt without its step.
    def drawn(self, at):
        kd, bid, a, index, name, dg = at
        return kd, bid, a, index, name, None if "digest" in self.drop else dg

    def nonce(self, B, ct, at, build):
        def make():
            phase = self.phase(ct["x"], B)
            noise = lambda use, rows: build.noise(use, rows * N, self.named(B), self.drawn(at), use).reshape(rows, N) if B else 0
            return np.concatenate([round_q(phase[:5], 43, noise("y", 5)), round_q(phase[5:], 45, noise("y-prime", 6))])
        return self.cached(("nonce", B, at, build), make)

    def commitment(self, B, ct, at, build):
        y = self.nonce(B, ct, at, build)
        return self.cached(("w", B, at, build), lambda: rd(times_a(self.a_hat, y[:5]) + y[5:]).ravel())

    def scalar(self, B, ct, m, step, at, tilde, build, key):
        def make():
            edge = self.edge and B in self.held
            noise = 0 if not B else int(self.edge * EDGE) if edge else build.noise("v", 1, self.named(B), self.drawn(at), step, tilde)[0]
            return round_to(self.phase(ct, B)[0, 0], m, noise)
        return self.cached((step, B, at, tilde, build, key), make)

    def pick(self, mu, w, build=TRUE):
        def make():
            for k in np.argsort(_scores(self.offsets, w.astype(np.uint16), self.COST), kind="stable")[::build.step][:16].tolist():
                w1 = ((self.offsets[k] + w + 512) % PW // 1024).reshape(6, N)
                tilde = mldsa.H(mu + pack(w1, 16), 48)
                c = mldsa.sample_in_ball(tilde)
                if samplers.Filters(c):
                    return samplers.offset(k), w1, tilde, c
        return self.cached(("pick", mu, w.tobytes(), build.step), make)

    def unguard(self, value, m):
        return (int(value[0]) + self.guard // 2) // self.guard % m

    def finish(self, picked, z):
        o, w1, tilde, c = picked
        z, t1 = centred(z.reshape(5, N) + o, q), mldsa.pk_decode(self.pk)[1]
        near = (times_a(self.a_hat, z) - times(c, t1 * 2**13)) % q
        h = (mldsa.high_bits(near) != w1).astype(np.int64)
        if h.sum() <= 55 and np.abs(z).max() < mldsa.gamma1 - mldsa.beta and (mldsa.use_hint(h, near) == w1).all():
            return mldsa.sig_encode(tilde, z, h)

    def name(self, t, coin, a):
        return digest("block", self.kd, t.bid, coin, a // 7)

    def passes(self, name):
        return not self.void or digest(name, "noise test")[0] % self.void != 0

    def status(self, taken, t, a, index, build, read_z=True):
        if not self.passes(self.name(t, taken(-1, "coin"), a)):
            return "void"
        picked = self.pick(t.mus[index], taken(a, "w"), build)
        if picked is None:
            return "void"
        if self.unguard(taken(a, "b"), P) != 0:
            return "rejected"
        return "accepted" if not read_z else "valid" if self.finish(picked, taken(a, "z")) else "invalid"

    def schedule(self, taken, t, a, build):
        left, start = list(range(len(t.mus))), 0
        while left:
            if a < start + len(left):
                return left[a - start]
            left, start = [r for k, r in enumerate(left) if self.status(taken, t, start + k, r, build, False) != "accepted"], start + len(left)
        raise Refuse("no message is left")

    # A party.
    def share(self, i, m, piece):
        mine = [B for B in self.sets if i not in B]
        return (combine([g_at(B, i, m) for B in mine], [piece(B) for B in mine], m) + piece(())) % m

    def taken(self, i, t, a, step, record):
        if (a, step) not in record or record[a, step][1] != mac(self.ck[i], t.bid, a, step, record[a, step][0]):
            raise Refuse(f"no cookie on {step}")
        return record[a, step][0]

    def point(self, i, t, a, step, record, own=False, claim=None, said=()):
        """The modulus, the point and the label. said is the coordinator's word on invalid attempts, read only if a rule is dropped."""
        taken, build = lambda a, step: self.taken(i, t, a, step, record), self.build.get(i, TRUE)
        if step == "coin":
            if (i, t.bid) not in self.approved and not (own and "approval" in self.drop):
                raise Refuse("not approved")
            piece = lambda B: self.cached(("coin", B, t.bid), lambda: rng_of(self.named(B), self.kd, t.bid).integers(0, q, 17)) if B else 0
            return q, self.share(i, q, piece), (self.kd, t.bid, step)
        name = self.name(t, taken(-1, "coin"), a)
        if not 0 <= a < 7 * self.J or not self.passes(name):
            raise Refuse("no such attempt")
        failed = lambda below: all(("failed" in self.drop and k in said) or self.status(taken, t, k, 0, build) != "valid" for k in range(below))
        index = self.schedule(taken, t, a, build) if t.batch else None
        ct = self.evaluate(name, a % 7, build)
        at = (self.kd, t.bid, a, index, name, ct["dg"])
        if step[-1] == "?":
            m, x, label = self.point(i, t, a, step[0], record, said=said)
            return m, self.forms(label, claim, m) @ x % m, (label, "check", digest(claim))
        if step == "w":
            if not t.batch and not failed(a):
                raise Refuse("A4")
            return PW, self.cached(("point", i, at, build), lambda: self.share(i, PW, lambda B: self.commitment(B, ct, at, build))), (at, step)
        picked = self.pick(t.mus[index or 0], taken(a, "w"), build)
        if picked is None:
            raise Refuse("no pick")
        tilde, c = picked[2:]
        if step == "v":
            m, cx = self.guard * P4, self.cached(("ct_v", ct["dg"], tilde), lambda: self.ct_v(ct, c))
            return m, self.share(i, m, lambda B: self.scalar(B, cx, m, step, at, tilde, build, 0)), (at, step, tilde)
        if step == "b":
            v = self.unguard(taken(a, "v"), P4)
            m, cx = self.guard * P, self.cached(("ct_b", ct["dg"], block.range_of(v)), lambda: self.ct_b(ct, v))
            return m, self.share(i, m, lambda B: self.scalar(B, cx, m, step, at, tilde, build, block.range_of(v))), (at, step, tilde)
        if self.unguard(taken(a, "b"), P) != 0 or not (t.batch or failed(a)):
            raise Refuse("A5")
        piece = lambda B: self.cached(("z", B, at, tilde, build),
                                      lambda: ((self.nonce(B, ct, at, build)[:5] + build.product(c, self.s1_of[B])) % q).ravel())
        return q, self.share(i, q, piece), (at, step, tilde)

    def forms(self, label, claim, m):
        named = None if "claim" in self.drop else digest(claim)
        return self.cached(("forms", digest(label), named), lambda: rng_of(label, named).integers(0, m, (19, len(claim))))

    def tag(self, i, j, label, x):
        return mac(self.mk[i, j], label, None if "sender" in self.drop else i, None if "receiver" in self.drop else j, x)

    def send(self, i, t, a, step, record, **words):
        m, x, label = self.point(i, t, a, step, record, **words)
        return m, x, {j: self.tag(i, j, label, x) for j in range(self.n + 1) if j != i}, label

    def take(self, i, t, a, step, record, returned, tags, **words):
        m, x, label = self.point(i, t, a, step, record, own=True, **words)
        if len(returned) != self.e or not set(returned) <= set(self.parties) - {i}:
            raise Refuse("O1")
        points = {**returned, i: x}
        S, voters = tuple(sorted(points)), range(0 if "parties" in self.drop else 1, self.n + 1)
        if 1 + sum(tags[k] == self.tag(k, i, label, value_at(points, S, k, m)) for k in voters if k != i and k in tags) < self.need:
            raise Refuse("O2")
        value = value_at(points, S, 0, m)
        if step[-1] == "?":
            inner = self.point(i, t, a, step[0], record, **{k: v for k, v in words.items() if k != "claim"})[2]
            if not np.array_equal(value, self.forms(inner, words["claim"], m) @ words["claim"] % m):
                raise Refuse("the claim is false")
            step, value = step[0], words["claim"]
        record[a, step] = value, mac(self.ck[i], t.bid, a, step, value)
        return value

    # An honest coordinator. net holds the order of arrival and the parties that lie.
    def lie(self, i, m, x, tags, label, net):
        if net["how"] == 0:
            return None
        if net["how"] == 1:
            return x, {j: tag if j == 0 else b"false" for j, tag in tags.items()}
        if net["how"] == 2:
            x = (x + np.array(net["rng"].integers(1, min(m, 1 << 60), len(x)), dtype=x.dtype)) % m
        if net["how"] == 3:  # all liars on one false polynomial that meets e honest points
            x = (x + 7 * g_at(tuple(sorted(set(self.parties) - net["liars"])[:self.e]), i, m)) % m
        return x, {j: self.tag(i, j, label, x) for j in tags}

    def collect(self, t, a, step, records, net, **words):
        """Decodes from the first T fitting points. Gives the value, the polynomial, early and all fitting senders, and tags."""
        points, tags, found, order = {}, {}, None, []
        net["how"] = net["always"] if "always" in net else int(net["rng"].integers(4))
        for i in net["rng"].permutation(np.arange(1, self.n + 1)).tolist():
            try:
                m, x, tag, label = self.send(i, t, a, step, records[i], **words)
            except Refuse:
                continue
            true = x
            if i in net["liars"]:
                if (lied := self.lie(i, m, x, tag, label, net)) is None:
                    continue
                x, tag = lied
            if tag[0] != self.tag(i, 0, label, x):
                continue
            points[i], tags[i] = x, tag
            order.append(i)
            self.count["false"] += not np.array_equal(x, true)
            if found is None and len(points) >= self.need and (found := fitting(points, self.e, self.need, m)):
                early = [j for j in order if j in found[1]][:self.need]
        if found is None:
            raise Refuse("a stall")
        S = found[0]
        off = [i for i in points if not np.array_equal(value_at(points, S, i, m), points[i])]
        self.count["named"] += len(off)
        self.count["framed"] += len(set(off) - net["liars"])
        return value_at(points, S, 0, m), lambda j: value_at(points, S, j, m), early, [i for i in order if i not in off], tags

    def deliver(self, t, a, step, records, net, collected, **words):
        _, at, early, fit, tags = collected
        for j in self.parties:
            first = [i for i in early if i != j][:self.need - 1]
            returned = {k: at(k) for k in sorted(i for i in early if i != j)[:self.e]}
            for S in [first, fit] if self.forward_all or j in net["liars"] else [first]:
                try:
                    self.take(j, t, a, step, records[j], returned, {i: tags[i][j] for i in S if i != j}, **words)
                    break
                except Refuse:
                    pass

    def show(self, t, a, step, records, net, collected, **words):
        if self.checked and step == "w":
            words["claim"], step = words.get("claim", collected[0]), step + "?"
            collected = self.collect(t, a, step, records, net, **words)
        self.deliver(t, a, step, records, net, collected, **words)

    def open(self, t, a, step, records, net, show=True, **words):
        net["last"] = self.collect(t, a, step, records, net, **words)
        if show:
            self.show(t, a, step, records, net, net["last"], **words)
        return net["last"][0]

    def start(self, messages, net, batch=False):
        t, records = Request(self, messages, batch), {i: {} for i in self.parties}
        self.approved |= {(i, t.bid) for i in self.parties}
        return t, records, self.open(t, -1, "coin", records, net)

    def test(self, t, a, records, net, coin, index=0, **words):
        """S3 to S5. Gives w, the pick and v, and whether the attempt is accepted. None for a void attempt."""
        name, build = self.name(t, coin, a), self.build.get(0, TRUE)
        if not self.passes(name):
            return None
        self.count["opened"] += 1
        w = self.open(t, a, "w", records, net, **words)
        if (picked := self.pick(t.mus[index], w, build)) is None:
            return None
        v, b = (self.unguard(self.open(t, a, step, records, net, **words), m) for step, m in (("v", P4), ("b", P)))
        x, head, cell = (z[a % 7] for z in self.plain(name))
        true = block.v_of(head, picked[3], block.u_of(x, self.secret["s"]), block.e_of(picked[3]), self.secret["Gamma"])
        self.count["wrong"] += v != true or b != block.refused(true)[cell]
        return dict(w=w, picked=picked, v=v, accepted=b == 0, refused=bool(block.refused(true)[cell]), a=a)

    def sign(self, message, net, deny=0):
        """Gives the signature, the request and the attempt. deny: the coordinator calls so many valid responses invalid."""
        (t, records, coin), said = self.start([message], net), []
        for a in range(7 * self.J):
            got = self.test(t, a, records, net, coin, said=said)
            if not (got and got["accepted"]):
                continue
            got["z"], got["records"] = self.open(t, a, "z", records, net, show=False, said=said), records
            sig = self.finish(got["picked"], got["z"])
            if sig and not deny:
                return sig, t, got
            if sig:
                deny -= 1
                said.append(a)
                continue
            self.count["invalid"] += 1
            self.show(t, a, "z", records, net, net["last"], said=said)
        return None, t, None

    def sign_batch(self, messages, net):
        (t, records, coin), left, a, out = self.start(messages, net, batch=True), list(range(len(messages))), 0, {}
        while left:
            tested = [(r, self.test(t, a + k, records, net, coin, index=r)) for k, r in enumerate(left)]
            a, left = a + len(left), [r for r, got in tested if not (got and got["accepted"])]
            for r, got in tested:
                if r not in left:
                    out[r] = self.finish(got["picked"], self.open(t, got["a"], "z", records, net, show=False))
                    self.count["invalid"] += out[r] is None
        return out, t

    def verifies(self, t, r, sig):
        return sig is not None and stock_accepts(self.pk, t.messages[r], sig, t.ctx)

    def s1_from_points(self, points):
        """s1 from e + 1 points of its sharing."""
        S = tuple(sorted(points))[:self.e + 1]
        return centred(combine(weights(S, 0, q), [points[k] for k in S], q), q)

    def point_of_s1(self, i):
        """What the seeds of party i give. A play calls it for corrupt parties."""
        return self.share(i, q, lambda B: self.s1_of[B])


def calm(label, liars=(), **more):
    return dict(rng=rng_of("net", label), liars=set(liars), **more)


def tried(move):
    try:
        return move(), ""
    except Refuse as refused:
        return None, f" (stops at: {refused})"


def show(kind, text, move):
    got, stop = tried(move)
    report(kind, text + stop + (f" ({got})" if isinstance(got, str) else ""), got)
