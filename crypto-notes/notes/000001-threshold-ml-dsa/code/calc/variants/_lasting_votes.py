"""Fields, locks, tables and the ideal dealer for lasting_votes_inputs.py (proofs/freshet-lasting.md)."""
import itertools
import math

from _unaided_two import CELL, DITHER, GS, P, Q, SET, VAR, H, Key, Net, Offsets, Party, Refused, centre, controls, flow, functools, gauss, hashlib, noise, np, rd, rotations, star, step, take
from cryptography.hazmat.primitives.asymmetric import mldsa

FILTER, challenge = take("_pick", "FILTER challenge")
F, LANES, MULT = 2**61 - 1, 10, 5          # one prime field for locks, token and seeds; residues in a label; multipliers of a lock
PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41)
KEY = Key(7)
TR, STOCK, S1 = hashlib.shake_256(KEY.pk).digest(64), mldsa.MLDSA65PublicKey.from_public_bytes(KEY.pk), KEY.s[:1280].reshape(5, 256)


def verified(msg, sig, salt):
    try:
        STOCK.verify(sig, msg, salt)
        return True
    except Exception:
        return False


def ev(c, x, m=F): return functools.reduce(lambda a, b: (a * x + b) % m, reversed(c), 0)


@functools.cache
def weights(xs, x, m):
    """Lagrange weights at x for the points xs."""
    return tuple(math.prod(x - l for l in xs if l != j) * pow(math.prod(j - l for l in xs if l != j), -1, m) % m for j in xs)


def at(pts, x, m=F):
    """The value at x of the polynomial through pts, a dict from points to numbers, lists or arrays."""
    w, vs = weights(tuple(pts), x, m), list(pts.values())
    return [sum(a * v[e] for a, v in zip(w, vs)) % m for e in range(len(vs[0]))] if isinstance(vs[0], list) else sum(a * v % m for a, v in zip(w, vs)) % m


def times(a, b, m=F): return [sum(a[i] * b[k - i] for i in range(len(a)) if 0 <= k - i < len(b)) % m for k in range(len(a) + len(b) - 1)]
def plus(a, b, m=F): return [(x + y) % m for x, y in itertools.zip_longest(a, b, fillvalue=0)]
def zero_at(xs, m=F): return functools.reduce(lambda z, x: times(z, [-x % m, 1], m), xs, [1])
def through(pts, m=F): return functools.reduce(plus, (times(zero_at([l for l in pts if l != j], m), [v * pow(ev(zero_at([l for l in pts if l != j], m), j, m), -1, m)], m) for j, v in pts.items()))
def same(a, b): return np.array_equal(a, b)


def fit(pts, deg, need, m):
    """The points of a polynomial of degree deg on which need points lie, or None."""
    for S in itertools.combinations(pts, deg + 1):
        base = {j: pts[j] for j in S}
        if sum(same(at(base, j, m), v) for j, v in pts.items()) >= need:
            return base


def solve(rows, rhs, m):
    """The unknowns that the system fixes modulo the prime m, as a dict, or None if it has no solution. rhs holds arrays or lists."""
    rows, n, piv = [[int(x) % m for x in r] + [np.array(y, object) % m] for r, y in zip(rows, rhs)], len(rows[0]), []
    for c in range(n):
        k = next((i for i in range(len(piv), len(rows)) if rows[i][c]), None)
        if k is not None:
            r = len(piv)
            rows[r], rows[k] = rows[k], rows[r]
            rows[r] = [x * pow(rows[r][c], -1, m) % m for x in rows[r]]
            rows = [q if i == r or not q[c] else [(x - q[c] * y) % m for x, y in zip(q, rows[r])] for i, q in enumerate(rows)]
            piv.append(c)
    if any(np.any(r[-1]) for r in rows[len(piv):]):
        return None
    return {c: rows[i][-1] for i, c in enumerate(piv) if sum(map(bool, rows[i][:n])) == 1}


def stream(mods, *label):
    """One residue for each modulus."""
    raw = np.frombuffer(flow(8 * len(mods), label), np.uint64)
    return [int(x) % F for x in raw] if isinstance(mods, list) else (raw >> np.uint64(1)).astype(np.int64) % mods


def elems(x, n): return isinstance(x, list) and len(x) == n and all(type(e) is int and 0 <= e < F for e in x)


class Profile:
    """The public description."""

    def __init__(d, N=4, f=1, K=3, D=2, primes=PRIMES, kappa=None, slots=None, last=99, **options):
        d.N, d.f, d.T, d.K, d.D, d.primes, d.last, d.opt = N, f, 2 * f + 1, K, D, primes, last, options
        d.kappa = kappa or min(5, f + 1)
        d.slots, d.groups, d.all = slots or tuple(Q - 1 - i for i in range(d.kappa)), -(-5 // d.kappa), tuple(range(1, N + 1))
        d.M, d.G, d.n, d.pr = math.prod(primes), primes[-1], len(primes), np.array(primes)
        d.mods = np.r_[d.pr, np.repeat(d.pr, LANES * (f + 1)), np.full(d.groups * 256, Q)]
        d.cut = (d.n, d.n + d.n * LANES * (f + 1))
        d.err = 900 * P // d.M + 2

    def speakers(d, a): return tuple(sorted((a[1] + i) % d.N + 1 for i in range(d.f + 1)))
    def adder(d, a): return (a[1] + d.f + 1) % d.N + 1
    def crt(d, r): return sum(int(x) * (d.M // p) * pow(d.M // p, -1, p) for x, p in zip(r, d.primes)) % d.M
    def digits(d, v): return [v // math.prod(d.primes[:i]) % p for i, p in enumerate(d.primes)]
    def parts(d, x): return x[:d.cut[0]], x[d.cut[0]:d.cut[1]].reshape(d.n, LANES, d.f + 1), x[d.cut[1]:].reshape(d.groups, 256)
    def pack(d, x): return np.concatenate([x, np.zeros((d.groups * d.kappa - 5, 256), np.int64)]).reshape(d.groups, d.kappa, 256)
    def unpack(d, pts): return np.stack([at(pts, s, Q) for s in d.slots], 1).reshape(-1, 256)[:5]

    def bits(d, r):
        (lo, hi), r0, r1 = SET["window"], (r >> 37) * CELL, min((r >> 37) * CELL + CELL, P)
        return [int(lo <= (k * P // d.G - d.err - r1 + 1) % P <= ((k + 1) * P // d.G + 1 + d.err - r0) % P < hi) for k in range(d.G)]


@functools.cache
def nonce(k):
    """Moulin's nonce, its image with the 128 best offsets, and the 384 values that the test weighs."""
    g = np.random.default_rng(k)
    word = lambda b: int(g.integers(2**b))
    x = gauss(g, VAR ** 0.5, 2816)
    y = np.rint(x / (2 * GS) + g.normal(0, DITHER * 3 ** 0.5)).astype(np.int64) % Q
    w, r = rd((KEY.A.times(y[:1280]) + y[1280:]) % Q), next(r for r in iter(lambda: word(44), None) if r < P)
    V = [noise(word) + r - 14700 * int(KEY.gamma[0])] + [-12 * int(u) for u in star(x[None] % P, KEY.s)[0]] + [-600 * int(u) for u in KEY.gamma[1:]]
    return y[:1280].reshape(5, 256), w, np.argsort(KEY.offsets.scores(w), kind="stable")[:128], [v % P for v in V], r


@functools.lru_cache(4096)
def pick(mu, w, order, skip=0):
    """The first ranked offset whose challenge passes the filter, after skip such offsets."""
    for k in np.frombuffer(order, np.int64).tolist():
        w1, ct, c, auto = challenge(mu, KEY.offsets.moved(np.frombuffer(w, np.int64), k))
        if (auto[1:] ** 2).sum() <= FILTER and (skip := skip - 1) < 0:
            return k, w1, ct, c, np.r_[1, c, auto[1:]]


def mu_of(salt, msg): return hashlib.shake_256(TR + bytes([0, len(salt)]) + salt + msg).digest(64)
def cs(c, share): return share @ rotations(c).T % Q


def sheet(g, dx, dy): return [[int(x) for x in g.integers(0, F, dy + 1)] for _ in range(dx + 1)]
def row(S, i): return [ev([r[e] for r in S], i) for e in range(len(S[0]))]
def column(S, j): return [ev(r, j) for r in S]
def mix(dg, xs): al = [1] + stream([F] * MULT, "multipliers", dg); return [sum(a * x[e] for a, x in zip(al, xs)) % F for e in range(len(xs[0]))]
def check(dg, salt, i, key): return flow(24, "check", dg, salt, i, key)
def tag(dg, salt, i, j, x): return flow(10, "tag", dg, salt, i, j, x)
def pad(dg, salt, i, key, n): return np.frombuffer(flow(n, "pad", dg, salt, i, key), np.uint8)


def lock(d, share, seed, i, dg, payload):
    """Lock of specs/quorum-lock.md. The payload is an array of bytes."""
    r, col, salt = mix(dg, share["rows"]), mix(dg, share["cols"]), flow(16, "salt", seed, i, dg, payload)
    return dict(row=r, salt=salt, chk=check(dg, salt, i, col[0]), tags=[tag(dg, salt, i, j, ev(col, j)) for j in d.all], ct=payload ^ pad(dg, salt, i, col[0], len(payload)))


def search(d, votes, dg, passes, tags=True):
    """Open of specs/quorum-lock.md without step 3, and with one more Test, on the trimmed set before Finish. passes(i, phi) is the test of one vote. It gives the polynomial and the votes that pass."""
    def test(W):
        if len(W) >= d.T:
            phi = at({j: votes[j]["row"] for j in sorted(W)[:d.T]}, 0)
            good = [i for i in votes if passes(i, phi)]
            return (phi, good) if len(good) >= d.T else None
    out, W = test(votes), set(votes)
    if out or not tags:
        return out
    rej = {(i, j) for i in W for j in W if votes[i]["tags"][j - 1] != tag(dg, votes[i]["salt"], i, j, ev(votes[j]["row"], i))}
    while len(W) >= d.T and (u := next((a for a in sorted(W) if (a, a) in rej or sum((a, b) in rej or (b, a) in rej for b in W) > len(W) - d.T), None)):
        W.remove(u)
    return test(W) or test({a for a in W if not any((a, b) in rej for b in W)})


def shade(a, g, i, k, key, n): return np.frombuffer(hashlib.shake_256(repr((a, g, i, k)).encode() + key.astype(np.uint8).tobytes()).digest(2 * n), np.uint16).astype(np.int64)
def top(a, g, k, key): return hashlib.shake_256(repr(("top", a, g, k)).encode() + key.astype(np.uint8).tobytes()).digest(32)
def cover(d, a, g, k, key): return stream([F] * (d.f + 1), "cover", a, g, k, key)


def garble(d, a, g, delta, label):
    """The table of step P6 and the top keys."""
    table, label = [], label.copy()
    for i, p in enumerate(d.primes[:-1]):
        m = d.pr[i + 1:, None]
        h = [shade(a, g, i, k, (label[i] + k * delta[i]) % p, (d.n - i - 1) * LANES).reshape(-1, LANES) for k in range(p)]
        table.append(np.array([(k * delta[i + 1:] - h[0] + h[k]) % m for k in range(p)]))
        label[i + 1:] = (label[i + 1:] + h[0]) * np.array([pow(p, -1, q) for q in d.primes[i + 1:]])[:, None] % m
    return table, [top(a, g, k, (label[-1] + k * delta[-1]) % d.G) for k in range(d.G)]


def walk(d, a, g, table, label, v, delta=None):
    """The label of the top digit of v. With an offset for some prime it also gives the offsets of all later primes."""
    label, delta = label.copy(), dict(delta or {})
    for i, (p, k) in enumerate(zip(d.primes[:-1], d.digits(v))):
        m, pay = d.pr[i + 1:, None], lambda k2, key: table[i][k2] - shade(a, g, i, k2, key % p, (d.n - i - 1) * LANES).reshape(-1, LANES)
        x = pay(k, label[i])
        if i in delta:
            k2 = (k + 1) % p
            step_ = (pay(k2, label[i] + delta[i]) - x) % m
            delta.update({j: step_[j - i - 1] * pow(k2 - k, -1, d.primes[j]) % d.primes[j] for j in range(i + 1, d.n)})
        label[i + 1:] = (label[i + 1:] - x) * np.array([pow(p, -1, q) for q in d.primes[i + 1:]])[:, None] % m
    return label[-1], delta


class Dealer(Party):
    """The functionality of section 3. A corrupt dealer knows what it draws. It has no key, so it puts 0 for the values that the test weighs."""

    def __init__(s, net, d, corrupt=False):
        super().__init__(net, "dealer", corrupt)
        s.d, s.link, s.truth, s.sheets = d, net.pair("sig"), {}, None

    def small(s, dx, dy, lanes): return s.net.rng.integers(0, 2**30, (s.d.n, lanes, dx + 1, dy + 1)) % s.d.pr[:, None, None, None]
    def rows(s, A, i): return sum(A[:, :, x, :] * (i ** x % s.d.pr)[:, None, None] for x in range(A.shape[2])) % s.d.pr[:, None, None]
    def cols(s, A, j): return s.rows(A.swapaxes(2, 3), j)
    def send(s, kind, j, body): return dict(body=body, mac=s.net.sign(s.link[0], kind, j, body))

    def packed(s, x):
        d, free = s.d, s.net.rng.integers(0, Q, (s.d.f, s.d.groups, 256))
        base = {t: d.pack(x)[:, k] for k, t in enumerate(d.slots)} | {Q - 9 - k: free[k] for k in range(d.f)}
        return {j: at(base, j, Q) for j in d.all}

    def batch(s, name):
        d, g, out = s.d, s.net.rng, {j: [] for j in s.d.all}
        dx = 2 * d.f if s.corrupt or s.keeps("degree of Xi") else d.f
        delta, dp, public, truth, xi = s.small(d.f, d.f, LANES), sheet(g, 0, d.f)[0], [], [], s.small(dx, d.f, LANES)
        for _ in range(name["count"]):
            y, w, order, V, r = nonce(s.net.next_nonce())
            V = [0] * 384 if s.corrupt else V
            Dk = [int(x) for x in g.integers(0, P, 384)]
            pub = [(2 * x * d.M + P) // (2 * P) for x in Dk]
            o = [((v - x) % P * d.M + int(u)) // P + t for v, x, t, u in zip(V, Dk, pub, g.integers(0, P, 384))]
            O = s.small(d.f, 0, 384)
            O[:, :, 0, 0] = np.array([[x % p for x in o] for p in d.primes])
            xi = s.small(dx, d.f, LANES) if s.corrupt or s.keeps("fresh Xi") else xi
            s0, bits, Y = sheet(g, 0, d.f)[0], d.bits(r), s.packed(y)
            R = [[plus(s0, times([b], dp))] + sheet(g, d.f - 1, d.f) for b in bits]
            public.append(dict(w=w, order=order, fr=[x * d.M - t * P for x, t in zip(Dk, pub)]))
            truth.append(dict(o=o, bits=bits, s0=s0, dp=dp, y=y))
            for j in d.all:
                out[j].append(dict(o=s.rows(O, j)[:, :, 0], y=Y[j], xr=s.rows(xi, j), xc=s.cols(xi, j), seeds=[ev(s0, j), ev(plus(s0, dp), j)], R=[row(x, j) for x in R]))
        name = dict(name, salt=g.bytes(32))
        dg = H("batch", name, public)
        s.truth.update({(dg, k): t | public[k] for k, t in enumerate(truth)})
        return dg, {j: s.send("batch", j, dict(name=name, public=public, dr=s.rows(delta, j), dc=s.cols(delta, j), own=out[j])) for j in d.all}

    def locks(s, view):
        d, g = s.d, s.net.rng
        if s.sheets is None or s.corrupt or s.keeps("fresh locks"):
            s.sheets = [[sheet(g, 2 * d.f, d.f) for _ in range(n)] for n in (MULT + 1, MULT + 1, 1)]
        return {j: s.send("locks", j, dict(view=view, shares=[dict(rows=[row(S, j) for S in L], cols=[column(S, j) for S in L]) for L in s.sheets])) for j in d.all}

    def value(s, a, om):
        t = s.truth[a]
        v = (sum(int(w) * x for w, x in zip(om, t["o"])) + rounded(om, t["fr"])) % s.d.M
        return v, t["bits"][v * s.d.G // s.d.M]


def rounded(om, fr): return (2 * sum(int(w) * x for w, x in zip(om, fr) if w) + P) // (2 * P)
