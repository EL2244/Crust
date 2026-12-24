"""Signers of proofs/pingo-fixed.md that take messages and make the tests of Tables A and B."""
import hashlib
import random
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations
from math import ceil, expm1, isqrt

import numpy as np
from scipy.stats import chi

import _shared_fixed as fx
import _shared_proof as sp
from _inputs_kit import Net, Party, Refused, plain, step
from _pingo import CUT, NORM, PS, STEP, TAILS, WINDOW, bits, rime

st, ml, sampler = rime("_steer"), rime("_mldsa"), rime("sampler")
st.FILTER[65] = 1001
P, Q, M, PLACE, obj = sp.P, ml.Q, fx.M, sp.PLACE, fx.obj
UNIT, TW = 2**14 / STEP, np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TW.conj())), (lambda x: (np.fft.ifft(x) * TW).real)
ROWS = {5: (2, Fraction(1060, 10**4), 1.73, 14, 107500, 21750, 3), 13: (6, Fraction(495, 10**4), 1.69, 14, 117500, 21250, 13)}  # by T: f, B, level, chain, deviations, active
PADS = PLACE["pad_squares"].start
CLASSES = {"length of " + name: PLACE[at] for name, at in dict(a="direction", w="wrap", eta="gap", halves="parity", carry="carry", R1="norm_squares", R3_first="rank_root", R3_others="rank_squares",
                                                               R4="radius_squares", y1="gap_root", y2="gap_second", z="gap_rest").items()}
CLASSES |= {"length of R5": slice(PADS, PADS + 3), "length of R6": slice(PADS + 3, PADS + 6)}
OTHERS = ("rank", "shell", "radius", "pad", "product")  # classes with no play, whose lengths are always tested
TOLD = dict(c="c is formed", shift="the shift is formed", O="the matrix is formed", tol="constants are formed", kappa="kappa from step 4")
SHORT, TRIES = 256, 64  # the values of a short weight or coin; the tries after which a loop counts as endless


def H(*x, size=64): return hashlib.shake_256(repr(plain(x)).encode()).digest(size)
def floats(*x): return np.random.default_rng(int.from_bytes(H(*x, size=32), "little"))
def field(*x, n=1): return sp.field(H(*x), n=n)
def hashed(pk, msg): return ml.message_hash(pk, b"", msg)
def whole(k): return np.concatenate([k, [0], -k[:0:-1]])
def signed(x): return (x + P // 2) % P - P // 2


class World(Net):
    """The rules, with an ideal toss and ideal steps 1 and 2. fail is the rate at which the stand-in for Sample fails."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tosses, n.approved, n.once, n.pools, n.fail = {}, set(), {}, {}, 0

    def formed(n, rule):
        """A rule on how a public value is formed, which all parties follow."""
        n.met.add(rule)
        return rule not in n.drop

    def coins(n, rule, count, *x):
        full = field(*x, n=count)
        return full if n.formed(rule) else [v % SHORT for v in full]

    def toss(n, lst): return n.tosses.setdefault(lst, n.rng.bytes(32))


@lru_cache(None)
def weight(U, j): return 1 if j == 0 else int(np.prod([(u - j) * pow(u, -1, P) for u in U], dtype=object)) % P


@lru_cache(30000)
def drawn(kind, seed, label):
    if kind == "bit":
        return obj(b & 1 for b in H(seed, label, size=13))
    if kind in ("fold", "key", "blind"):
        return obj(field(seed, kind, label, n=19 if kind == "fold" else 1))
    return obj(sp.pieces(dict(early=sp.SIZES[:258], late=sp.SIZES[258:], kappa=[14] * 128)[kind], 43, seed, kind, label))


PLANT = {}  # rotations that a play sets, for an event that is too rare to wait for


def twist(exact, tr, k, i):
    shift, rot, void = drawn_twist(exact, tr, k, i)
    return shift, PLANT.get((tr, k, i), rot), void


@lru_cache(64)
def drawn_twist(exact, tr, k, i):
    """Shift, rotation and whether it is void."""
    if exact:
        rot = fx.expand(random.Random(H(tr, k, i)))
        return rot[3], rot, rot[2]
    g = floats("twist", tr, k, i)
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return int(g.integers(M)), q * np.sign(np.diag(r)), False


@lru_cache(12)
def matrix(exact, *x): return fx.matrix(twist(exact, *x)[1]) if exact else np.array(np.rint(twist(exact, *x)[1] * 2**24).astype(np.int64).tolist(), object)


@lru_cache(None)
def masses(v): return list(accumulate(sampler.weights(v, 1))), sampler.ladder(v, 1)


def sample(var, rng):
    """Values with the masses of Rime's Sample."""
    out = []
    for v, count in zip(var, (1280, 1536)):
        sums, m = masses(v)
        for _ in range(count):
            y = bisect_right(sums, rng.getrandbits(104)) * rng.choice((1, -1)) << len(m)
            out.append(y + sum(rng.getrandbits(k).bit_count() << e for e, k in enumerate(m)) - sum(k << e for e, k in enumerate(m)) // 2)
    return obj(out).reshape(11, 256)


def first(net, name, ctilde, o, v): return H("fold", 0, name, ctilde, o, list(v))


def weights(net, h):
    b = net.coins("bits of weights", 37, h)
    return b if net.formed("a weight for each equation") else b[:1] * 37


def level(net, l, h, pair): return H("fold", l + 1, h, pair if net.formed("a coin reads its values") else None)
def last(net, h, x): return net.coins("bits of gamma", 1, "fold", 10, h, x if net.formed("gamma reads x") else None)[0]


def fold(net, X, Y, Z, h, mask, sent=None, bend=None):
    """Nine levels. A prover makes the 18 values, and bend may change those of the first level. A checker reads them."""
    out, half = [], pow(2, -1, P)
    for l in range(9):
        m = len(X) // 2
        dX, dY = X[m:] - X[:m], Y[m:] - Y[:m]
        if sent is None:
            pair = [int(X[:m] @ Y[:m] - mask[2 * l]) % P, int((X[m:] + dX) @ (Y[m:] + dY) - mask[2 * l + 1]) % P]
            out += bend(pair, int(Z - X @ Y) % P, h) if bend and l == 0 else pair
        pair = (sent or out)[2 * l:2 * l + 2]
        g0, g2, h = pair[0] + mask[2 * l], pair[1] + mask[2 * l + 1], level(net, l, h, pair)
        t = net.coins("bits of a coin", 1, h)[0]
        X, Y = (X[:m] + t * dX) % P, (Y[:m] + t * dY) % P
        Z = (g0 * (t - 1) * (t - 2) * half - (Z - g0) * t * (t - 2) + g2 * t * (t - 1) * half) % P
    return int(X[0]), int(Y[0]), int(Z), h, out


class Public(Party):
    """What the row and the record fix."""

    def read(s, record):
        s.T, s.exact, s.quick, s.ideal = record["T"], record["exact"], record["quick"], record["ideal"]
        s.f, b, top, s.chain, d1, d2, a = ROWS[s.T]
        s.S, s.var, s.low, s.high = range(1, s.T + 1), (d1 * d1 // a, d2 * d2 // a - 5592406), ceil(top / STEP), ceil((top + WINDOW) / STEP)
        (s.B, s.half, s.theta), s.V = fx.row(b), np.repeat(s.var, [5, 6])[:, None].astype(float)
        s.A, s.kid = ml.expand_a(PS, record["rho"]), H("id", record)
        s.t1, s.t0 = ml.power2round(record["t"])
        s.pk, s.L = ml.pk_encode(record["rho"], s.t1), {j: int(np.prod([u * pow(u - j, -1, P) for u in s.S if u != j], dtype=object)) % P for j in s.S}
        exact = s.net.formed("exact lengths")
        s.top, s.kappa_top = [2**(bits(m, s.T, s.f, 43) - 1 if exact else 127) for m in sp.SIZES], 2**(bits(14, s.T, s.f, 43) - 1)
        if not s.net.formed("least length of a"):
            s.top[:257] = [2**127] * 257

    def image(s, y): return (ml.mat_vec(s.A, y[:1280] % Q, ml.ZETAS) + y[1280:]) % Q
    def passes(s, k, scores): return s.low <= (s.d[k] + sum(scores)) % 2**13 < s.high

    def pick(s, mu, cells):
        """Offset, high bits, challenge hash and challenge. A quick pick hashes the cells until a challenge is admissible."""
        return s.picked(s.quick, s.net.formed("admissible"), s.kid, mu, cells.astype(np.int64).tobytes())

    def picked(s, quick, test, kid, mu, cells):
        at = (quick, test, kid, mu, cells)
        if at not in PICKS:
            PICKS.clear() if len(PICKS) > 200 else None
            head = hashlib.shake_256(mu + cells).digest(64)
            tries = ((None, None, x, ml.sample_in_ball(PS, x)) for n in range(TRIES) for x in [H("pick", head, n, size=48)])
            PICKS[at] = (next((x for x in tries if not test or st.admissible(PS, x[3])), None) if quick else
                         st.steer(st.Key(PS, s.A, s.t0, 21750, flips=6), mu, (8184 * np.frombuffer(cells, np.int64) + 4092 * len(s.active)) % Q))
        return PICKS[at]

    def view(s, ct, k, ctilde, scores, proofs):
        vw = H("view", ct, k, ctilde, scores, proofs)
        return vw, s.net.coins("bits of weights in step 9", len(proofs), vw)

    def lock(s, vw, i, key): return floats("lock", vw, i, key).integers(0, Q, 1280)


PICKS, TAGS, EYE = {}, {}, np.eye(257)


class Signer(Public):
    stretch, flat, aim = 1, False, None  # a cheater may commit to a longer direction or to one of its own, or take the radius and the nonce zero

    def value(s, j, kind, label, owner=None):
        total = sum(weight(U, j) * drawn(kind, x, (label, owner) if kind != "blind" else label) for U, x in s.seeds.items() if j not in U and owner not in U)
        return total % P if j else total

    def masks(s, j, i, k): return np.concatenate([s.value(j, "early", s.pid, i), s.value(j, "late", (s.ct, k), i)])
    def sums(s, j, i, k): return s.value(j, "bit", (s.pid, k), i)
    def rho(s, k): return sum(int(x) % 2 << l for l, x in enumerate(s.sums(0, s.i, k)))

    def fields(s, j, i, k):
        m = s.value(j, "fold", (s.ct, k), i) % P
        m[:18] *= s.net.formed("field masks")
        m[18] *= s.net.formed("last mask")
        return m

    def base(s, ok, what):
        """A test that the design prints. It is never dropped."""
        if not s.corrupt and not ok:
            raise Refused("base " + what)

    def turn(s, want):
        at, s.at = s.at, None
        s.base(at == want, "order")

    def shape(s, six):
        if s.exact:
            key = fx.shape(obj(six.ravel()).reshape(11, 256), 6, tuple(map(Fraction, s.var)), s.B)
            return key and dict(kappa=key[0], inv=key[1], phi=key[2])
        gamma = (abs(fft(six / 6))**2 / s.V).sum(axis=0)
        need = UNIT * np.sqrt(np.maximum(gamma / (1 - max(1200**2 / s.var[1], 32 * 1183**2 / s.var[0])), 2.0**-20))
        k = np.rint(ifft(need)[:128])
        k[0] += np.ceil((need - fft(whole(k)).real).max()) + 1
        hat = fft(whole(k)).real / UNIT
        good = 49 * (hat**2).mean() + 44.76 * (hat**2).std() <= (s.B / UNIT)**2
        return dict(kappa=obj(k), inv=1 / hat, phi=1 / hat**2 / (1 + np.sqrt(1 - gamma / hat**2))) if good else None

    def tag(s, kind, A, x):
        at = s.kid, s.i, s.own, kind if s.keeps("kind in the tag") else 0, A if s.keeps("set in the tag") else 0
        if (at, id(x)) not in TAGS:
            TAGS[at, id(x)] = H("kept", *at, x.tolist() if x.dtype == object else x.tobytes(), size=32), x  # no step changes an array in place
        return TAGS[at, id(x)][0]

    @lru_cache(64)
    def derive(s, A):
        six = sum(6 // len(set(A) - set(U)) * p for U, p in s.pieces.items())
        key = s.shape(six)
        s.base(key, "key check")
        return key | dict(rest=six, share=six[:5].ravel() * pow(6, -1, Q) % Q)

    def keep(s, A): return {(kind, A): (x, s.tag(kind, A, x)) for kind, x in s.derive(A).items()}

    @step("store")
    def load(s, store):
        s.read(store["record"])
        s.i, s.seeds, s.pairs, s.own, s.pieces, s.kept, s.at = s.name, store["seeds"], store["pairs"], store["own"], store["pieces"], store["kept"], None
        return s.kid

    @step("pid", "keepers?", "d?")
    def roots(s, pid, keepers=None, d=None):
        """Steps 1 and 2 are ideal. A pool has one block, and this step starts a new pool."""
        s.need(keepers_are_formed=keepers is None, d_is_formed=d is None)
        active, own_keepers, size, own_d = s.net.pools[pid]
        s.pid, s.active, s.keepers, s.K, s.d, s.sent, s.tries, s.at = pid, active, keepers or own_keepers, size, d or own_d, None, [], "rooted"
        if s.i in active:
            if s.kept:
                s.need(tag=lambda: all(s.kept[kind, active][1] == s.tag(kind, active, s.kept[kind, active][0]) for kind in ("rest", "share", "kappa", "inv", "phi")))
            s.key = {kind: x for (kind, A), (x, _) in s.kept.items() if A == active} or s.derive(active)
            seed, mask = H("draw", s.own, pid, 3, s.fresh()), 0 if s.ideal else s.value(0, "early", pid, s.i)
            g = random.Random(seed) if s.exact else floats(seed)
            for k in range(size):
                if s.exact:
                    hat = fx.direction(g)[0]
                    a, u, salt = fx.rounded(hat, g), g.getrandbits(32), g.randbytes(32)
                else:
                    hat = g.standard_normal(257)
                    hat /= np.linalg.norm(hat)
                    a, u, salt = None if s.ideal else obj(np.floor(NORM * hat + g.random(257))) * s.stretch, int(g.integers(M)), g.bytes(32)
                a = a if s.aim is None else s.aim(mask) if callable(s.aim) else s.aim
                s.tries.append(dict(hat=hat, a=a, u=u, salt=salt, leaf=b"" if s.ideal else H("leaf", pid, k, s.i, salt, list(np.append(a, u - M // 2) + mask))))
            masked = s.key["kappa"] + (0 if s.ideal else s.value(0, "kappa", pid, s.i))
            s.base(max(abs(masked)) < s.kappa_top, "step 3")
            s.sent = None if s.ideal else (list(masked), H("node", pid, s.i, [t["leaf"] for t in s.tries]))
        return [s.sent]

    @step("entries")
    def ready(s, entries):
        s.turn("rooted")
        s.base(sorted(entries) == sorted(s.active) and entries.get(s.i) == s.sent, "step 4")
        if not s.ideal:
            s.base(all(len(e[0]) == 128 and len(e[1]) == 64 for e in entries.values()), "step 4")
            s.need(length_of_kappa=all(-s.kappa_top <= x < s.kappa_top for e in entries.values() for x in e[0]))
        s.entries, lst = entries, H("list", s.pid, entries)
        s.tr, s.at = H("turn", lst, s.d, s.net.toss(lst)), "ready"
        return s.tr

    def nonce(s, g, draws, x):
        """Lines 1 to 5 of Nonce, with the image. x holds the values of the rest at the roots."""
        for _ in range(TRIES):
            one, two = (draws() if s.corrupt or s.keeps(rule) else s.once.setdefault(rule, draws()) for rule in ("new bytes for Sample", "new bytes for the rounding"))
            if s.exact:
                c = fx.centre(obj(s.key["rest"].ravel()).reshape(11, 256), 6, tuple(map(Fraction, s.var)), (0, s.key["inv"], s.key["phi"]), g, sample(s.var, random.Random(one)))
                r = random.Random(two)
                y = np.array([fx.round16(v, r) for part in c for v in part])
            else:
                r = floats(one)
                if r.random() < s.net.fail:
                    continue
                n0 = np.rint(r.standard_normal((11, 256)) * np.sqrt(s.V))
                pull = s.key["inv"] * fft(g[:256]) - s.key["phi"] * (x.conj() * fft(n0) / s.V).sum(axis=0)
                y = np.rint(n0 + ifft(x * pull) + 16 * floats(two).standard_normal((11, 256))).astype(np.int64).ravel()
            if (w := s.image(y)).max() < Q - 1:
                return y, w
        raise Refused("endless loop")

    @step()
    def commit(s):
        s.turn("ready")
        seed, s.once = H("draw", s.own, s.pid, 5, s.fresh()), s.net.once.setdefault((s.i, s.keeps("bytes for each block") and s.pid), {})
        g, x = random.Random(seed) if s.exact else floats(seed), None if s.flat else fft(s.key["rest"] / 6)
        for k, t in enumerate(s.tries):
            shift, rot, _ = (0 if s.flat else int(floats(s.tr, k, s.i).integers(M)), None, 0) if s.ideal else twist(s.exact, s.tr, k, s.i)
            l = fx.shell((t["u"] + shift) % M)
            if s.exact:
                rho = fx.radius(l, g)[0]
                t.update(l=l, rho=rho, g=rho * fx.turn(rot, t["hat"]) >> 112)
            else:
                r = 0 if s.flat else chi.isf(CUT + (1 - CUT) * g.uniform(TAILS[l + 1] if l < 15 else 0, TAILS[l]), 257)
                t.update(l=l, rho=int(r * 2**40) << 72, g=r * t["hat"] if s.ideal else r * rot @ t["hat"])
            t["y"], t["w"] = (np.zeros(2816, np.int64), np.zeros(1536, np.int64)) if s.flat else s.nonce(t["g"], (lambda: g.randbytes(64)) if s.exact else (lambda: g.bytes(64)), x)
        s.at = "committed"
        return np.array([t["w"] // 8184 for t in s.tries])

    @step("message", "total")
    def bind(s, message, total):
        s.turn("committed" if s.i in s.active else "ready")
        s.base(total.shape == (s.K, 1536) and 0 <= total.min() and total.max() < 1024, "step 6")
        s.mu, s.total = hashed(s.pk, message), total
        s.net.approved |= set() if s.corrupt else {message}
        s.ct, s.at = H("content", s.tr, s.mu, total), "bound"
        return s.ct

    @step("picks?", "mu?")
    def score(s, picks=None, mu=None):
        s.turn("bound")
        s.mu = s.mu if mu is None or s.keeps("own mu") else mu
        seed = H("draw", s.own, s.pid, 7, s.fresh())
        g = random.Random(seed) if s.exact else floats(seed)
        for k, t in enumerate(s.tries):
            t["pick"] = s.pick(s.mu, s.total[k]) if picks is None or s.keeps("own pick") else (None, None, picks[k], ml.sample_in_ball(PS, picks[k]))
            t["void"] = not t["pick"] or not s.ideal and twist(s.exact, s.tr, k, s.i)[2]
            if not t["void"]:
                t["kc"] = kc = 0 * t["pick"][3] if s.flat and s.ideal else ml.times(t["pick"][3], whole(s.key["kappa"].astype(np.int64))) if s.ideal else sp.ring(s.key["kappa"], t["pick"][3])
                s.base(kc @ kc <= s.B**2, "room")
                if s.exact:
                    t["n"] = int(fx.score(fx.plain(kc, t["g"], s.B), g)[0])
                else:
                    y = (-(kc.astype(float) @ t["g"][:256] + (s.B**2 - kc @ kc)**0.5 * t["g"][256]) / UNIT - (s.B / UNIT)**2 / 2) / STEP + (g.random() + g.random() - 1) / 2**10
                    t["n"] = int(np.floor(y)) + int(g.random() < expm1(STEP * (y % 1)) / expm1(STEP))
            t["o"] = 0 if t["void"] else (t["n"] - (0 if s.ideal else s.rho(k))) % 2**13
        s.at = "scored"
        return [t["o"] for t in s.tries]

    def public(s, k, i, ctilde, o, told={}):
        """What a proof of i reads beside shared values. told holds copies in the proof."""
        own = dict(c=lambda: ml.sample_in_ball(PS, ctilde), shift=lambda: twist(s.exact, s.tr, k, i)[0], O=lambda: matrix(s.exact, s.tr, k, i), tol=lambda: s.theta)
        return dict(B=s.B, half=s.half, o=o) | {x: told[x] if x in told else f() for x, f in own.items()}

    def proof(s, k, x, kappa, pub, ctilde, bend=None):
        v, mask = x - sp.CENTRE + s.masks(0, s.i, k), s.fields(0, s.i, k)
        h = first(s.net, (s.pid, s.i, s.ct, k), ctilde, pub["o"], v)
        *s.ends, sent = fold(s.net, *sp.vectors(x, kappa, s.sums(0, s.i, k), mask[18], pub, weights(s.net, h)), h, mask, None, bend)
        return dict(v=list(v), sent=sent, x=s.ends[0], salt=s.tries[k]["salt"], path=[t["leaf"] for t in s.tries])

    @step("k", "scores")
    def prove(s, k, scores):
        s.turn("scored")
        s.base(0 <= k < s.K and not s.tries[k]["void"] and len(scores) == len(s.active) and scores[s.active.index(s.i)] == s.tries[k]["o"] and s.passes(k, scores), "step 8")
        t, s.k, s.at = s.tries[k], k, "proved"
        if s.ideal:
            s.mine = {}
            return [s.mine]
        pub, x = s.public(k, s.i, t["pick"][2], t["o"]), np.zeros(311, object)
        found = fx.entries(t["a"], t["u"], t["rho"], t["n"], t["kc"], pub["O"], pub["shift"], t["o"], s.sums(0, s.i, k), (s.B, s.half, s.theta))
        s.base(found, "line 4")
        for name, y in found.items():
            x[PLACE[name]] = y
        s.x, s.mine = x, s.proof(k, x, s.key["kappa"], pub, t["pick"][2])
        s.base(all(-top <= y < top for y, top in zip(s.mine["v"], s.top)), "step 8")
        return [s.mine]

    def point(s, k, i, ctilde, o, p):
        s.base({"v", "sent", "x", "salt", "path"} <= p.keys() <= {"v", "sent", "x", "salt", "path", "c", "shift", "O", "tol", "kappa"}, "fields")
        s.need(**{rule: x not in p for x, rule in TOLD.items()})
        s.base(len(p["v"]) == 311 and len(p["sent"]) == 18 and len(p["path"]) == s.K and len(p["salt"]) == 32 and {len(x) for x in p["path"]} == {64}, "step 9")
        s.need(one_encoding=all(0 <= y < P for y in [*p["sent"], p["x"]]), range_of_a_score=0 <= o < 2**13)
        fits = lambda at: all(-top <= y < top for y, top in zip(p["v"][at], s.top[at]))
        s.base(all(fits(PLACE[x]) for x in OTHERS), "lengths")
        s.need(**{rule: fits(at) for rule, at in CLASSES.items()})
        s.need(path=p["path"][k] == H("leaf", s.pid, k, i, p["salt"], p["v"][:258]) and H("node", s.pid, i, p["path"]) == s.entries[i][1])
        s.base(not twist(s.exact, s.tr, k, i)[2], "void")
        masked = p.get("kappa", s.entries[i][0])
        x, kappa, mask = obj(p["v"]) + sp.CENTRE - s.masks(s.i, i, k), obj(masked) - s.value(s.i, "kappa", s.pid, i), s.fields(s.i, i, k)
        h = first(s.net, (s.pid, i, s.ct, k), ctilde, o, p["v"])
        X, Y, Z, h, _ = fold(s.net, *sp.vectors(x, kappa, s.sums(s.i, i, k), mask[18], s.public(k, i, ctilde, o, p), weights(s.net, h)), h, mask, p["sent"])
        return (last(s.net, h, p["x"]) * (X - p["x"]) + p["x"] * Y - Z) % P

    @step("k", "ctilde", "scores", "proofs")
    def answer(s, k, ctilde, scores, proofs):
        active = s.i in s.active
        s.turn("proved" if active else "bound")
        s.base(0 <= k < s.K and len(ctilde) == 48 and len(scores) == len(proofs) == len(s.active) and s.passes(k, scores), "step 9")
        if active:
            at, t = s.active.index(s.i), s.tries[k]
            s.base((k, ctilde, scores[at], plain(proofs[at])) == (s.k, t["pick"][2], t["o"], plain(s.mine)), "step 9")
            s.bare = (t["y"][:1280] + ml.times(t["pick"][3], s.key["share"])) % Q
        if s.ideal:
            return [], s.bare if active else None
        vw, w = s.view(s.ct, k, ctilde, scores, proofs)
        delta = sum(a * s.point(k, i, ctilde, o, p) for a, i, o, p in zip(w, s.active, scores, proofs)) % P
        pad = lambda i: sum((1 if s.i < l else -1) * field(x, "pad", vw, i)[0] for l, x in s.pairs.items())
        parts = [int(s.L[s.i] * (s.value(s.i, "key", vw, i)[0] + s.value(s.i, "blind", (vw, i))[0] * delta) + pad(i)) % P for i in s.keepers]
        return parts, (s.bare + (s.lock(vw, s.i, int(s.value(0, "key", vw, s.i)[0] % P)) if s.i in s.keepers else 0)) % Q if active else None


@lru_cache(None)
def dealt(T, deal=0):
    """Seeds, and at five signers ten stock pieces whose rests pass in the sets that the plays use. deal numbers the keys."""
    g, f = np.random.default_rng(T + 100 * deal), ROWS[T][0]
    seeds, pairs, rho = {U: g.bytes(32) for U in combinations(range(1, T + 1), f)}, {x: g.bytes(32) for x in combinations(range(1, T + 1), 2)}, g.bytes(32)
    while True:
        pieces = {U: g.integers(-4, 5, (11, 256)) for U in seeds} if T == 5 else {}
        probe = Signer(World(), 0)
        probe.read(dict(T=T, exact=False, quick=True, ideal=False, rho=rho, t=np.zeros(1536, np.int64)))
        sixes = [sum(6 // len(set(A) - set(U)) * p for U, p in pieces.items() if i not in U) for A in ((1, 2, 3), (3, 4, 5)) for i in A] if pieces else []
        if all(probe.shape(x) and fx.shape(obj(x.ravel()).reshape(11, 256), 6, tuple(map(Fraction, probe.var)), probe.B) for x in sixes):
            return seeds, pairs, {i: g.bytes(32) for i in range(1, T + 1)}, pieces, rho, probe.image(sum(pieces.values(), np.zeros((11, 256), np.int64)).ravel())


class Lead(Public):
    """The coordinator with the cheaters. It also carries the outputs of the ideal engine."""

    def __init__(s, net, T=5, exact=False, quick=True, ideal=False, corrupt=(1, 2), fault=None, deal=0, **cheat):
        """fault changes the values that signer 3 keeps in its store. cheat sets stretch, flat or aim at the cheaters."""
        super().__init__(net, "coordinator", True)
        seeds, pairs, own, pieces, rho, t = dealt(T, deal)
        s.record = dict(T=T, exact=exact, quick=quick, ideal=ideal, rho=rho, t=t)
        s.read(s.record)
        s.active, s.own_keepers, s.bad, s.every = ((1, 2, 3), (1, 2, 3), corrupt, seeds) if T == 5 else ((1,), (7,), (1,), seeds)
        s.stores = {i: dict(record=s.record, seeds={U: x for U, x in seeds.items() if i not in U}, pairs={sum(p) - i: x for p, x in pairs.items() if i in p}, own=own[i],
                            pieces={U: p for U, p in pieces.items() if i not in U}, kept={}) for i in s.S}
        if T > 5:
            s.stores[1]["kept"] = {("kappa", (1,)): (obj([s.B // 8] + [0] * 127), b""), ("share", (1,)): (np.zeros(1280, np.int64), b"")} | {(x, (1,)): (0, b"") for x in ("rest", "inv", "phi")}
        if fault:
            first_ = Signer(net, 3)
            first_.load(store=s.stores[3])
            s.stores[3]["kept"] = fault(first_.keep((1, 2, 3)) | first_.keep((3, 4, 5)))
        s.who = {i: Signer(net, i, i in s.bad) for i in (s.active if ideal else s.S)}
        for i, p in s.who.items():
            p.load(store=s.stores[i])
            vars(p).update(cheat if i == 1 or ideal and i in s.bad else {})

    def start(s, K, long=None, keepers=None, more=0):
        """A new pool up to the sum of the cells. long: another masked kappa for cheater 1. The request may name keepers, or each d plus more. Gives False at a refusal."""
        s.K, s.pid, who = K, s.net.rng.bytes(64), s.who
        rho = lambda i, k: sum(int(x) % 2 << l for l, x in enumerate(sum(drawn("bit", y, ((s.pid, k), i)) for U, y in s.every.items() if i not in U)))
        E = [int(s.net.rng.geometric(1 - 2**(-1 / 256))) - 1 for _ in range(K)]
        far = 256 * ((s.low + s.high + 8192) // 512)
        s.d = [((e if e < 256 * s.chain else far + e % 256) + (0 if s.ideal else sum(rho(i, k) for i in s.active))) % 2**13 for k, e in enumerate(E)]
        s.net.pools[s.pid] = s.active, s.own_keepers, K, s.d
        s.keepers, s.d = keepers or s.own_keepers, [(d + more) % 2**13 for d in s.d]
        sent = {i: p.roots(pid=s.pid, **dict(keepers=keepers) if keepers else {}, **dict(d=s.d) if more else {}) for i, p in who.items()}
        if None in sent.values():
            return False
        s.entries = {i: sent[i][0] for i in s.active}
        if long:
            s.entries[1] = who[1].sent = (long(who[1]), s.entries[1][1])
        if None in [p.ready(entries=s.entries) for p in who.values()]:
            return False
        s.cells = {i: who[i].commit() for i in s.active}
        return all(x is not None for x in s.cells.values())

    def sign(s, message, claim=None, forge=None, other=None, by_mu=False):
        """The rest of the block. claim gives the score of cheater 1 in an attempt, or None, and forge its proof. other: a message for whose challenges the coordinator asks, or whose mu it names."""
        who, total = s.who, sum(s.cells.values()) % 1024
        s.ct = [p.bind(message=message, total=total) for p in who.values()][0]
        picks = [s.pick(hashed(s.pk, other or message), x) for x in total]
        if None in picks:
            return None
        scores = {i: who[i].score(**dict(mu=hashed(s.pk, other)) if by_mu else dict(picks=[p[2] for p in picks]) if other else {}) for i in s.active}
        if None in scores.values():
            return None
        for k in range(s.K):
            n = claim(who[1], k) if claim else who[1].tries[k]["n"]
            listed = [(n - who[1].rho(k)) % 2**13 if i == 1 and claim else scores[i][k] for i in s.active] if n is not None else None
            if listed and s.passes(k, listed):
                break
        else:
            return None
        proofs = [who[i].prove(k=k, scores=listed) if i != 1 or not forge else [None] for i in s.active]
        if None in proofs:
            return None
        proofs = [p[0] for p in proofs]
        if forge:
            s.call = k, picks[k][2], listed, proofs
            proofs[0] = who[1].mine = forge(s, who[1], k, n, listed)
            who[1].k, who[1].at = k, "proved"
        got = {i: p.answer(k=k, ctilde=picks[k][2], scores=listed, proofs=proofs) for i, p in who.items()}
        if None in got.values():
            return dict(opened=False)
        out = dict(k=k, n=n, c=picks[k][3], ctilde=picks[k][2], scores=listed, proofs=proofs, z={i: got[i][1] for i in s.active}, opened=True)
        if s.ideal:
            return out
        vw = s.view(s.ct, k, picks[k][2], listed, proofs)[0]
        keys = {i: sum(x[0][r] for x in got.values()) % P for r, i in enumerate(s.keepers)}
        out["opened"] = all(keys[i] == who[i].value(0, "key", vw, i)[0] % P for i in s.keepers if i not in s.bad)
        out["z"] = z = {i: (got[i][1] - (s.lock(vw, i, keys[i]) if i in keys else 0)) % Q for i in s.active}
        if not s.quick:
            offset, w1, ctilde, c = picks[k]
            out["signature"] = st.combine(PS, s.A, s.t1, w1, ctilde, c, (offset + sum(z.values())) % Q)
        return out
