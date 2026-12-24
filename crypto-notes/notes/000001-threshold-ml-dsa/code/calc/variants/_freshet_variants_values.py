"""Values for freshet_variants_inputs.py: the two worlds of the toy on tested batches, with elements of the locks, scores and ranks."""
import itertools

import numpy as np

import _fips204 as F
from _inputs_kit import PRIME, H, flow
from _robust_lots_values import Forms, Ring, draws, lag

SHIFTS = [(a, b) for b in range(8) for a in range(0, 512, 64)]      # 64 of the 8,192 shifts, by rising a + 512 b


ZETA = np.array([pow(1753, int(f"{i:08b}"[::-1], 2), F.Q) for i in range(256)])


def ntt(a):
    """The transform of FIPS 204, one layer at a time."""
    a = np.asarray(a, np.int64) % F.Q
    for k in (1 << u for u in range(8)):
        v = a.reshape(a.shape[:-1] + (k, 2, -1))
        t = ZETA[k:2 * k, None] * v[..., 1, :] % F.Q
        a = np.stack([v[..., 0, :] + t, v[..., 0, :] - t], -2).reshape(a.shape) % F.Q
    return a


def intt(a):
    a = np.asarray(a, np.int64) % F.Q
    for k in (128 >> u for u in range(8)):
        v = a.reshape(a.shape[:-1] + (k, 2, -1))
        a = np.stack([v[..., 0, :] + v[..., 1, :], ZETA[k:2 * k][::-1, None] * ((v[..., 1, :] - v[..., 0, :]) % F.Q)], -2).reshape(a.shape) % F.Q
    return a * 8347681 % F.Q


def first(scores, coin):
    """The first place with the least score, or one that the coin picks among them."""
    best = [k for k, x in enumerate(scores) if x == min(scores)]
    return best[0] if coin is None else best[coin % len(best)]


class OnRing(Ring):
    el = 3      # an element of a lock has three values, and multipliers lie in the prime field
    N, simplex, blank = 7, False, np.zeros((6, 256), np.int64)      # parties in a play; whether voters keep the rules of Simplex on nullify votes; w1 of an entry that is not there

    def dot(n, w, v): return int((w * v % n.m).sum() % n.m)
    def same(n, a, b): return np.shape(a) == np.shape(b) and bool((np.asarray(a) % n.m == np.asarray(b) % n.m).all())
    def opens_with(n, element, key): pass
    def low_bits(n, w): return F.centre(w % n.m - 2 * F.G2 * F.high_bits(w))
    def score(n, x, R): return int((np.maximum(0, R + np.abs(x) - F.G2) ** 2).sum())
    def start(n, rho): n.done = {}; super().start(rho)
    def image(n, v): return intt(F.mat(n.A, ntt(v)))
    def times(n, c, v): return intt(ntt(c) * ntt(v) % n.m)
    def t0(n, t): return F.power2round(t % n.m)[1]
    def high(n, w, bw, ab, delta=0): return F.high_bits(n.dec(w, bw) + n.image(n.shift(*ab) + delta))

    def delta(n, seed, wide=True):
        b = np.frombuffer(flow(2048, seed), np.uint8)
        d = (b[b < 252][:1280] % 9).astype(np.int64).reshape(5, 256) - 4
        if not wide:
            d[0, 1:], d[1:] = 0, 0
        return d

    def best(n, w, bw, R, delta=None, coin=None):
        """The shift with the least score, and the high bits. Equal inputs are computed once."""
        at = H(w, bw, R, delta, coin)
        if at not in vars(n).setdefault("done", {}):
            n.done[at] = n.steered(w, bw, R, delta, coin)
        return n.done[at]

    def steered(n, w, bw, R, delta, coin):
        w = n.dec(w, bw) + (0 if delta is None else n.image(delta))
        moved = [(w + n.spin(n.a1[:, 0], a) + n.spin(n.a1[:, 1], b)) % n.m for a, b in SHIFTS]
        k = first([n.score(n.low_bits(x), R) for x in moved], coin)
        return SHIFTS[k], F.high_bits(moved[k])

    def rank(n, w, bw, ab, t0, cs, R, coin=None):
        low = n.low_bits(n.dec(w, bw) + n.image(n.shift(*ab)))
        return first([n.score(low + F.centre(n.times(c, t0)), R) for c in cs], coin)


class OnForms(Forms):
    el = 1      # scores are hashes with four values, so that ties are common
    N, simplex, blank = 7, False, H("none")

    def dot(n, w, v): return sum((x * int(u) for u, x in zip(w, v)), n.values(np.zeros(1))[0])
    def same(n, a, b): return np.shape(a) == np.shape(b) and all(x == y for x, y in zip(np.ravel(a), np.ravel(b)))
    def opens_with(n, element, key): n.opens.append((element[0], key))
    def t0(n, t): return t % 64
    def high(n, w, bw, ab, delta=None): return H("w1", w, delta, ab)
    def delta(n, seed, wide=True): return np.frombuffer(flow(32, seed), np.uint8).astype(np.int64) % 9 * (np.arange(32) < (32 if wide else 1)) - 4
    def shift(n, a, b): return 0

    def best(n, w, bw, R, delta=None, coin=None):
        k = first([H("score", w, delta, ab, R)[0] % 4 for ab in SHIFTS[:8]], coin)
        return SHIFTS[k], H("w1", w, delta, SHIFTS[k])

    def rank(n, w, bw, ab, t0, cs, R, coin=None): return first([H("rank", w, ab, t0, c, R)[0] % 4 for c in cs], coin)


def fit(net, got, degree, least):
    """The senders on a polynomial of this degree that meets at least this many of the values, by a walk over subsets."""
    xs = sorted(got)
    for S in itertools.combinations(xs, degree + 1):
        at = net.move(list(S), xs, [got[x] for x in S])
        on = [x for x, v in zip(xs, at) if net.same(v, got[x])]
        if len(on) >= least:
            return on


def fold(net, got):
    """One value for each sender, by secret weights."""
    flat = {l: np.concatenate([np.ravel(x) for x in v]) if isinstance(v, list) else np.ravel(v) for l, v in got.items()}
    w = net.rng.integers(1, net.m, len(next(iter(flat.values()))))
    return {l: np.array([net.dot(w, v)], object if net.el == 1 else np.int64) for l, v in flat.items()}
