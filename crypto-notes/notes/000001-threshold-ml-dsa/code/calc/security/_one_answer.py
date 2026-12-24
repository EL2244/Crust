"""The search behind "one answer can be enough" (security/randomness-local.md), with its two models.

search() finds k challenges on an approved message that sum to the challenge of a target message, by Wagner's tree on blocks of places. One list serves all k sessions.
At 49 signs this is out of reach, so the plays run it for a smaller set of challenges (ball), or grant an outcome at 49 signs by fixing the answer of SampleInBall at k points of the approved message (granted). The response and its gap depend on the sum of the challenges alone.
work() counts hashed points and list entries, with the saddle point of bounds/open-sessions.py. passes() is the chance that the sum of k responses meets the verifier's bounds after a search among public offsets.
"""
import hashlib
import importlib.util
from math import log, log2, pi, sqrt

from scipy.optimize import brentq
from scipy.special import erfc
from scipy.stats import norm

from _short_keys_kit import *

sys.path.insert(0, str(NOTE / "code" / "calc" / "bounds"))
spec = importlib.util.spec_from_file_location("open_sessions", NOTE / "code" / "calc" / "bounds" / "open-sessions.py")
spec.loader.exec_module(OPEN := importlib.util.module_from_spec(spec))
TRUE_BALL, CELL = R.SampleInBall, 2 * R.GAMMA2
BLOCKS = {3: (133, 123), 7: (119, 57, 80), 15: (110, 52, 36, 58), 31: (103, 48, 34, 27, 44), 63: (97, 46, 32, 25, 21, 35),
          127: (93, 44, 30, 24, 19, 17, 29), 255: (89, 42, 29, 23, 19, 16, 13, 25)}  # found by a local search


# ---- the count of work ----
def sizes(blocks, n, tau, s, t):
    """log2 of the lists at each level: sums of session challenges alone, and sums that hold a target. A list is joined with itself, so each pair counts once."""
    sub = [0] + [OPEN.chance(2 ** j, [(blocks[l], OPEN.groups(2 ** j, l + 1)) for l in range(j)], n - sum(blocks[:j]), n, tau) for j in range(1, len(blocks) + 1)]
    twice = lambda j: sum(2 ** i - 1 for i in range(j))
    return [2 ** j * s - (2 ** j - 1) + sub[j] for j in range(len(blocks))], [t + (2 ** j - 1) * s - twice(j) + sub[j] for j in range(len(blocks) + 1)]
def work(blocks, n, tau, solutions=0, calls=(1, 1)):
    """The least log2 of points and entries for 2^solutions expected solutions, with the sizes of the two first lists. calls holds the price of a point on each list."""
    k, (own, aim) = 2 ** len(blocks) - 1, sizes(blocks, n, tau, 0, 0)
    def at(d):
        s = (solutions - aim[-1] - d) / (k + 1)
        return OPEN.total([x + 2 ** j * s + log2(calls[0]) * (j == 0) for j, x in enumerate(own)] + [x + 2 ** j * s + d + log2(calls[1]) * (j == 0) for j, x in enumerate(aim[:-1])]), s, s + d
    return min(at(d / 10) for d in range(-90, 1))


# ---- a smaller set of challenges ----
def balls(streams, n, tau):
    """SampleInBall with tau signs among n places, on rows of 40 bytes: places and signs."""
    rows, at = np.arange(len(streams)), np.full(len(streams), 8)
    place, bits = np.tile(np.arange(n - tau, n, dtype=np.uint8), (len(streams), 1)), np.unpackbits(streams[:, :8], axis=1, bitorder="little")[:, :tau]
    for e, i in enumerate(range(n - tau, n)):
        while (high := (streams[rows, np.minimum(at, 39)] & n - 1 > i) & (at < 39)).any(): at += high
        j = np.minimum(streams[rows, np.minimum(at, 39)] & n - 1, i)
        place[:, :e][place[:, :e] == j[:, None]] = i
        place[:, e], at = j, at + 1
    return place, (1 - 2 * bits.astype(np.int8))
def ball(n, tau):
    def small(ctilde):
        (place,), (sign,), c = *balls(np.frombuffer(H(ctilde, 40), np.uint8)[None], n, tau), np.zeros(256, np.int64)
        c[place.astype(int) * (256 // n)] = sign
        return c
    return small


def high_part(index): return np.concatenate([np.full(1520, 5), index >> 4 * np.arange(16) & 15]).reshape(K, 256)
def target(index): return b"nobody approved this %d" % index
def hashed(job):
    kind, fixed, tail, a, b = job
    if kind == "sessions":
        head = hashlib.shake_256(fixed + pack(high_part(0), 4)[:760])
        def one(i): h = head.copy(); h.update(i.to_bytes(8, "little")); return h.digest(48)
    else:
        def one(i): return H(R.mu_of(fixed, b"", target(i)) + tail, 48)
    return b"".join(H(one(i), 40) for i in range(a, b))


def join(a, b, level, same):
    """All pairs whose sums vanish on the block of this level. Keys are linear hashes of blocks, modulo 2^64."""
    order = np.argsort(b[:, level])
    key, want = b[order, level], -a[:, level]
    low, count = np.searchsorted(key, want, "left"), np.searchsorted(key, want, "right")
    count -= low
    i = np.repeat(np.arange(len(a)), count)
    j = order[np.arange(len(i)) - np.repeat(np.cumsum(count) - count - low, count)]
    if same: i, j = i[i < j], j[i < j]
    return a[i] + b[j], i, j


def search(mu, tr, w1, n, tau, blocks, s, t):
    """mu is the approved message, and w1 the high part of the sum of the images. It gives solutions (target, k indexes of high parts), the count of hashed points and the sizes of the lists."""
    count, cut = (round(2 ** s), round(2 ** t)), 1 << 15
    jobs = [(kind, fixed, pack(w1, 4), a, min(a + cut, m)) for kind, fixed, m in (("sessions", mu, count[0]), ("targets", tr, count[1])) for a in range(0, m, cut)]
    with multiprocessing.get_context("fork").Pool(4) as pool: streams = np.frombuffer(b"".join(pool.map(hashed, jobs)), np.uint8).reshape(-1, 40)
    weight, keys = np.random.default_rng(0).integers(0, 2 ** 64, n, np.uint64), np.zeros((len(streams), len(blocks)), np.uint64)
    block = np.repeat(np.arange(len(blocks)), blocks)
    for a in range(0, len(streams), 1 << 18):
        place, sign = balls(streams[a:a + (1 << 18)], n, tau)
        term = weight[place] * sign.astype(np.int64).astype(np.uint64)
        for l in range(len(blocks)): keys[a:a + (1 << 18), l] = (term * (block[place] == l)).sum(1)
    own, aim, back, seen = keys[:count[0]], -keys[count[0]:], [], []
    for level in range(len(blocks)):
        seen.append((len(own), len(aim)))
        aim, i, j = join(aim, own, level, False)
        own, *pair = join(own, own, level, True) if level + 1 < len(blocks) else (own, None, None)
        back.append((i, j, pair))
    def leaves(level, x): return [x] if level < 0 else leaves(level - 1, back[level][2][0][x]) + leaves(level - 1, back[level][2][1][x])
    def unfold(level, x): return ([x], []) if level < 0 else (lambda y: (y[0], y[1] + leaves(level - 1, back[level][1][x])))(unfold(level - 1, back[level][0][x]))
    found = [unfold(len(blocks) - 1, x) for x in range(min(len(aim), 20))]
    return [(int(m), [int(x) for x in v]) for (m,), v in found], sum(count), seen + [(0, len(aim))]


def granted(mu, tr, w1, k, net):
    """The outcome of the search at 49 signs. The challenge of the target stays. At k points of the approved message SampleInBall gives this challenge and pairs that cancel."""
    m, index = net.rng.randrange(1 << 30), [net.rng.randrange(1 << 60) for _ in range(k)]
    aim, pairs = TRUE_BALL(H(R.mu_of(tr, b"", target(m)) + pack(w1, 4), 48)), [TRUE_BALL(net.fresh(48)) for _ in range(k // 2)]
    table = dict(zip([H(mu + pack(high_part(i), 4), 48) for i in index], [aim] + pairs + [-c for c in pairs]))
    R.SampleInBall = lambda ctilde: table[ctilde].copy() if ctilde in table else TRUE_BALL(ctilde)
    return m, index


# ---- offsets and bounds ----
def gap_width(k, uy2, bw, us2, pieces, tau=49):
    """The deviation of the gap: k second parts with their rounding, c s2 and c t0."""
    var = lambda u: 12.8 ** 2 * sum(x * x for x in u)
    return sqrt(k * (var(uy2) + (Q / 2 ** bw) ** 2 / 12) + tau * pieces * var(us2) + tau * 2 ** 26 / 12)
def crossing(low, width): return (erfc((R.GAMMA2 - low) / width / sqrt(2)) + erfc((R.GAMMA2 + low) / width / sqrt(2))) / 2
def steer(A, w, width, count):
    """Among count offsets u of two signed monomials, the one at which w + A u expects the fewest hints."""
    table, cols = np.rint(crossing(np.arange(-1023, 1024) * 256.0 + 128, width) * 4096).astype(np.int32), np.array([X(e, A[:, c]) % Q for c in range(L) for e in range(512)], np.int32).reshape(2560, -1)
    best, rng = (1 << 40, 0, 0), np.random.default_rng(1)
    for a in rng.choice(2560, -(-count // 2048), False):
        pick = rng.choice(2560, min(count, 2048), False)
        low = ((w.reshape(-1) + cols[a]) % Q + R.GAMMA2).astype(np.int32) + cols[pick]
        score = table[low % Q % CELL >> 8].sum(1)
        best = min(best, (int(score.min()), int(a), int(pick[score.argmin()])))
    u = np.zeros((L, 256), np.int64)
    for x in best[1:]: u[x // 512, x % 256] += 1 - 2 * (x % 512 >= 256)
    return u


def passes(k, uy1, width, bits):
    """The expected hints after the best of 2^bits offsets, under the tilted law of the low parts, and the chance that the sum passes: at most 55 hints, and the bound on z."""
    p = crossing(np.linspace(-R.GAMMA2, R.GAMMA2, 20001), width)
    def tilt(th):
        e = np.exp(-th * p)
        mean = (p * e).mean() / e.mean()
        return log(e.mean()), mean, (p * p * e).mean() / e.mean() - mean ** 2, (p * (1 - p) * e).mean() / e.mean()
    def tail(th):  # log of the chance that the expected count falls below its tilted mean
        lam, mean, var, _ = tilt(th)
        return 1536 * (lam + th * mean) + log(erfc(x := th * sqrt(768 * var)) / 2) + x * x if (th * sqrt(768 * var)) < 20 else 1536 * (lam + th * mean) - log(th * sqrt(2 * pi * 1536 * var))
    th = brentq(lambda th: tail(th) - log(0.69) + bits * log(2), 1e-9, 400) if bits else 0
    _, mean, spread, var = tilt(th)
    hints = norm.cdf((55.5 - 1536 * mean) / sqrt(1536 * (var + (spread if not bits else 0))))
    return 1536 * mean, hints * (1 - erfc((R.GAMMA1 - R.BETA) / (12.8 * sqrt(k * sum(x * x for x in uy1))) / sqrt(2))) ** 1280


def false_sum(A, w1, pads, bw):
    """The sum at which an honest signer strips these rotated pads and finds the middle of the cells of w1 at the first offset."""
    return (Enc((w1 * CELL - A[:, 0]) % Q, bw) + sum(pads)) % (1 << bw)
def assemble(pk, m, w1, z):
    """The count of hints, and the signature on the target message from the summed response, or None if a bound fails."""
    ctilde = H(R.mu_of(H(pk, 64), b"", target(m)) + pack(w1, 4), 48)
    v = (matvec(R.ExpandA(pk[:32]), z) - mul(R.SampleInBall(ctilde), unpack(pk[32:], 10) << 13)) % Q
    h = (R.HighBits(v) != w1).astype(np.int64)
    return int(h.sum()), R.sigEncode(ctilde, z, h) if h.sum() <= 55 and R.size(z) < R.GAMMA1 - R.BETA else None
