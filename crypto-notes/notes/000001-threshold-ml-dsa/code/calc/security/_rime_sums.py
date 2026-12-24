"""Searches on challenges, for the plays in which a coalition chooses the sum of commitments in Rime.

ML-DSA has 2^225 or 2^257 challenges, so no search on them runs. Inside cut() all parties and the verifier draw challenges
from a smaller set, and no other step changes. The counts for the true sets come from tree_work(), whose figures
searches on small sets meet for sums of 1, 3 and 7 challenges. One expected solution comes with chance 0.63."""
import hashlib
import importlib.util
from dataclasses import replace
from functools import cache
from math import comb, erfc, exp, log, log2, pi, sqrt
from pathlib import Path

from _rime_play import *

BOUNDS = Path(__file__).resolve().parents[1] / "bounds"
sys.path.append(str(BOUNDS))
_spec = importlib.util.spec_from_file_location("open_sessions", BOUNDS / "open-sessions.py")
sessions = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sessions)


def shake(data, size): return hashlib.shake_256(data).digest(size)


# Smaller sets of challenges.

class Bits:
    """Challenges of the true weight. SampleInBall reads only this many bits of ctilde."""

    def __init__(self, bits): self.bits, self.size = bits, bits
    def value(self, ctilde): return int.from_bytes(ctilde[:8], "little") % 2**self.bits
    def challenge(self, old, level, ctilde): return old(level, le(self.value(ctilde), 8))


class Places:
    """Challenges with tau signs on the first n places, n at most 64, drawn as SampleInBall draws, on bytes cut to six bits."""

    def __init__(self, n, tau): self.n, self.tau, self.size = n, tau, log2(comb(n, tau)) + tau

    def many(self, ctildes):
        data = np.frombuffer(b"".join(shake(x, 136) for x in ctildes), np.uint8).reshape(-1, 136)
        signs, rows, at = np.unpackbits(data[:, :8], axis=1, bitorder="little"), np.arange(len(data)), np.full(len(data), 8)
        c = np.zeros((len(data), self.n), np.int8)
        for e, i in enumerate(range(self.n - self.tau, self.n)):
            j = data[rows, at] % 64
            while (late := j > i).any():
                at += late
                j = data[rows, at] % 64
            at += 1
            c[rows, i] = c[rows, j]
            c[rows, j] = 1 - 2 * signs[:, e].astype(np.int8)
        return c

    def challenge(self, old, level, ctilde): return np.concatenate([self.many([ctilde])[0], np.zeros(256 - self.n, np.int8)]).astype(np.int64)


def cut(space): return changed("sample_in_ball", space.challenge)


def accepted(g, ctx, message, sig):
    """ML-DSA.Verify of the reference, on the set of challenges in force."""
    return bool(sig) and fips.verify.__wrapped__(g.P.suite.level, g.pk, ctx, message, sig)


def remembered():
    """The offset of Steer reads only the places inside the buckets of HighBits, so a table by these places saves time."""
    table = {}

    def best(old, P, rho, w):
        x = core.phase(np.frombuffer(w, np.int64))
        e = table.setdefault((P, rho, (x % 4096).tobytes()), None)
        if e is None:
            e = table[P, rho, (x % 4096).tobytes()] = old(P, rho, w)[0]
        a0, a1, _ = core.columns(P.suite.level, rho)
        return e, x + core.rotate(a1, e // 512) + core.rotate(a0, e % 512)
    return changed("_best_offset", best)


# The two lists.

def listed_string(P, index): return bytes(P.n2 // 2 - 8) + le(int(index), 8)


def listed(P, mu, count):
    """ctilde for the strings w1 number 0 to count - 1 under an approved message. They differ in their last 16 places."""
    head = hashlib.shake_256(mu + bytes(P.n2 // 2 - 8))
    for index in range(count):
        h = head.copy()
        h.update(index.to_bytes(8, "little"))
        yield h.digest(P.dsa.ctilde)


def cells_for(g, index):
    """The opened cells for which Steer picks string number index, if its challenge passes the filter. With the first
    offset they lie in the middle of their buckets, so no other offset and no moved place scores better."""
    a0, a1, _ = core.columns(g.P.suite.level, g.rho)
    w1 = core.unpack(listed_string(g.P, index), 4)
    return (64 * w1 + (32 - a0.flatten() - a1.flatten() - 32 * g.P.T) // 64) % 1024


def target(g, w, hid=None):
    """Offset and string w1 for a forgery on the known commitment w, by the steering of the reference with no moved place."""
    h = Record(P=replace(g.P, hid=hid or g.P.hid), rho=g.rho)
    index, v = core.best_offset(h, w)
    offset = np.zeros(g.P.n1, np.int64)
    offset[:512] = np.concatenate([core.rotate(np.eye(1, 256, dtype=np.int64), e) for e in (index % 512, index // 512)])
    w1 = (v + 2048) % 2**16 >> 12
    return Record(offset=offset, w1=w1, string=fips.w1_encode(w1))


def never(index): return b"never approved %d" % index


def aimed(g, targets, count, ctx=b""):
    """ctilde for entry number e of the second list: message e // n at target e % n. One mu serves all n targets."""
    tr, n = shake(g.pk, 64) + bytes([0, len(ctx)]) + ctx, len(targets)
    for e in range(count):
        if e % n == 0:
            mu = shake(tr + never(e // n), 64)
        yield shake(mu + targets[e % n].string, g.P.dsa.ctilde)


def finish(g, aim, message, z, ctx=b""):
    """The signature on this message for the summed response z, if Combine gives one and the verifier accepts it."""
    ctilde = shake(fips.message_hash(g.pk, ctx, message) + aim.string, g.P.dsa.ctilde)
    pick = Record(w1=aim.w1, ctilde=ctilde, c=fips.sample_in_ball(g.P.suite.level, ctilde))
    return accepted(g, ctx, message, core.combine(g, pick, (aim.offset + z) % q))


def matches(a, b):
    """All pairs (i, j) with a[i] = b[j]."""
    order = np.argsort(a, kind="stable")
    low, high = np.searchsorted(a[order], b, "left"), np.searchsorted(a[order], b, "right")
    j = np.repeat(np.arange(len(b)), high - low)
    return order[np.repeat(low, high - low) + np.arange(len(j)) - np.repeat(np.cumsum(high - low) - (high - low), high - low)], j


# Wagner's tree on blocks of places, for c_1 + ... + c_k = c* with k = 2^a - 1.

def tree(lists, targets, blocks):
    """lists holds one list that serves all k places, or k lists. Level l joins pairs of lists and keeps the sums that vanish
    on block l. A sum is kept as one random linear form of each block, mod 2^64. Gives rows (i_1, ..., i_k, e) and the
    number of entries that the joins made."""
    weights, edges, made = np.random.default_rng(0).integers(0, 2**63, sum(blocks), dtype=np.uint64) * 2 + 1, np.cumsum((0, *blocks)), 0

    def leaf(c): return np.stack([c[:, a:b].astype(np.int64).astype(np.uint64) @ weights[a:b] for a, b in zip(edges, edges[1:])], 1), np.arange(len(c))[:, None]

    def join(x, y, level):
        i, j = matches(x[0][:, level], -y[0][:, level])
        if x is y:
            i, j = i[i < j], j[i < j]
        return x[0][i] + y[0][j], np.concatenate([x[1][i], y[1][j]], 1)
    shared = len(lists) == 1
    row = [leaf(c) for c in lists] * (2 if shared else 1) + [leaf(-targets)]
    for level in range(len(blocks)):
        if shared:
            row = ([join(row[0], row[0], level)] * 2 if level < len(blocks) - 1 else []) + [join(row[0], row[-1], level)]
            made += sum(len(x[0]) for x in row[-2:])
        else:
            row = [join(x, y, level) for x, y in zip(row[::2], row[1::2])]
            made += sum(len(x[0]) for x in row)
    return row[-1][1], made


@cache
def levels(blocks, tau):
    """log2 of the chance that 2^j challenges meet the first j blocks, for j = 1 to a."""
    if len(blocks) == 1:
        return [-sessions.ball(blocks[0], tau)]
    return [sessions.chance(2**j, [(blocks[l], sessions.groups(2**j, l + 1)) for l in range(j)], sum(blocks[j:]), sum(blocks), tau) for j in range(1, len(blocks) + 1)]


def tree_sizes(blocks, tau, shared, s, t):
    """log2 of the expected solutions, and of the entries that the joins make, for lists of 2^s and 2^t targets.
    On one shared list a sum of 2^j entries arises in 2^(2^j - 1) orders, and is made once."""
    a, sub = len(blocks), levels(blocks, tau)
    order = lambda j: (2**j - 1) * shared
    pure = [2**j * s + sub[j - 1] - order(j) + (0 if shared else log2(2**(a - j) - 1)) for j in range(1, a)]
    spine = [(2**j - 1) * s + t + sub[j - 1] - sum(map(order, range(j))) for j in range(1, a + 1)]
    return spine[-1], sessions.total(pure + spine)


def tree_work(k, n, tau, solutions=1.0, entry=1.0, shared=True, aim=1.0):
    """The least work, in calls and entries of lists, for this many expected solutions, if an entry of a session's list
    costs entry calls and a target costs aim calls. A descent moves the edges of the blocks. Gives log2 of the work, s, t and the blocks."""
    a = int(log2(k + 1))

    def best(blocks):
        def work(s):
            t = log2(solutions) - tree_sizes(blocks, tau, shared, s, 0)[0]
            return sessions.total([s + log2(entry * (1 if shared else k)), t + log2(aim), tree_sizes(blocks, tau, shared, s, t)[1]]), s, t, blocks
        low, high = 0.0, 140.0
        for _ in range(60):
            x, y = (2 * low + high) / 3, (low + 2 * high) / 3
            low, high = (low, y) if work(x)[0] < work(y)[0] else (x, high)
        return work(low)
    if a == 1:
        return best((n,))
    start = [round(x * n / 256) for x in sessions.PLAIN[49][a - 2][:-1]]
    now = best((*start, n - sum(start)))
    for step in (8, 4, 2, 1):
        while True:
            near = [best(tuple(x + step * ((l == i) - (l == j)) for l, x in enumerate(now[3]))) for i in range(a) for j in range(a) if i != j and now[3][j] > step]
            if min(near)[0] >= now[0] - 1e-9:
                break
            now = min(near)
    return now


# The chance that a sum of nonces passes the verifier's bounds.

def passes_bounds(level, first, gap, offsets):
    """For Gaussian z of variance first and a gap of variance gap between the aimed commitment and A z - c t1 2^d, at the
    best of 2^offsets offsets. The best offset is read off the tilted law of the places inside the buckets at which so
    low a mean number of hints first occurs."""
    p, low_part = fips.MLDSA[level], (np.arange(1024) - 511.5) / 512 * fips.GAMMA2
    count = 256 * p.k
    x = np.array([(erfc((fips.GAMMA2 - u) / sqrt(2 * gap)) + erfc((fips.GAMMA2 + u) / sqrt(2 * gap))) / 2 for u in low_part])
    low, high = 1e-6, 400.0
    for _ in range(60):
        t = (low + high) / 2
        w = np.exp(-t * x)
        mean = (w * x).sum() / w.sum()
        rate = count * (-t * mean - log(w.mean())) + max(0.0, log(t * sqrt(2 * pi * count * ((w * x * x).sum() / w.sum() - mean**2))))
        low, high = (t, high) if rate < offsets * log(2) else (low, t)
    order = np.argsort(x)
    hints = np.eye(1, p.omega + 1)[0]
    for y in x[order][np.searchsorted(np.cumsum(w[order]) / w.sum(), (np.arange(count) + 0.5) / count)]:
        hints = hints * (1 - y) + np.concatenate([[0], hints[:-1]]) * y
    return (1 - erfc((fips.GAMMA1 - p.beta) / sqrt(2 * first)))**(256 * p.l) * hints.sum()


CELL = 2**26 / 12  # the variance of a value inside a cell, and of a coefficient of t0


def rate(P): return exp(-P.places[0].lnMZ / P.places[0].Z)  # 1 / M


def filter_rate(P, count=4000):
    return sum(core.passes_filter(P, fips.sample_in_ball(P.suite.level, fresh(f"filter/{k}", P.dsa.ctilde))) for k in range(count)) / count


def narrow_rate(row, count=96):
    """The share of digits that pass Narrow, on a row (suite, T, N) of a one-round form."""
    P = suites.params(suites.suite_of(row[0]), *row[1:])
    return sum(stamped.narrow(P, [stamped.digits(P, Record(digest=fresh(f"narrow/{n}", 64), bind=b""), j) for j in range(P.K)]) for n in range(count)) / count


def near(found, expected, trials): return abs(found - expected) < 3.5 * sqrt(expected * (1 - expected / trials)) + 2
