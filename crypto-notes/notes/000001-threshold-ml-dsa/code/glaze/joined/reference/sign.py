"""Sections 4 and 7 of specs/glaze-joined.md: steering, and the steps of a block that all forms share."""
import hashlib
from math import isqrt

import numpy as np

import draws
from draws import J
from glaze_joined import C, P, PP, cut, get, le, need, num, q

ROOTS = np.exp(1j * np.pi * np.outer(np.arange(256), 2 * np.arange(128) + 1) / 256)
KEPT = {}
hedge = lambda key, step, request, fresh: need(any(fresh), "zero bytes") or J.D("hedge", key.pairs[key.i], key.g, le(key.i, 2), bytes([step]), request, fresh)
head = lambda pool, b: pool.sid[:8] + le(b, 4)
commit_request = head
depth = lambda r: (r.Kb - 1).bit_length()
message_digest = lambda group, message: hashlib.shake_256(hashlib.shake_256(group.pk).digest(64) + b"\0\0" + message).digest(64)
pad = lambda r, ctx, seed, k: np.frombuffer(J.H("cell-pad", ctx, seed, le(k, 2)).read(512 * r.k), "<u2").astype(np.int64) % 2048
admissible = lambda r, c: 10**4 * (np.rint((abs(c @ ROOTS) ** 4).sum(-1) / 128).astype(np.int64) - r.tau**2) <= r.spread**2


def put(values, bits):
    v = np.asarray(values, np.uint64)[:, None] >> np.arange(bits, dtype=np.uint64) & np.uint64(1)
    return np.packbits(v.astype(np.uint8).ravel(), bitorder="little").tobytes()


def take(data, count, bits, top=None):
    need(len(data) == (count * bits + 7) // 8, "length")
    b = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little")
    v = b[:count * bits].reshape(count, bits).astype(np.int64) @ (1 << np.arange(bits))
    need(not b[count * bits:].any() and (top is None or v.max() < top), "a value is too large")
    return v


def kept(name, make, *key):
    if (name, key) not in KEPT:
        KEPT[name, key] = make()
    return KEPT[name, key]


def steer(group, mu, x):
    """SteerJ, with the 32 centrings and the 1,024 choices side by side. Gives score, ctilde, U and w1, or None."""
    r, F, A = group.row, group.F, group.A
    A0, T = kept("tables", lambda: (np.vstack([draws.cyclic(a[0]) for a in A]), np.vstack([draws.cyclic(p + 32 >> 6) for p in group.t0])), group.pk)
    W, r0 = (4092 * x + 2046 * r.size) % q, (((isqrt(r.dev2**2 + r.tau * 2**26 // 12) * 24 // 10) << 16) // q) >> 4
    cost = np.array([max(r0 - min(u, 256 - u), 0) ** 2 for u in range(256)], np.int32)
    V = (W[:, None] + np.array([np.concatenate([C.rot(list(a[1]), b) for a in A]) for b in range(32)]).T) % q
    g = (F.D @ ((J.phase(V[:256]) + 128 >> 8) % 16) + 8) % 16 - 8
    for j in range(191, -1, -1):
        g[j] = C.sgn(g[j] - 16 * (C.sgn(512 * g[j] + F.Mu[j] @ g[j + 1:] + 4096, 32) >> 13), 16)
    y = C.sgn(F.Y.T @ g, 24) >> 4
    c1 = C.coarse(J.phase((V + (A0 @ y).astype(np.int64)) % q) + 2048).astype(np.uint8)
    b, e = divmod(int(np.argmin([cost[F.c0 + c].sum(1) for c in c1.T])), 512)
    U = np.zeros((r.l, 256), np.int64)
    U[1][b], U[0] = 1, (y[:, b] + (1 if e < 256 else -1) * np.array(C.rot(F.v0, e % 256)) + (q - 1) // 2) % q - (q - 1) // 2
    hi, lo = J.decompose((W + np.ravel(J.times(A, U))) % q)
    near, moves = np.argsort(-abs(lo), kind="stable")[:10], np.zeros((1024, 256 * r.k), np.int32)
    moves[:, near] = (np.arange(1024)[:, None] >> np.arange(10) & 1) * np.where(lo[near] >= 0, 1, -1)
    w1 = (hi + moves) % 16
    names = [hashlib.shake_256(mu + v.tobytes()).digest(r.hb) for v in (w1[:, ::2] + 16 * w1[:, 1::2]).astype(np.uint8)]
    c = np.array([C.ball(v, r.tau) for v in names], float)
    good = np.flatnonzero(admissible(r, c))[:1 if x[0] % 256 == 0 else None]
    if not len(good):
        return None
    r1, gap = (r.dev2 * 24 // 10) >> 6, 4092 - abs((lo >> 6) - 8184 * moves[good] + (c[good] @ T.T).astype(np.int64))
    a = np.maximum(r1 - abs(gap), 0) ** 2
    scores = np.where(gap >= 0, a, 2 * r1 * r1 - a).sum(1)
    return int(scores.min()), names[good[scores.argmin()]], U, w1[good[scores.argmin()]].astype(np.int64)


pick = lambda group, mu, x: kept("pick", lambda: steer(group, mu, x), group.sn, group.pk, mu, x.tobytes())
shape = lambda group, key: kept("shape", lambda: draws.Shape(group, key), group.sn, key.g, key.i, tuple(key.set))
leaf = lambda sid, b, k, total: J.D("sum-leaf", sid, le(b, 4), le(k, 2), total)
bound = lambda commitments, root: J.D("bound", J.D("pads-listed", *commitments), root)
window = lambda r, total: r.level <= total % P < r.level + r.window


class Block:
    """One block at one party."""

    def __init__(s, group, key, pool, b):
        s.group, s.key, s.pool, s.b, s.r, s.ctx = group, key, pool, b, group.row, J.context(pool.sid, key.i, b)
        s.attempts = range(b * s.r.Kb, (b + 1) * s.r.Kb)

    def coins(s, step, request, fresh): return hedge(s.key, step, s.ctx + request, fresh)[:32]
    def headed(s, request, size): need(request[:12] == head(s.pool, s.b) and len(request) == size, "head or length")
    def content_of(s): return J.D("content", s.pool.last, s.pool.toss, le(s.b, 4), b"".join(le(i, 2) for i in s.pool.set), s.mu, s.bound)

    def commit(s, request, fresh):
        s.headed(request, 12)
        d, toss, i = J.H("commit", s.ctx, s.coins(2, request, fresh)), s.pool.toss, s.key.i
        s.seed, s.fixed = d.read(32), [draws.fix(s.ctx, s.pool.seeds[s.b], a) for a in s.attempts]
        turned = draws.turned(toss, i, s.b, np.array([f[0] for f in s.fixed]).T)
        s.rho, s.latent, s.nonce, out = [], [], [], J.D("pad-commit", s.ctx, s.seed)
        for k, a in enumerate(s.attempts):
            s.rho.append(draws.radius(d, *s.fixed[k][2:], J.shifts(toss, i, a)))
            s.latent.append(s.rho[k] * turned[:, k] >> 96)
            y, cells = shape(s.group, s.key).nonce(d, s.latent[k])
            s.nonce.append(y)
            out += put((cells + pad(s.r, s.ctx, s.seed, k)) % 2048, 11)
        s.radius = [x + 2**85 >> 86 for x in s.rho]
        return out

    def reveal(s, request, message):
        s.headed(request, 76)
        s.mu, s.bound = message_digest(s.group, message), request[12:]
        s.content = s.content_of()
        return s.seed

    def score(s, request, fresh):
        s.headed(request, 12 + s.r.Kb * s.r.hb)
        d, s.picks, s.scores, s.void = J.H("score", s.ctx, s.coins(3, request, fresh)), cut(request[12:], s.r.hb), [], []
        for k, a in enumerate(s.attempts):
            c = np.array(C.ball(s.picks[k], s.r.tau))
            s.void.append(not admissible(s.r, c))
            units = 0 if s.void[k] else shape(s.group, s.key).score(d, c, s.latent[k], s.rho[k])
            need(units is not None, "kappa c passes b")
            s.scores.append(0 if s.void[k] else (s.pool.E[a] + units) % P)
        return J.put(s.scores)

    def called(s, request, offset=0):
        """The tests of Prove. Gives k, the pick, the packed scores and the scores."""
        r, T, place = s.r, len(s.pool.set), list(s.pool.set).index(s.key.i)
        cb, d = 352 * r.k, depth(r)
        s.headed(request, 14 + cb + 64 * d + 32 * T + (11 * T + 1) // 2)
        k, total, rest = num(request[12:14]), request[14:14 + cb], request[14 + cb:]
        path, seeds, packed = cut(rest[:64 * d], 64), cut(rest[64 * d:64 * d + 32 * T], 32), rest[64 * d + 32 * T:]
        need(k < r.Kb, "place")
        scores, ctx = get(packed, T), [J.context(s.pool.sid, i, s.b) for i in s.pool.set]
        root = J.up(leaf(s.pool.sid, s.b, k, total), k, path, J.sum_node)
        need(bound([J.D("pad-commit", c, x) for c, x in zip(ctx, seeds)], root) == s.bound, "the bound digest")
        need(seeds[place] == s.seed and scores[place] == s.scores[k] and not s.void[k], "the own seed or score")
        need(window(r, sum(scores) + offset), "the window")
        made = pick(s.group, s.mu, (take(total, 256 * r.k, 11) - sum(pad(r, c, x, k) for c, x in zip(ctx, seeds))) % 2048)
        need(made and made[1] == s.picks[k], "the pick")
        return k, made, packed, scores

    def respond(s, k, label):
        r, key = s.r, s.key
        c = C.ball(s.picks[k], r.tau)
        z = s.nonce[k] + np.concatenate([J.mul(c, p) for p in key.share[:r.l]]) % PP * pow(key.scale, -1, PP)
        for j in (j for j in s.pool.set if j != key.i):
            raw = np.frombuffer(J.H("mask", key.pairs[j], label).read(2560 * r.l), "<u2").reshape(-1, 5).astype(np.int64)
            z += (1 if j > key.i else -1) * (raw @ np.array([2 ** (16 * e) % PP for e in range(5)]) % PP)
        return put(z % PP, 20)


class Desk:
    """One block at the coordinator."""

    def __init__(c, group, pool, b, replies):
        c.group, c.pool, c.b, c.r, c.head = group, pool, b, group.row, head(pool, b)
        cells = sum(take(x[64:], 256 * c.r.k * c.r.Kb, 11) for x in replies) % 2048
        c.cells, c.commitments = cells.reshape(c.r.Kb, -1), [x[:64] for x in replies]
        c.sums = [put(x, 11) for x in c.cells]
        c.levels = [[leaf(pool.sid, b, k, x) for k, x in enumerate(c.sums)] + [bytes(64)] * (2 ** depth(c.r) - c.r.Kb)]
        while len(c.levels[-1]) > 1:
            c.levels.append([J.sum_node(*c.levels[-1][i:i + 2]) for i in range(0, len(c.levels[-1]), 2)])

    def reveal_request(c): return c.head + bound(c.commitments, c.levels[-1][0])

    def opened(c, message, seeds):
        """The arguments of pick for each attempt."""
        ctx, c.seeds = [J.context(c.pool.sid, i, c.b) for i in c.pool.set], seeds
        need([J.D("pad-commit", x, s) for x, s in zip(ctx, seeds)] == c.commitments, "a seed")
        return [(message_digest(c.group, message), (x - sum(pad(c.r, t, s, k) for t, s in zip(ctx, seeds))) % 2048) for k, x in enumerate(c.cells)]

    def score_request(c, message, seeds):
        c.picks = [pick(c.group, *x) for x in c.opened(message, seeds)]
        c.steered = [p[0] if p else 2**64 - 1 for p in c.picks]
        return c.head + b"".join(p[1] if p else bytes(c.r.hb) for p in c.picks)

    def take_scores(c, replies): c.scores = list(zip(*[get(x, c.r.Kb) for x in replies]))
    def passing(c, offsets=None): return [k for k, x in enumerate(c.scores) if c.picks[k] and window(c.r, sum(x) + (offsets[k] if offsets else 0))]
    def call(c, offsets=None): return min(c.passing(offsets), key=lambda k: c.steered[k], default=None)

    def prove_request(c, k):
        path = b"".join(level[k >> i ^ 1] for i, level in enumerate(c.levels[:-1]))
        return c.head + le(k, 2) + c.sums[k] + path + b"".join(c.seeds) + J.put(c.scores[k])

    def combine(c, k, replies):
        need(c.group.u0 is None, "no run here has a recentred key")
        total = sum(take(x, 256 * c.r.l, 20, PP) for x in replies)
        try:
            return J.combine(c.r, c.group.A, c.group.pk, c.picks[k], put(total % PP, 20))
        except J.Refused:
            return None
