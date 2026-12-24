"""Parties of the toy on the inputs of the plain rule. pooled_lack_inputs_toy.py plays them.

A dealt key on pairs at 3 of 4, with shares modulo q, signs for ML-DSA-65 under the plain rule, with a file for each pool. Engine, batch proof and steps 9 to 14 are one ideal desk:
it takes latents that meet the relation, picks on their sums and opens the seeds of a true pass. A file is eight offsets on column 0, shells have 12 bits, and reals are in floating point.
"""
from functools import lru_cache
from itertools import combinations
from math import lcm, sqrt

import numpy as np
from numpy.polynomial.hermite_e import hermeval
from scipy.optimize import linprog
from scipy.special import ndtri

import _fips204 as ML
from _group_keys import GRID, W, Key
from _inputs_kit import H, Party, Refused, flow, rising, step

N, T, K, Q, SHORT, CELL, OM2, FILE, BITS = 4, 3, 8, ML.Q, 2**20 - 3, 4092, 0.03, 8 * 768, 12
CLASS, RHO = Key(T, N, 2), 4 * np.repeat([7.2, 1.475], [5, 6])[:, None]
SIG = np.sqrt(np.repeat([115000**2 / T, 20000**2 / T - CELL**2 / 12], [5, 6]))[:, None]
tw = np.exp(1j * np.pi * np.arange(256) / 256)
F, G = (lambda a: np.fft.fft(a * tw)), (lambda a: (np.fft.ifft(a) / tw).real)
times = lambda c, v: np.rint(G(F(c) * F(v))).astype(np.int64)
timesq = lambda c, v: ML.intt(ML.ntt(c) * ML.ntt(v) % Q)
stream = lambda *a: np.random.default_rng(list(flow(32, *a)))
He = lambda n, x, v: v ** (n / 2) * hermeval(x / np.sqrt(v), [0] * n + [1])
poly = lambda a, x, v: sum(a[n] * He(n, x, v) for n in range(5))
MEAN = 256 * CLASS.variance(T) * float(((RHO / SIG) ** 2).sum()) / (1 - OM2)


def envelope(v):
    top = v + 6 * sqrt(v)
    x, grid = np.linspace(-1.3 * top, top, 400), [v * (1 + s * 0.44) for s in (-1, -0.5, 0, 0.5, 1)]
    rows = np.vstack([-np.array([He(n, x, g) for n in range(5)]).T for g in grid])
    aim = np.array([(n == 0) + 3e-4 * (He(n, np.array(top), v) + He(n, np.array(-top), v)) for n in range(5)])
    return tuple(linprog(aim, A_ub=rows, b_ub=np.concatenate([-(1.016 * np.exp(x - g / 2) + 0.001) for g in grid]), bounds=[(None, None)] * 5).x)


LINES = {n: dict(m=m * MEAN, R=R, L=1.9, a=envelope(49 * T * m * MEAN)) for n, m, R in ((1, 1.6, 12.0), (2, 1.0, 11.0))}
LINES[3] = dict(LINES[1], L=1.8)


def design(rest, m):
    """Gamma at the roots and the verdict: targets, the fill from below, and the caps."""
    target = np.maximum((abs(F(rest) / SIG) ** 2).sum(0) / (1 - OM2), 0.031 * m)
    low, high = 0.0, m
    for _ in range(50):
        mid = (low + high) / 2
        low, high = (mid, high) if np.maximum(target, mid).mean() <= m else (low, mid)
    gam = np.maximum(target, low)
    return gam, bool(target.mean() <= m and gam.std() <= 0.4 * m and gam.max() <= 5.4 * m)


def lagrange(points, at=0):
    return [int(np.prod([(at - y) * pow(x - y, -1, Q) % Q for y in points if y != x], dtype=object) % Q) for x in points]


def rest(seeds, salt, i, S):
    root = lambda g: H(g, [seeds[g]])
    copy = lambda z, x: np.rint(stream("copy", salt, z, x, root(x)).standard_normal((11, 256)) * RHO * sqrt(CLASS.alpha[len(z)]) * 2**GRID)
    d = lcm(*range(1, CLASS.m + 1))
    return np.floor(sum(float(w) * copy(z, x) for (z, x), w in CLASS.rest(i, S, CLASS.weights(T)).items()) * d / 2**GRID + 0.5) / d


@lru_cache(8)
def matrix(pk): return ML.expand_a(pk[:32])
def image(pk, v): return ML.intt(ML.mat(matrix(pk), ML.ntt(v)))


@lru_cache(8)
def column(pk):
    """The images of the monomials on column 0."""
    return image(pk, np.pad(np.eye(256, dtype=np.int64)[:, None], ((0, 0), (0, 4), (0, 0)))).reshape(256, -1)


@lru_cache(64)
def tables(pk, file):
    b = np.frombuffer(file, np.uint8).reshape(8, 256, 3).astype(np.int64)
    move = np.zeros((8, 5, 256), np.int64)
    move[:, 0] = ML.centre(b[..., 0] + (b[..., 1] << 8) + (b[..., 2] << 16), 2**24)
    used = move[:, 0].any(0)
    return move, move[:, 0][:, used] @ column(pk)[used] % Q


def passes(f, L):
    ev, U = np.linalg.eigh(L * np.eye(K) - (f @ f.conj().T).real / 128)
    if ev[0] <= 0:
        return False
    g = (U / np.sqrt(ev)).T @ f
    a = (g[:, None] * g[None].conj()).real.reshape(K * K, 128)
    a -= a.mean(1)[:, None]
    return np.linalg.eigvalsh(a @ a.T)[-1] <= 128 / 0.16


@lru_cache(64)
def rule(pk, file, mu, cells, size, L):
    """The plain rule: the best offset, 8K strings, the filter, and the first block that passes. It gives None on a void nonce."""
    move, shift = tables(pk, file)
    a = (np.frombuffer(cells, np.int64) * CELL + size * CELL // 2 + shift) % Q
    low = ML.centre(a, 2 * ML.G2)
    best = (np.maximum(62000 - (ML.G2 - abs(low)), 0.0) ** 2).sum(1).argmin()
    a, low, kept = a[best], low[best], []
    near, high = np.argsort(-abs(low), kind="stable")[:6], ML.high_bits(a)
    for n in range(8 * K):
        w1 = high.copy()
        w1[near] = (w1[near] + (n >> np.arange(6) & 1) * np.where(low[near] >= 0, 1, -1)) % 16
        ct = ML.challenge(mu, w1)
        c = ML.sample_in_ball(ct)
        e = abs(F(c)[1:129]) ** 2
        if sqrt(((e - 49) ** 2).mean()) <= 1.1 * 49 and e.max() <= 6.5 * 49:
            kept.append((w1, ct, c))
        if len(kept) == K:
            if passes(np.array([F(x[2])[1:129] for x in kept]) / 7, L):
                return move[best], kept
            kept = []


def scores(line, c, latent, gam):
    xi, v = -c @ latent, (abs(F(c)) ** 2 * gam).mean(1)
    return np.exp(xi - v / 2), poly(line["a"], xi, v)


class Desk:
    """The ideal parts. A statement is proved only if it is true."""

    def __init__(d, net): d.net, d.sealed, d.proved, d.calls, d.seen, d.seeds = net, {}, set(), {}, {}, {}

    def prove(d, sid, party, listed, index, toss, m, g, gam):
        shell = (index + shifts(toss, party, len(index))) % 2**BITS
        fits = (ndtri(shell / 2**BITS) <= g).all() and (g <= ndtri((shell + 1) / 2**BITS)).all() and listed[0] == H("index", sid, party, index, listed[1])
        if fits and abs(gam.mean() / m - 1) < 1e-6 and gam.std() <= 0.4 * m and 0.03 * m <= gam.min() and gam.max() <= 5.4 * m:
            d.sealed[sid, party] = np.rint(G(np.sqrt(gam) * F(g)) * 4096) / 4096, gam
            d.proved.add((sid, party, listed[0], toss, m))

    def pick(d, sid, n, party, S, view, line, c):
        """Once all members have called on one view, line and block, the coordinator sees k (None for high) and b."""
        calls = d.calls.setdefault((sid, n), {})
        calls[party] = H(view, line, c)
        if len(calls) == len(S) and len(set(calls.values())) == 1:
            w, p = scores(line, c, sum(d.sealed[sid, i][0][n] for i in S), sum(d.sealed[sid, i][1] for i in S))
            ends, u = np.cumsum(p), d.net.rng.random() * line["R"]
            k = int((ends <= u).sum())
            d.seen[sid, n] = dict(k=k if k < K else None, b=int(k < K and u - ends[k] + p[k] < w[k]), over=ends[-1] > line["R"], view=view)

    def release(d, sid, n, party, S, view, k, seed):
        got, true = d.seeds.setdefault((sid, n), {}), d.seen.get((sid, n))
        got[party] = seed if true and (view, k, 1) == (true["view"], true["k"], true["b"]) else None
        return [got[i] for i in S] if len(got) == len(S) and None not in got.values() else None


def shifts(toss, party, count): return stream("shifts", toss, party).integers(0, 2**BITS, (count, 256))
def ring(modulus, *a): return stream(*a).integers(0, modulus, (5, 256))


class Dealer(Party):
    def deal(s, rows, sets):
        s.need(whole_line_at_the_dealer=all(LINES.get(n) == r for n, r in rows.items()))
        while True:
            key = s.fresh(64)
            seeds, salt = {g: H(key, "seed", g) for z in (1, 2) for g in combinations(range(N), z)}, H(key, "salt")
            every = sets or list(combinations(range(N), T))
            if not s.keeps("the check of this file at the deal") or all(design(rest(seeds, salt, i, S), r["m"])[1] for r in rows.values() for S in every for i in S):
                break
        step_ = CLASS.m * 2**GRID
        own = lambda i: np.rint(stream("copy", salt, (i,), (i,), H((i,), [seeds[i,]])).standard_normal((11, 256)) * RHO * sqrt(CLASS.alpha[1]) * 2**GRID)
        s.s = sum((own(i) + np.rint(stream(key, "noise", i).standard_normal((11, 256)) * step_ * sqrt(W)) + step_ // 2) // step_ for i in range(N)).astype(np.int64)
        rho, top = H(key, "rho"), stream(key, "f").integers(0, Q, (T - 1, 5, 256))
        t1, _ = ML.power2round((image(rho, s.s[:5] % Q) + s.s[5:]) % Q)
        s.pk, s.t1, s.seeds, s.salt = ML.pk_encode(rho, t1), t1, seeds, salt
        return [dict(rows=rows, sets=sets, pk=s.pk, salt=salt, me=i, seeds={g: x for g, x in seeds.items() if i in g},
                     share=(s.s[:5] + sum(a * (i + 1) ** (e + 1) for e, a in enumerate(top))) % Q, pairs={j: H(key, "pair", sorted((i, j))) for j in range(N) if j != i}) for i in range(N)]


class Signer(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.turn, s.nonces, s.approved, s.shelf = None, {}, set(), {}

    def keeps(s, rule):
        """A corrupt party forms its values as the honest ones do, and skips only the tests."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def enter(s, turn, request):
        due, s.turn = s.turn, None
        if due != turn:
            raise Refused("turn")
        s.view = H(s.view, request)

    @step("rows", "sets", "pk", "salt", "me", "seeds", "share", "pairs")
    def take(s, **key):
        s.need(whole_line_at_the_holder=all(LINES.get(n) == r for n, r in key["rows"].items()))
        s.key = key
        return True

    @step("row", "S", "count", "file")
    def start(s, row, S, count, file):
        k = s.key
        if not (rising(S) and k["me"] in S and 0 <= S[0] and S[-1] < N and len(file) == FILE and row in LINES):
            raise Refused("form")
        s.need(listed_row=row in k["rows"], size_of_the_set=len(S) == T, listed_set=not k["sets"] or S in k["sets"])
        s.line, s.S, s.count, s.file = k["rows"].get(row, LINES[row]), S, count, file
        s.rest = rest(k["seeds"], k["salt"], k["me"], S)
        s.gam, good = design(s.rest, s.line["m"])
        s.need(verdict_at_Keys=good)
        digest = H("basis", k["pk"][:32], file)
        s.task = H("task", k["pk"], row, s.line, S, count, digest if s.keeps("the digest in the task") else b"")
        s.tables = s.shelf.setdefault((digest if s.keeps("tables are filed under the digest") else b"", k["pk"], row if s.keeps("tables are filed under the row") else 0), (file, len(S), s.line["L"]))
        s.mine, s.turn, s.view, s.nonces = s.fresh(), 1, b"", {}
        return s.mine

    @step("nonces")
    def list(s, nonces):
        s.enter(1, nonces)
        if nonces[s.S.index(s.key["me"])] != s.mine:
            raise Refused("own nonce")
        s.id = s.view = H("id", s.task, nonces)
        s.index, s.secret, s.salt = stream(s.fresh()).integers(0, 2**BITS, (s.count, 256)), s.fresh(), s.fresh()
        s.listed, s.turn = (H("index", s.id, s.key["me"], s.index, s.salt), H("secret", s.id, s.key["me"], s.secret)), 2
        return s.listed

    @step("listed")
    def open(s, listed):
        s.enter(2, listed)
        if listed[s.S.index(s.key["me"])] != s.listed:
            raise Refused("own entry")
        s.all, s.turn = listed, 3
        return s.secret

    @step("secrets", "file?")
    def toss(s, secrets, file=None):
        s.enter(3, secrets)
        if any(H("secret", s.id, i, x) != e[1] for i, x, e in zip(s.S, secrets, s.all, strict=True)):
            raise Refused("openings")
        s.need(no_file_at_the_toss=file is None)
        s.file = file or s.file
        s.tossed = H("toss", s.view, H(s.file) if s.keeps("the digest as a part of the toss") else b"")
        shell = (s.index + shifts(s.tossed, s.key["me"], s.count)) % 2**BITS
        s.g = ndtri((shell + stream(s.fresh()).uniform(1e-9, 1, shell.shape)) / 2**BITS)
        s.net.desk.prove(s.id, s.key["me"], (s.listed[0], s.salt), s.index, s.tossed, s.line["m"], s.g, s.gam)
        s.turn = 4
        return True

    @step()
    def check(s):
        s.enter(4, ())
        if any((s.id, i, e[0], s.tossed, s.line["m"]) not in s.net.desk.proved for i, e in zip(s.S, s.all)):
            raise Refused("proofs")
        s.turn = 5
        return True

    def state(s, n, want):
        if s.turn != 5 or not 0 <= n < s.count or s.nonces.get(n, {}).get("at", 0) != want:
            raise Refused("state")
        s.nonces.setdefault(n, {})["at"] = 9
        return s.nonces[n]

    def pad(s, n, i, seed): return stream("pad", s.id, n, i, seed).integers(0, 2048, 1536)

    @step("n")
    def commit(s, n):
        run, un, w = s.state(n, 0), F(s.rest) / SIG / np.sqrt(s.gam), F(stream(s.fresh()).standard_normal((11, 256)))
        nn = np.minimum((abs(un) ** 2).sum(0), 1)
        y = np.rint(SIG * G(un * F(s.g[n]) + w - (1 - np.sqrt(1 - nn)) / nn * (un.conj() * w).sum(0) * un)).astype(np.int64)
        run.update(at=1, y=y, seed=s.fresh())
        cells = ((image(s.key["pk"], y[:5] % Q) + y[5:]) % Q // CELL).reshape(-1)
        return (cells + s.pad(n, s.key["me"], run["seed"])) % 2048, H("pad", s.id, n, s.key["me"], run["seed"])

    @step("n", "total", "pledges", "message")
    def reveal(s, n, total, pledges, message):
        if message not in s.approved:
            raise Refused("approval")
        run = s.state(n, 1)
        if pledges[s.S.index(s.key["me"])] != H("pad", s.id, n, s.key["me"], run["seed"]):
            raise Refused("own pledge")
        mu = ML.message_rep(s.key["pk"], message)
        run.update(at=2, mu=mu, total=total, pledges=pledges, view=H("content", s.id, s.view, n, s.S, mu, total, pledges))
        return run["seed"]

    @step("n", "seeds", "file?")
    def steer(s, n, seeds, file=None):
        run = s.state(n, 2)
        if any(H("pad", s.id, n, i, x) != e for i, x, e in zip(s.S, seeds, run["pledges"], strict=True)):
            raise Refused("seeds")
        cells = (run["total"] - sum(s.pad(n, i, x) for i, x in zip(s.S, seeds))) % 2048
        s.need(no_file_at_the_rule=file is None)
        if (got := rule(s.key["pk"], file or s.tables[0], run["mu"], cells.tobytes(), *s.tables[1:])) is None:
            raise Refused("void")
        run.update(at=3, c=np.array([x[2] for x in got[1]]), view=H(run["view"], seeds))
        s.net.desk.pick(s.id, n, s.key["me"], s.S, run["view"], s.line, run["c"])
        return True

    @step("n", "k", "b")
    def answer(s, n, k, b):
        run, me = s.state(n, 3), s.key["me"]
        if b != 1 or k not in range(K):
            raise Refused("ended")
        seed, label = s.fresh(27), H(run["view"], k)
        z = run["y"][:5] + timesq(run["c"][k], lagrange([i + 1 for i in s.S])[s.S.index(me)] * s.key["share"] % Q)
        z += sum((1 if j > me else -1) * ring(Q if s.keeps("masks in the ring of the shares") else SHORT, "mask", s.key["pairs"][j], label) for j in s.S if j != me)
        z += ring(Q if s.keeps("the lock in the ring of the shares") else SHORT, "lock", s.id, n, me, seed)
        s.net.nonce[s.id, n, me] = run.pop("y")
        s.net.opened[s.id, n] = s.net.desk.release(s.id, n, me, s.S, run["view"], k, seed)
        return z % Q
