"""Key generation on small groups, on messages, at 17 of 25 on ML-DSA-87 (proofs/glaze-group-keys.md): the five rounds of section 2, and a form in six rounds.

Real: sizes, the matrix A, the modulus q, seeds of sets of h with their dealers, and what roots, points, covers, masks, commitments, tags, P, lst and kid read.
Ideal: the KEM (a table that answers to the seed of the receiver), signatures (a party signs the kid that it forms) and streams (numpy's generator on a hash).
Hashes are SHAKE256 on Python text. A part and a screen are rounded normal values. The tests are (G2) to (G4), (G6), (G6') and (G7).
Left out: (G0), (G1), copies of groups, Sum, the key check (G5), guards, the range and the second forming of z, the rule on g, stores and Load.
"""
import sys
from copy import deepcopy
from hashlib import shake_256
from importlib import import_module
from itertools import combinations
from pathlib import Path

import numpy as np
from numba import njit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
M, combine = import_module("_mldsa"), import_module("_steer").combine  # Rime's shared modules lie in a folder of their own

Q, PS, N, T, L, K = M.Q, M.SETS[87], 25, 17, 1792, 2048
SCREEN, BAR, ALPHA = 900, 5700, {2: 89.37, 3: 91.68}
WIDTH = np.repeat([1.0, 0.663], [L, K])
flat = lambda x: x.tobytes() if isinstance(x, np.ndarray) else [flat(y) for y in x] if isinstance(x, (list, tuple)) else x
H = lambda *parts, size=64: shake_256(repr(flat(parts)).encode()).digest(size)
stream = lambda *parts: np.random.default_rng(list(H(*parts, size=32)))
below = lambda size, *parts: stream(*parts).integers(0, Q, size)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
derives = lambda j, i: (j - i) % N < T  # j derives its point from i
image = lambda a, f: (M.mat_vec(a, f[:L] % Q, M.ZETAS) + f[L:L + K]) % Q


class Refused(Exception): pass


def need(holds, test):
    if not holds:
        raise Refused(test)


def weights(points, at):
    out = []
    for x in points:
        num = den = 1
        for y in points:
            if y != x:
                num, den = num * (at - y) % Q, den * (x - y) % Q
        out.append(num * pow(den, -1, Q) % Q)
    return np.array(out, np.int64)


def through(points, at): return weights(list(points), at) @ np.array(list(points.values())) % Q


def project(*parts):
    bits = np.unpackbits(np.frombuffer(H("project", *parts, size=256 * (L + K) // 4), np.uint8), bitorder="little").astype(np.int64)
    return (bits[0::2] - bits[1::2]).reshape(256, L + K)


class Kem:
    def __init__(k): k.made = {}
    def __deepcopy__(k, memo): return k
    def public(k, seed): return H("ek", seed)

    def encaps(k, ek, coins):
        ct, ss = H("ct", ek, coins), H("ss", ek, coins)
        k.made[ct] = ek, ss
        return ct, ss

    def decaps(k, seed, ct):
        ek, ss = k.made.get(ct, (None, None))
        return ss if ek == k.public(seed) else H("reject", seed, ct)


class Class:
    """The description: form, size of groups and keys."""

    def __init__(c, tied, h, name):
        c.tied, c.h, c.kem, c.size = tied, h, Kem(), L + K + 256 if tied else L
        c.lasting = [H("lasting", name, i) for i in range(N)]
        c.ek = [c.kem.public(s) for s in c.lasting]
        c.did = H("did", tied, h, c.ek)
        c.dealer = {g: g[x % h] for x, g in enumerate(combinations(range(N), h))}

    def __deepcopy__(c, memo): return c
    def box(c, i, j): return [g for g, d in c.dealer.items() if d == i and j in g]
    def root(c, sid, i, j, seeds): return H("root", sid, sorted((i, j)), [seeds[g] for g in c.dealer if i in g and j in g])
    def pad(c, salt, i, j, root): return below(c.size, "point" if derives(j, i) else "cover", salt, i, j, root)
    def agree(c, salt, i, j, root, e): return H("agree", salt, i, j, root, e)
    def opened(c, i, j, cm, ct, ss, box): return dict(zip(c.box(i, j), (lambda b: [b[a:a + 32] for a in range(0, len(b), 32)])(xor(box, H("pad", c.did, i, j, cm, ct, ss, size=len(box))))))


class Party:
    """A run. A message is the value for all and a part for each other party, and a reply is the list of values for all and the parts for this party."""

    def __init__(p, c, i, fresh):
        p.c, p.i, p.at, p.run = c, i, 0, H("run", c.lasting[i], c.did, i, 1, fresh)
        p.others = [j for j in range(N) if j != i]

    def draw(p, kind, x=0, size=64): return H("draw", p.run, kind, x, size=size)

    def go(p, every=None, mine=None, number=None):
        """The next round. A request for another round, or a failed test, ends the run."""
        p.at += 1
        try:
            need(number in (None, p.at), "the order of rounds")
            return getattr(p, ("one", "two", "three", "four", "five", "six")[p.at - 1] if p.c.tied or p.at < 5 else "end")(every, mine)
        except Refused:
            p.at = 99
            raise

    def commit(p, i, coin, cm2): return H("coin", p.c.did, i, coin, cm2)

    def one(p, *_):
        c, i = p.c, p.i
        p.coin, p.coin2 = p.draw(0), p.draw(0, 1)
        p.cm2 = H("later", c.did, i, p.coin2) if c.tied else b""
        p.cm, p.sent, out = p.commit(i, p.coin, p.cm2), {}, {}
        p.seeds = {g: p.draw(1, g, 32) for g, d in c.dealer.items() if d == i}
        for j in p.others:
            ct, ss = p.sent[j] = c.kem.encaps(c.ek[j], p.draw(2, j, 32))
            plain = b"".join(p.seeds[g] for g in c.box(i, j))
            box = xor(plain, H("pad", c.did, i, j, p.cm, ct, ss, size=len(plain)))
            out[j] = ct, box, H("tag", c.did, i, j, p.cm, ct, ss, box)
        return p.cm, out

    def two(p, cms, parts):
        c, i, p.cms, got = p.c, p.i, cms, {}
        need(cms[i] == p.cm, "(G2)")
        for j, (ct, box, tag) in parts.items():
            got[j] = ct, c.kem.decaps(c.lasting[i], ct)
            need(tag == H("tag", c.did, j, i, cms[j], *got[j], box), "(G2)")
            p.seeds.update(c.opened(j, i, cms[j], *got[j], box))
        p.sid = H("view", c.did, cms)
        p.root = {j: c.root(p.sid, i, j, p.seeds) for j in p.others}
        return (p.coin, p.cm2), {j: H("same", p.sid, i, j, *got[j], p.root[j]) for j in p.others}

    def three(p, coins, same):
        c, i = p.c, p.i
        need(all(p.commit(l, *coins[l]) == p.cms[l] for l in range(N)), "(G3)")
        need(all(same[j] == H("same", p.sid, j, i, *p.sent[j], p.root[j]) for j in p.others), "(G4)")
        toss = H("toss", p.sid, [x[0] for x in coins], size=96)
        p.rho, p.salt, p.cm2s, m = toss[:32], toss[32:], [x[1] for x in coins], N - T + 1
        p.a = M.expand_a(PS, p.rho)
        own = stream("copy", p.salt, i, H("root", p.sid, i, p.draw(6))).standard_normal(L + K) * WIDTH * ALPHA[c.h] ** 0.5
        p.part = np.floor((own + stream("centre", p.salt, i, p.draw(5)).standard_normal(L + K) * 8 ** 0.5 * m) / m + 0.5).astype(np.int64)
        screen = np.rint(stream("screen", p.salt, i, p.draw(7)).standard_normal(256) * SCREEN).astype(np.int64)
        f = {0: p.shared(np.r_[p.part, screen] if c.tied else p.part[:L]) % Q}
        f.update({j + 1: c.pad(p.salt, i, j, p.root[j]) for j in p.others if derives(j, i)})
        p.own, p.e = through(f, i + 1), {j: () if derives(j, i) else (through(f, j + 1) + c.pad(p.salt, i, j, p.root[j])) % Q for j in p.others}
        if not c.tied:
            masks = sum((1 if j > i else -1) * below(K, "mask", p.salt, sorted((i, j)), p.root[j]) for j in p.others)
            p.op = (image(p.a, p.part) + masks) % Q, p.draw(3)
            p.com = H("commit", p.sid, i, p.op)
        return (() if c.tied else p.com), {j: (p.e[j], c.agree(p.salt, i, j, p.root[j], p.e[j])) for j in p.others}

    def shared(p, value): return value

    def four(p, coms, parts):
        c, i = p.c, p.i
        need(all(tag == c.agree(p.salt, j, i, p.root[j], e) and (len(e) == 0 or 0 <= e.min() <= e.max() < Q) for j, (e, tag) in parts.items()), "(G6)")
        pad = {j: c.pad(p.salt, j, i, p.root[j]) for j in p.others}
        p.f = (p.own + sum(pad[j] if derives(i, j) else parts[j][0] - pad[j] for j in p.others)) % Q
        if c.tied:
            p.op = image(p.a, p.f), p.draw(3)
            p.com = H("commit", p.sid, i, p.op)
            return (p.com, p.coin2), {}
        need(coms[i] == p.com, "(G6)")
        p.coms = coms
        return p.op, {}

    def five(p, every, _):
        p.coms, coins = [x[0] for x in every], [x[1] for x in every]
        need(p.coms[p.i] == p.com and all(H("later", p.c.did, l, coins[l]) == p.cm2s[l] for l in range(N)), "(G6')")
        p.p = project(p.sid, coins)
        p.z = (p.p @ p.f[:L + K] + p.f[L + K:]) % Q
        return (p.op, p.z), {}

    def six(p, every, _):
        ops, z = [x[0] for x in every], [x[1] for x in every]
        points = {l + 1: np.r_[ops[l][0], z[l]] for l in range(N)}
        first = dict(list(points.items())[:T])
        need((z[p.i] == p.z).all(), "(G7) own z")
        need(all((through(first, x) == v).all() for x, v in points.items() if x > T), "(G7) degree")
        zero = through(first, 0)
        need((M.centred(zero[K:]).astype(float) ** 2).sum() <= 256 * BAR ** 2, "(G7) size")
        return p.end(ops, None, zero[:K], (z, p.p @ below(L + K, "probe", p.salt) % Q))

    def end(p, ops, _, t=None, more=()):
        need(all(H("commit", p.sid, l, ops[l]) == p.coms[l] and 0 <= ops[l][0].min() <= ops[l][0].max() < Q for l in range(N)), "(G7) openings")
        p.t = sum(x[0] for x in ops) % Q if t is None else t
        p.kid = H("id", p.c.did, p.sid, H("list", p.sid, p.coms, more), p.salt, p.rho, p.t)
        p.share, p.pair = p.f[:L], {j: H("pair", p.kid, sorted((p.i, j)), p.root[j]) for j in p.others}
        p.pk = M.pk_encode(p.rho, M.power2round(p.t)[0])
        return p.kid, {}


def reply(sent, j): return [m[0] for m in sent], {i: m[1][j] for i, m in enumerate(sent) if j in m[1]}


def rounds(parties, count, log):
    """So many rounds under an honest relay. The log keeps all messages."""
    for _ in range(count):
        log.append([p.go(*(reply(log[-1], p.i) if log else ())) for p in parties])
    return log


def start(c, name, kind=Party, special=()): return [(kind if i in special else Party)(c, i, H("fresh", name, i)) for i in range(N)]
def certified(log): return len({m[0] for m in log[-1]}) == 1
def rebuilt(shares): return M.centred(through({i + 1: s % Q for i, s in shares.items()}, 0))


def signs(pk, s1, message=b"a message"):
    """Whether the first part and the public key alone give a signature for the verifier of the package cryptography."""
    a, t1, r = M.expand_a(PS, pk[:32]), np.unpackbits(np.frombuffer(pk[32:], np.uint8), bitorder="little").reshape(-1, 10).astype(np.int64) @ (1 << np.arange(10)), stream("sign", pk)
    for _ in range(200):
        y = r.integers(-PS.gamma1 // 2, PS.gamma1 // 2, L)
        w1 = M.decompose(PS, M.mat_vec(a, y % Q, M.ZETAS))[0]
        ctilde = shake_256(M.message_hash(pk, b"", message) + M.w1_encode(PS, w1)).digest(PS.ctilde)
        c = M.sample_in_ball(PS, ctilde)
        sig = combine(PS, a, t1, w1, ctilde, c, (y + M.times(c, s1)) % Q)
        if sig and M.stock_verify(PS, pk, b"", message, sig):
            return True
    return False


def times(a, b):
    """The product of two matrices with entries below q, modulo q. Each sum stays under 2^53."""
    a = a.astype(float)
    return ((a @ (b >> 12).astype(float) % Q).astype(np.int64) * 4096 + (a @ (b & 4095).astype(float) % Q).astype(np.int64)) % Q


@njit(cache=False)
def echelon(m):
    """Rows of m in reduced form, in place, with the right side last. It gives the column of each row, or -1 for a row with no unknown."""
    q, lead = 8380417, np.full(m.shape[0], -1)
    for r in range(m.shape[0]):
        c = 0
        while c < m.shape[1] - 1 and m[r, c] == 0:
            c += 1
        if c == m.shape[1] - 1:
            continue
        lead[r] = c
        inv, x, e = 1, m[r, c], q - 2
        while e:
            if e & 1:
                inv = inv * x % q
            x, e = x * x % q, e >> 1
        for j in range(c, m.shape[1]):
            m[r, j] = m[r, j] * inv % q
        for s in range(m.shape[0]):
            f = m[s, c]
            if s != r and f:
                for j in range(c, m.shape[1]):
                    m[s, j] = (m[s, j] + (q - f) * m[r, j]) % q
    return lead


def dense(a): return np.array([M.mat_vec(a, u, M.ZETAS) for u in np.eye(L, dtype=np.int64)]).T
