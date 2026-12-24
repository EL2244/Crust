"""The birthday search against Verdict when its labels lack the last digest (proofs/pingo-coin.md, the last row of Table 4), on short elements.

Run: python3 shared_coin_birthday.py   (about three minutes)

Real: values from set seeds, ranks in GF(2^8), one masked product, Open and Verdict as in sections 2 and 4, with T = 2f + 1 signers, f cheaters, pads and a chain on SHAKE256.
Smaller than the text: an element has n = 16 to 48 bits in place of 256. One product XY with no weight stands for the circuit and the levels, and a drawn X for the value that holds the last mask.
The coordinator adds D to the reply at the product and splits the reply to Open. A move reads messages and the seeds that a cheater holds. It wins if all honest signers pass on the false product.
The two controls repeat the last step on the same state. The search on lists of pairs is Wagner's. Its work is about its count of calls.
The search on a subspace makes fewer calls of the chain. Its work is 2^n at three and at four honest signers and 2^(n/2) at eight, and the last two cases run at one size.
"""
import hashlib
import sys
from itertools import combinations
from math import log2

import numpy as np

from _shared_coin import MUL

TAIL = {16: 0x2B, 24: 0x1B, 32: 0x8D, 48: 0x2D}  # the field is GF(2)[z] modulo z^n plus this tail
u64, xor, bad = lambda x: np.asarray(x, np.uint64), np.bitwise_xor.reduce, []


class Field:
    def __init__(F, n):
        F.n, F.mask = n, np.uint64(2**n - 1)
        z = lambda k: F.power(2, 2**k)
        assert z(n) == 2 and all(F.mul(z(n // p) ^ u64(2), F.inv(z(n // p) ^ u64(2))) == 1 for p in (2, 3) if n % p == 0)  # the modulus is irreducible
        small = F.power(np.arange(2, 300), (2**n - 1) // 255)  # elements of the subfield GF(2^8)
        root = next(x for x in small if xor([F.power(x, k) for k in (8, 4, 3, 1, 0)]) == 0)
        F.rank = u64([xor([F.power(root, k) for k in range(8) if j >> k & 1] + [u64(0)]) for j in range(256)])
        assert (F.mul(F.rank[:, None], F.rank) == F.rank[MUL]).all()

    def mul(F, a, b):
        a, b = np.broadcast_arrays(u64(a), u64(b))
        if not a.ndim:
            a, b, out = int(a), int(b), 0
            for i in range(F.n - 1, -1, -1):
                out = out << 1 ^ (out >> F.n - 1) * (2**F.n + TAIL[F.n]) ^ a * (b >> i & 1)
            return u64(out)
        out = np.zeros(a.shape, np.uint64)
        for i in range(F.n - 1, -1, -1):
            out = (out << u64(1)) & F.mask ^ (out >> u64(F.n - 1)) * u64(TAIL[F.n]) ^ a * (b >> u64(i) & u64(1))
        return out

    def power(F, a, e):
        out = u64(1)
        for bit in bin(e)[2:]:
            out = F.mul(out, out)
            out = F.mul(out, a) if bit == "1" else out
        return out

    def inv(F, a): return F.power(a, 2**F.n - 2)
    def draw(F, count, *label): return np.frombuffer(hashlib.shake_256(repr(label).encode()).digest(8 * count), np.uint64) & F.mask

    def weight(F, at, node, nodes):
        """The Lagrange weight of one rank at the rank at."""
        up, down = u64(1), u64(1)
        for m in set(nodes) - {node}:
            up, down = F.mul(up, F.rank[at ^ m]), F.mul(down, F.rank[node ^ m])
        return F.mul(up, F.inv(down))

    def link(F, r, g, e):
        """One call gives the digest and the coin of a round."""
        x = hashlib.shake_256(repr(("chain", r, g, int(e))).encode()).digest(72)
        return x[:64], int.from_bytes(x[64:], "little") & int(F.mask)


class Signer:
    """The place j with the seeds in sets and pairs. With the seeds of the cheaters alone it gives the known part of a point."""

    def __init__(s, F, T, j, sets, pairs, pid):
        s.F, s.T, s.j, s.pid = F, T, j, pid
        s.sets, s.pairs = {U: x for U, x in sets.items() if j not in U}, {p: x for p, x in pairs.items() if j in p}
        members, inverse = np.array(list(s.sets)), F.inv(F.rank[:T + 1])
        s.phi = u64(1)
        for u in members.T:
            s.phi = F.mul(s.phi, F.mul(F.rank[u ^ j], inverse[u]))
        s.L = F.weight(0, j, range(1, T + 1))
        s.X, s.Y, s.mu = s.point(3, "draw", pid)

    def point(s, count, *label): return xor(s.F.mul(s.phi[:, None], np.array([s.F.draw(count, x, U, *label) for U, x in s.sets.items()])))
    def pad(s, *label): return xor([s.F.draw(1, x, p, *label)[0] for p, x in s.pairs.items()])
    def pads(s, name): return u64([s.pad("verdict", name, v) for v in range(s.T + 1)])
    def product(s): return s.F.mul(s.L, s.F.mul(s.X, s.Y) ^ s.mu) ^ s.pad("pad", 1, s.pid)

    def open(s, e):
        s.Z, s.g = e ^ s.mu, s.F.link(1, s.pid, e)[0]
        return s.F.mul(s.L, s.X) ^ s.pad("pad", 2, s.g)

    def verdict(s, x, digest=True):
        """Without the rule, the labels of blinds and pads read the digest before Open."""
        s.last, gamma = s.F.link(2, s.g, x)
        name = s.last if digest else s.g
        delta = s.F.mul(gamma, s.X ^ x) ^ s.F.mul(x, s.Y) ^ s.Z
        part = s.F.mul(s.L, s.F.mul(s.point(s.T + 1, "blind", name), delta)) ^ s.pads(name)
        s.own = part[s.j]
        return {v: part[v] for v in range(1, s.T + 1) if v != s.j}

    def passes(s, reply): return bool(reply == s.own)


def join(a, b, bits):
    """All pairs of places at which a and b agree in their low bits."""
    low = u64(2**bits - 1)
    order = np.argsort(b & low)
    first, after = np.searchsorted((b & low)[order], a & low), np.searchsorted((b & low)[order], a & low, "right")
    i = np.repeat(np.arange(len(a)), after - first)
    return i, order[np.concatenate([np.arange(x, y) for x, y in zip(first, after) if y > x] or [np.zeros(0, int)])]


def opened(n, f, D, seed):
    """Signers after a reply at the product that is false by D, and the true sum at Open."""
    F, S, rng = Field(n), range(1, 2 * f + 2), np.random.default_rng(seed)
    sets, pairs, pid = {U: rng.bytes(32) for U in combinations(S, f)}, {p: rng.bytes(32) for p in combinations(S, 2)}, rng.bytes(64)
    who = {j: Signer(F, len(S), j, sets, pairs, pid) for j in S}
    e = xor([x.product() for x in who.values()]) ^ u64(D)
    return F, who, xor([x.open(e) for x in who.values()]), sets, pairs


def true_replies(D):
    F, who, X, *_ = opened(32, 3, D, 0)
    sent = {j: x.verdict(X) for j, x in who.items()}
    return sum(who[v].passes(xor([sent[j][v] for j in who if j != v])) for v in who)


def play(n, f, dim, seed):
    """Honest signers that pass with the rule dropped, under the rule, and with the rule dropped on shifts that the search did not pick; their digests in the first case; calls of the search.
    Each honest signer j gets X + delta_j. The sum of a_j delta_j must be zero, which cancels the hidden part of Y, and the sum of t_j(delta_j) must be D, which cancels that of each blind."""
    rng, C = np.random.default_rng([seed, 1]), tuple(range(1, f + 1))
    D = u64(rng.integers(1, 2**n))
    F, who, X, sets, pairs = opened(n, f, D, seed)
    T, g, honest = len(who), who[1].g, [j for j in who if j not in C]
    sets, pairs = {U: x for U, x in sets.items() if U != C}, {p: x for p, x in pairs.items() if set(p) & set(C)}  # what the cheaters hold
    part = {j: Signer(F, T, j, sets, pairs, who[1].pid) for j in honest}
    through = lambda zero, of, j: xor([F.mul(F.weight(j, m, (0,) + C), y) for m, y in [(0, zero)] + [(c, of(who[c])) for c in C]])
    phi = {j: F.weight(j, 0, (0,) + C) for j in honest}
    lp = {j: F.mul(part[j].L, phi[j]) for j in honest}
    at, W = {j: through(X, lambda c: c.X, j) for j in honest}, {j: through(D, lambda c: F.mul(X, c.Y) ^ c.Z, j) for j in honest}
    coin = lambda d: u64([F.link(2, g, y)[1] for y in X ^ d])
    known = lambda j, d, gamma: F.mul(gamma, at[j] ^ X ^ d) ^ F.mul(d, part[j].Y)
    ratio = lambda u, w: F.mul(F.mul(lp[u], phi[u]), F.inv(F.mul(lp[w], phi[w])))  # a_u / a_w, an element of GF(2^8)

    def lists():
        """Lists of pairs (u, w) with delta_w = delta_u a_u / a_w, and one entry of each list."""
        two = list(zip(honest[::2], honest[1::2]))
        size = 2 * round(2**(n / (1 + log2(len(two)))))
        shift = {j: x for u, w in two for d in [u64(rng.integers(1, 2**n, size))] for j, x in ((u, d), (w, F.mul(ratio(u, w), d)))}
        t = [xor([F.mul(lp[j], known(j, shift[j], coin(shift[j]))) for j in x]) for x in two]
        t[0] = t[0] ^ D
        if len(two) == 2:
            pick = next(zip(*join(t[0], t[1], n)), None)
        else:
            (a, b), (c, d) = join(t[0], t[1], n // 3), join(t[2], t[3], n // 3)
            pick = next(((a[i], b[i], c[k], d[k]) for i, k in zip(*join(t[0][a] ^ t[1][b], t[2][c] ^ t[3][d], n))), None)
        return pick and {j: shift[j][i] for x, i in zip(two, pick) for j in x}, size * len(honest)

    def subspace():
        """All shifts lie in one subspace over GF(2^8), so one call serves all signers. In each group of three or four signers the last shift follows from the others."""
        at_ = np.arange(256**dim)
        d = xor([F.mul(F.rank[at_ >> 8 * k & 255], rng.integers(1, 2**n)) for k in range(dim)])
        gamma = coin(d)
        t = {j: F.mul(lp[j], known(j, d, gamma)) for j in honest}
        times = lambda u, w: sum(MUL[np.flatnonzero(F.rank == ratio(u, w))[0], at_ >> 8 * k & 255].astype(int) << 8 * k for k in range(dim))
        if len(honest) == 3:
            u, v, w = honest
            P, Q = times(u, w), times(v, w)
            pick = next(((i, k, P[i] ^ Q[k]) for i in at_[1:] for k in np.flatnonzero(t[v] ^ t[w][Q ^ P[i]] == t[u][i] ^ D)), None)
        else:
            sums, places = [], []
            for u, v, w, x in zip(*[iter(honest)] * 4):
                i, k, l = np.ix_(at_, at_, at_)
                m = times(u, x)[i] ^ times(v, x)[k] ^ times(w, x)[l]
                sums.append((t[u][i] ^ t[v][k] ^ t[w][l] ^ t[x][m]).ravel()), places.append(m.astype(np.uint8).ravel())
            hit = np.intersect1d(sums[0] ^ D, sums[1] if f == 7 else u64([0]), return_indices=True)[1:1 + len(sums)]
            pick = [y for x, m in zip(hit, places) for y in (x[0] >> 16, x[0] >> 8 & 255, x[0] & 255, m[x[0]])] if len(hit[0]) else None
        return pick and {j: d[i] for j, i in zip(honest, pick)}, len(d)

    delta, calls = None, 0
    while not delta or len(set(delta.values())) < len(honest):
        delta, more = subspace() if dim else lists()
        calls += more

    def verdict(delta, digest):
        sent = {j: who[j].verdict(X ^ delta[j], digest) for j in honest}
        name = {j: F.link(2, g, X ^ delta[j])[0] if digest else g for j in honest}
        blind, pads = {j: F.mul(part[j].L, part[j].point(T + 1, "blind", name[j])) for j in honest}, xor([part[j].pads(name[j]) for j in honest])
        A = xor([F.mul(blind[j], W[j] ^ known(j, delta[j], F.link(2, g, X ^ delta[j])[1])) for j in honest])
        B = xor([F.mul(blind[j], F.mul(phi[j], delta[j])) for j in honest])
        Y = F.mul(xor([sent[j][1] for j in honest]) ^ pads[1] ^ A[1], F.inv(B[1]))  # the sum toward cheater 1 gives the hidden part of Y
        return sum(who[v].passes(A[v] ^ F.mul(Y, B[v]) ^ pads[v] ^ xor([sent[j][v] for j in honest if j != v])) for v in honest)

    won = verdict(delta, False)
    digests = len({who[v].last for v in honest})
    return won, verdict(delta, True), verdict({j: F.mul(F.rank[2], x) for j, x in delta.items()}, False), digests, calls


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


if __name__ == "__main__":
    check("true replies among seven signers: all pass on a true product, and none on a false one", (true_replies(0), true_replies(1)) == (7, 0))
    for n, f, dim, part, more in ((24, 3, 0, 2, 4), (32, 3, 0, 2, 4), (24, 7, 0, 3, 5), (48, 7, 0, 3, 5), (16, 2, 1, 2, 3), (32, 2, 2, 2, 3), (24, 3, 1, 3, 3), (48, 7, 1, 6, 3)):
        won, under, other, digests, calls = zip(*[play(n, f, dim, seed) for seed in range(2)])
        text = "%s, %d honest signers, %d bits: all pass in %d of 2 plays, with %d digests; %d signers pass under the rule, and %d on other shifts; 2^%.1f calls at most, within 2^(n/%d + %d)"
        check(text % ("subspace" if dim else "lists of pairs", f + 1, n, won.count(f + 1), min(digests), sum(under), sum(other), log2(max(calls)), part, more),
              set(won) == set(digests) == {f + 1} and sum(under + other) == 0 and log2(max(calls)) <= n / part + more)
    sys.exit(1 if bad else 0)
