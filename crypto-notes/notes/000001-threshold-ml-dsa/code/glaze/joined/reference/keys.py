"""Dealt keys: the big deal of specs/rime-wider.md, section 11, the tests of sections C3 and J3, and the group under the file of the tests."""
import sys
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, lcm
from types import SimpleNamespace

import numpy as np

from rows import NOTE, J, le, need
from glaze_joined import PP, Refused, put, q

sys.path.append(NOTE + "/code/rime/reference")
from core import sample_from

RHO, RAW = b"\1" * 32, open(NOTE + "/specs/reference/glaze-centred-reduced.bin", "rb").read()
BUDGET = {(7, 10): (5026, 20090, 15130, 19520)}  # Table 3a of proofs/glaze.md, in thousandths of the squared widths
W = lambda name, *parts: J.Raw("rime-wider/" + name, b"".join(parts))
mask = lambda S: sum(1 << i for i in S)
centred = lambda x, m=PP: (x + m // 2) % m - m // 2


def sample(r, variances, stream):
    """Rime's Sample in the format of the row, or None."""
    x = sample_from(SimpleNamespace(n1=256 * r.l, n2=256 * r.k), stream.read(64 * 136 * ((r.l + r.k) // 2)), *variances)
    return None if x is None else x.reshape(-1, 256)


def check(r, rest, D):
    """KeyCheck and the test on the length of section J3. Gives kappa."""
    kappa = J.key_check(r, rest, D)
    need(kappa, "KeyCheck")
    for part, w in ((rest[:r.l], r.w1), (rest[r.l:], r.w2)):
        need(int((part.astype(object) ** 2).sum()) >= 256 * len(part) * (w * D) ** 2 * r.v // 10**9 // 2, "a short rest")
    return kappa


def solve(a, b):
    rows = [x + [y] for x, y in zip(a, b)]
    for c in range(len(rows)):
        rows[c] = [v / rows[c][c] for v in rows[c]]
        rows = [x if i == c else [v - x[c] * u for v, u in zip(x, rows[c])] for i, x in enumerate(rows)]
    return [x[-1] for x in rows]


@cache
def weights(T, N, t):
    """The least-squares weights beta(s, a) for t signers, in units of 2^-30, and omega_k."""
    m, (alpha, *v) = N - T + 1, BUDGET[T, N]
    held = {k: comb(t - 1, k - 1) * comb(N - t, m - k) for k in range(1, m + 1)}
    groups = {(s, a): n for s in range(1, m) for a in range(s) if (n := comb(t - 1, a) * comb(N - t, s - 1 - a))}
    c = lambda k, s, a: comb(k - 1, a) * comb(m - k, s - 1 - a)
    cov = [[Fraction(alpha * sum(n * c(k, *x) * c(k, *y) for k, n in held.items()) + (x == y) * v[x[0] - 1] * groups[x]) for y in groups] for x in groups]
    beta = solve(cov, [alpha * sum(Fraction(n * c(k, *x), k) for k, n in held.items()) for x in groups])
    beta = {x: int(b * 2**30 + Fraction(1, 2)) if b >= 0 else -int(-b * 2**30 + Fraction(1, 2)) for x, b in zip(groups, beta)}
    return beta, {k: sum(b * c(k, *x) for x, b in beta.items()) for k in held}


def big(r, seed, S):
    """The key, and share and rest of each member of S, on the scale D. No class here is recentred."""
    T, N, m, budget = r.T, r.N, r.N - r.T + 1, BUDGET[r.T, r.N]
    fractions = [r.w1**2, 10**6, r.w2**2, 10**6] + [x for v in budget for x in (v, 1000)] + [0, 0]
    key = W("big-streams", seed, W("big-spec", le(r.fm, 1), le(T, 2), le(N, 2), *[le(x, 8) for x in fractions]).read(64)).read(64)

    def draw(name, Z, v):
        variances = [((2**17 * v * w * w + 10**9) // (2 * 10**9), 2**16) for w in (r.w1, r.w2)]
        x = sample(r, variances, W("big", key, name, le(mask(Z), 8)))
        return x if x is not None else sample(r, variances, W("big", key, name, le(mask(Z) + 2**63, 8)))
    pieces = {U: draw(b"piece", U, budget[0]) for U in combinations(range(N), m)}
    noises = {G: draw(b"noise", G, budget[s]) for s in range(1, m) for G in combinations(range(N), s) if set(G) & set(S)}
    (beta, omega), D, out = weights(T, N, len(S)), lcm(*range(1, min(m, len(S)) + 1)), []
    for i in S:
        mine = [(len(set(U) & set(S)), x) for U, x in pieces.items() if i in U]
        share = sum(D // k * x for k, x in mine)
        guess = sum(omega[k] * x for k, x in mine) + sum(beta[len(G), len(set(G) & set(S)) - 1] * x for G, x in noises.items() if i in G)
        out.append((share, share - ((D * guess + 2**29) >> 30)))
    return sum(pieces.values()), out, D


def group(r, rho, t, u0=None):
    """The public part at a row, under the file of the tests and a pass of Rate that was not run."""
    A, pk, bd = J.matrix(r, rho), rho + put(((t + 4095) >> 13).ravel().tolist(), 10), J.G("basis", rho, RAW).read(64)
    sn = bytes([r.number]) + J.D("steer-name", r.record, bd, bytes(64))
    return SimpleNamespace(row=r, rho=rho, pk=pk, A=A, t0=(t + 4095) % 8192 - 4095, u0=u0, g=J.G("pool-group", pk).read(64), raw=RAW, F=J.File(RAW, A), sn=sn)


def image(r, rho, s): return (np.array(J.times(J.matrix(r, rho), s[:r.l])) + s[r.l:]) % q


def passing(r, byte):
    """The first of four deals that passes on the first T' parties, as the tests make it, under the matrix of their file."""
    S = tuple(range(r.size))
    for first in range(4):
        seed = J.D("deal-list", bytes([first]) + bytes([byte]) * 31, r.record, le(mask(S), 4))
        s, held, D = big(r, seed, S)
        try:
            kappa = [check(r, rest, D) for _, rest in held]
        except Refused:
            continue
        need((sum(x for x, _ in held) == D * s).all() and abs(s).max() < 2**13, "the shares")
        g = group(r, RHO, image(r, RHO, s))
        pair = lambda i, j: J.H("test-pairs", seed, le(min(i, j), 8), le(max(i, j), 8)).read(32)
        return g, [SimpleNamespace(i=i, set=S, row=r, g=g.g, share=centred(share), rest=rest, scale=D, kappa=kappa[i], pairs=[pair(i, j) for j in range(r.N)])
                   for i, (share, rest) in zip(S, held)]
    need(False, "no deal passes")
