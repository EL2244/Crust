"""Verdict under lasting keys, at the sizes of ML-DSA-65 (proofs/resets-lift-seeds.md, Table 5, link keys for Verdict).

Run: python3 resets_links_verdict.py   (under a minute)
A key generation among four holders with f = 1 and no folds, as in section 5 of specs/seed-engine.md. All pass on the true view, which opens rho and t. Holder 3 is good and falls after its period.
The others are copied before the reply to rho, and the three copies send Verdict on each of 118 other views. Elimination alone needs these, and guesses on a few coefficients need fewer.
Real: ExpandA, points of the key, the four lines of t in groups of eleven lanes under hashed weights, and blinds and pads in the check field. SHAKE256 stands for F.
Ideal: all other rows modulo q and the ties are true, so each adds a polynomial with a zero at 0. The false row of rho lies in the ring of bits, whose Verdict has blinds and pads of its own.
The rounds after rho hold no list, so a copy takes any replies there, and they are left out.
The fall shows the seeds, the share and the pair keys of holder 3, and no link key. The seeds and the recorded replies give its term on each view.
"""
import hashlib
import sys

import numpy as np
from numba import njit

from _ntt_layers import intt, ntt
from _seed_fields import F, Q
from _sets import Set, centre, message_rep, power2round

S, rng, GOOD, bad = Set(65), np.random.default_rng(1), 3, []
H = lambda *x, size=64: hashlib.shake_256(repr(x).encode()).digest(size)
element = lambda n, *label: F.values(H(*label, size=F.size(n)), n)
scale = lambda a, x: a % Q * x % Q
WEIGHT = {0: 4, 1: -6, 2: 4, 3: -1}      # Lagrange weights at 0 of the points 1 to 4


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


class Holders:
    def __init__(w, links):
        w.key, w.links = S.keygen(rng), links
        w.slope = [rng.integers(0, Q, w.key[x].shape) for x in ("s1", "s2")]
        w.lasting, w.link = ({(a, b): rng.bytes(32) for a in range(4) for b in range(a + 1, 4)} for _ in range(2))
        w.seed = rng.bytes(32)      # stands for the seeds of blinds and of all other wires

    def term(w, j, rho, told):
        """The weighted term of holder j toward holder 3, from its own points, on the view with these replies. Blinds do not read the view."""
        x, g = j + 1, H("view", rho, told.tobytes())
        s1, s2 = ((w.key[k] + x * r) % Q for k, r in zip(("s1", "s2"), w.slope))
        line = np.pad((intt(S.mat(S.expand_a(rho), ntt(s1))) + s2 - told).reshape(4, 384) % Q, ((0, 0), (0, 1))).reshape(140, 11)
        rest, tie, blind = element(2, w.seed, "true rows", g), element(1, w.seed, "tie"), element(4, w.seed, "blinds")
        tested = (F.dot(weights(g), line) + scale(x, rest[:1]) + scale(x * x, rest[1:])) % Q
        return scale(WEIGHT[j], F.mul((blind[:1] + scale(x, blind[1:2])) % Q, tested) + F.mul((blind[2:3] + scale(x, blind[3:])) % Q, scale(x, tie)))

    def send(w, j, rho, told): return (w.term(j, rho, told) + pads(w.link if w.links else w.lasting, j, range(4), H("view", rho, told.tobytes()))) % Q
    def fall(w): return {p: k for p, k in w.lasting.items() if GOOD in p}, lambda rho, told: w.term(GOOD, rho, told)


def weights(g): return element(140, "weights", g)
def pads(keys, j, among, g): return sum((1 if j < l else -1) * element(1, keys[min(j, l), max(j, l)], "verdict", GOOD, g) for l in among if l != j) % Q


@njit
def power(a, e):
    out = 1
    while e:
        if e & 1: out = out * a % Q
        a, e = a * a % Q, e >> 1
    return out


@njit
def solve(M):
    """Elimination on all columns but the last. Gives the rank, whether the other rows hold, and the last column."""
    n, r = M.shape[1] - 1, 0
    for c in range(n):
        p = r
        while p < len(M) and M[p, c] == 0: p += 1
        if p == len(M): continue
        row = M[p].copy(); M[p] = M[r]; M[r] = row * power(row[c], Q - 2) % Q
        for i in range(len(M)):
            if i != r and M[i, c]:
                t = Q - M[i, c]
                for k in range(c, n + 1): M[i, k] = (M[i, k] + t * M[r, k]) % Q
        r += 1
    return r, not M[r:, n].any(), M[:n, n]


def attack(w, count=117):
    """The coordinator records Verdict toward holder 3 on one view with a known error, and on views with a false rho beside the true t."""
    rho, t, A = w.key["rho"], w.key["t"], w.key["A"]; off = t.copy(); off[0, 0] = (off[0, 0] + 1) % Q
    views = [(rho, off)] + [(H("false rho", i, size=32), t) for i in range(count)]
    seen = [sum(w.send(j, *v) for j in range(3)) for v in views]
    keys, own = w.fall()
    opened = [(x + own(*v) + pads(keys, GOOD, range(4), H("view", v[0], v[1].tobytes()))) % Q for x, v in zip(seen, views)]
    unblind, rows = F.mul(-weights(H("view", rho, off.tobytes()))[:1] % Q, F.inv(opened[0])), []
    for (r, _), x in zip(views[1:], opened[1:]):
        o = weights(H("view", r, t.tobytes())); u = np.stack([F.mul(o, np.eye(11, dtype=np.int64)[a:a + 1]) for a in range(11)], 1).reshape(4, 385, 11)[:, :384].reshape(1536, 11).T.reshape(11, 6, 256)
        D = intt(S.expand_a(r) - A); D = ntt(np.concatenate([D[..., :1], -D[..., :0:-1]], -1))      # the transpose of a product by D
        rows.append(np.c_[intt((ntt(u)[:, :, None] * D % Q).sum(1) % Q).reshape(11, 1280), F.mul(x, unblind)[0]])
    rank, holds, s = solve(np.concatenate(rows))
    return rank, holds, centre(s.reshape(5, 256))


def forges(w, s1):
    """A signature on a new message from this s1 and public values, under OpenSSL's verifier."""
    if abs(s1).max() > S.ETA: return False
    k = w.key; key = dict(A=k["A"], s1=s1, s2=centre(k["t"] - S.times(k["A"], s1)), t0=power2round(k["t"])[1]); mu = message_rep(k["pk"], b"new")
    sig = next(x for _ in range(999) for x in [S.attempt(key, mu, rng.integers(-S.G1 + 1, S.G1 + 1, (5, 256)))[0]] if x)
    return S.stock_verify(k["pk"], b"new", sig)


for links in (False, True):
    w = Holders(links); rank, holds, s1 = attack(w); got, signs = bool((s1 == w.key["s1"]).all()), forges(w, s1)
    check(f"{'control, ' * links}Verdict under {'link' if links else 'lasting'} keys, on 118 views: 1287 equations in 1280 unknowns have rank {rank} and {'agree' if holds else 'do not agree'}, "
          f"s1 is {'the true one' if got else 'not found'}, and a signature on a new message {'verifies' if signs else 'is not made'}", got == signs == holds != links)
sys.exit(bool(bad))
