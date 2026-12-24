"""The first part of a variant of pingo_toy.py, which the toys for helpers ahead read: five signers, two corrupt.

Latents, nonces, steering, scores, the check and the locks are real, at true sizes. The coin is dealt from its two alias tables,
floats stand for exact reals, and commitments and pair masks of responses are left out. The file holds the programs and
ends with key generation. It signs nothing and plays no prover.
"""
from itertools import combinations
from math import ceil, expm1, isqrt, log

import numpy as np
from scipy.stats import chi

from _shared_first import CUT, NORM, PS, ROUNDING, STEP, TAILS, WINDOW, margin, rime
from _shared_first_proof import *

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, expand_a, mat_vec, message_hash = _mldsa.Q, _mldsa.ZETAS, _mldsa.expand_a, _mldsa.mat_vec, _mldsa.message_hash
pk_encode, power2round, stock_verify, times = _mldsa.pk_encode, _mldsa.power2round, _mldsa.stock_verify, _mldsa.times

FIRST, SECOND, B, LEVEL, CHAIN, ACTIVE = 107500, 21750, 0.1060, 1.73, 14, (1, 2, 3)
rng, G = np.random.default_rng(5), Group(5, 2, 42, np.random.default_rng(6))
_steer.FILTER[65] = 1001  # the root mean square of |c|^2 - 49 is at most 44.76
VAR = np.repeat([FIRST**2 / 3, SECOND**2 / 3 - ROUNDING], [5, 6])[:, None]
RESERVE = max(1200**2 / VAR[-1, 0], 32 * 1183**2 / VAR[0, 0])
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
BI, LOW, HIGH_END = int(B * UNIT), ceil(LEVEL / STEP), ceil((LEVEL + WINDOW) / STEP)


def alias(ratio):
    """Sixteen masses in proportion to 2^(-ratio j / 256), as thresholds of 43 bits and aliases."""
    from mpmath import mp, mpf
    mp.prec = 200
    w = [mpf(2)**(-mpf(j) * ratio / 256) for j in range(16)]
    n = [int(x / sum(w) * 2**47 + 0.5) for x in w]
    n[0] += 2**47 - sum(n)
    error = max(abs(a / mpf(2)**47 * sum(w) / x - 1) for a, x in zip(n, w))
    small, large, thr, to = [j for j in range(16) if n[j] < 2**43], [j for j in range(16) if n[j] >= 2**43], [2**43] * 16, list(range(16))
    while small:
        s, g = small.pop(), large.pop()
        thr[s], to[s], n[g] = n[s], g, n[g] - (2**43 - n[s])
        (small if n[g] < 2**43 else large).append(g)
    return thr, to, float(error)


TABLES = alias(1), alias(16)


def coin():
    pick = lambda t: (lambda j: j if rng.integers(2**43) < t[0][j] else t[1][j])(rng.integers(16))
    ones = next((l for l in range(CHAIN) if rng.integers(2) == 0), None)
    top = 256 * round(((LOW + HIGH_END) / 2 + 4096 - 128) / 256) if ones is None else 256 * ones
    return top + pick(TABLES[0]) + 16 * pick(TABLES[1])


def keygen():
    while True:
        sets = list(combinations(G.S, 2))
        s = rng.integers(-4, 5, (10, 11, 256))
        six = {i: sum(6 // len(set(ACTIVE) - set(U)) * s[n] for n, U in enumerate(sets) if i not in U) for i in ACTIVE}
        part = {}
        for i in ACTIVE:
            x = fft(six[i] / 6)
            gamma = (abs(x)**2 / VAR).sum(axis=0)
            need = UNIT * np.sqrt(gamma / (1 - RESERVE))
            k = np.rint(ifft(need)[:128]).astype(np.int64)
            spectrum = lambda: fft(np.concatenate([k, [0], -k[:0:-1]])).real
            k[0] += int(np.ceil((need - spectrum()).max())) + 1
            part[i] = dict(x=x, gamma=gamma, kappa=np.array(k.tolist(), dtype=object), hat=spectrum() / UNIT, six=six[i])
        if all(49 * (p["hat"]**2).mean() + 44.76 * (p["hat"]**2).std() <= (BI / UNIT)**2 for p in part.values()):
            return s.sum(axis=0).ravel(), part


def rotation(*label):
    g = np.random.default_rng(int.from_bytes(H(*label, size=16), "little"))
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return q * np.sign(np.diag(r)), int(g.integers(M))


def latent(O, shift, direction=None):
    x = rng.standard_normal(257) if direction is None else direction
    hat = x / np.linalg.norm(x)
    a, u = np.floor(NORM * hat + rng.random(257)).astype(np.int64), int(rng.integers(M))
    shell = max(l for l in range(16) if (u + shift) % M <= BOUND[l])
    tail = rng.uniform(TAILS[shell + 1] if shell < 15 else 0, TAILS[shell])
    return dict(hat=hat, a=a, u=u, shell=shell, radius=chi.isf(CUT + (1 - CUT) * tail, 257), O=O, shift=shift)


def nonce(p, t):
    g, n0 = t["radius"] * t["O"] @ t["hat"], rng.standard_normal((11, 256)) * np.sqrt(VAR)
    phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
    pull = fft(g[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / VAR).sum(axis=0)
    return np.rint(n0 + ifft(p["x"] * pull)).astype(np.int64).ravel(), g


def score(p, g, c):
    kc = ring(p["kappa"], c)
    theta = -(kc.astype(float) @ g[:256] + (BI**2 - kc @ kc)**0.5 * g[256]) / UNIT - (BI / UNIT)**2 / 2
    low = np.floor(theta / STEP)
    return int(low) + int(rng.random() < expm1(theta - STEP * low) / expm1(STEP))


def witness(i, p, t, n, pub, **cheat):
    """The entries of a proof. A relation that is false gets squares of zero."""
    x, put = np.zeros(len(SIZES), dtype=object), lambda name, v: x.__setitem__(PLACE[name], v)
    sq = lambda value: three_squares(4 * value + 1, rng) if value >= 0 else [0, 0, 0]
    a, kc = np.array(t["a"].tolist(), dtype=object), ring(p["kappa"], pub["c"])
    shell, rad = cheat.get("shell", t["shell"]), cheat.get("radius", round(4096 * t["radius"]))
    room = BI**2 - kc @ kc
    pad, r = cheat.get("sign", 1) * isqrt(room), (t["u"] + t["shift"]) % M
    f = np.concatenate([kc, [pad]]) @ (pub["O"] @ a)
    e, sums = SCALE * n + pub["half"] + rad * f, G.parity(0, i, pub["coin"])
    put("direction", a), put("rank", [t["u"]]), put("wrap", [(t["u"] + t["shift"]) // M]), put("radius", [rad]), put("pad", [pad])
    put("shell", [int(l == shell) for l in range(1, 16)]), put("product", [f]), put("parity", sums // 2)
    put("norm_squares", sq((NORM + 8)**2 - a @ a)), put("rank_squares", sq(r * (BOUND[shell] - r)))
    put("radius_squares", sq(rad * (HIGH[shell] - rad))), put("pad_squares", sq(room - pad**2) + sq(2 * pad - room + pad**2))
    put("score_squares", sq(pub["tol"] - e) + sq(pub["tol"] + e)), put("carry", [(pub["o"] + G.rho(i, pub["coin"]) - n) // 2**13])
    return x


def public(i, t, c, n, name, view):
    return dict(c=c, shift=t["shift"], O=np.array(np.rint(t["O"] * 2**24).astype(np.int64).tolist(), dtype=object), B=BI, view=view,
                o=(n - G.rho(i, name)) % 2**13, coin=name, half=round(SCALE * (BI / UNIT)**2 / 2 / STEP), tol=int(SCALE * (margin(B) - 0.001 * B) / STEP))


def check(proofs, pubs, name, masked, rules=(), labels=None):
    """True if the keys of all three keepers open."""
    label = H("view", name, [(list(p["v"]), p["sent"], p["x"], pubs[i]["o"]) for i, p in proofs.items()])
    delta = {}
    for j in G.S:
        parts = [point(G, j, i, name, "pool", proofs[i], masked[i], pubs[i], rules) for i in proofs]
        if None in parts:
            return False
        delta[j] = sum(a * b for a, b in zip(field(label, n=len(parts)), parts)) % P
    labels = labels or {}
    return all(sum(lock_share(G, j, i, labels.get(j, label), delta[j]) for j in G.S) % P == lock_key(G, i, label) for i in ACTIVE)


secret, part = keygen()
