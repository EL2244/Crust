"""A nonce that is the phase of a ciphertext modulo q gives exact equations in the opening key.

Run: python3 attacks-phase-nonce.py
The idea (proofs/lower-bounds/local-nonce-sharing.md, section 6). The parties hold Shamir shares, at 2 of 3, of s1 and
of a lasting opening key K in R[zeta_77], which has rank 60 over R and so 15,360 coefficients. For each attempt a
ciphertext (c0, c1) modulo q is public, and the nonce is its phase c0 + c1 K: five components are y1, and in the form
with a second block six more are y2. Each party computes its share of the nonce from its share of K alone.
The moves, by an outsider that sees the ciphertexts, the opened sums and the signatures.
(a) The commitment w = A y1 + y2 opens whole. Each w is six equations over R_q in the 60 components of K. With K the
    nonce of a released attempt is known, and s1 = (z - y1) / c. (With no second block an opened w = A y1
    shows y1 by itself, whatever the opening key.)
(b) Only the high bits of w open. Each released z = y1 + c s1 is five equations in the 65 components of K and s1.
The rule that is dropped: an opening key serves once. The control takes a fresh K for each attempt.
Ideal: the evaluation under encryption, which gives a uniform c1 and the c0 that makes the phase a fresh nonce; the
rounding of w in (b); and the tests that release a response. The second block has deviation 12,000, so that hints fit.
"""
import numpy as np
from sympy import Poly, cyclotomic_poly, symbols

from _mldsa65 import *

RANK, POINTS = 60, (1, 2, 3)
PHI = np.array(Poly(cyclotomic_poly(77, symbols("Y"))).all_coeffs()[:0:-1], dtype=np.int64)  # Y^60 = -sum PHI[j] Y^j
WIDTH1, WIDTH2 = 124000, 12000


def rows(c1, count):
    """The first components of the map K -> c1 K, at each of the 256 roots: an array (256, count, 60)."""
    column, out = c1.T.copy(), []
    for _ in range(RANK):
        out.append(column[:, :count])
        column = (np.concatenate([np.zeros((N, 1), dtype=np.int64), column[:, :-1]], 1) - column[:, -1:] * PHI) % Q
    return np.stack(out, 2)


def times(M, v):
    """A matrix at each root on a vector at each root. M is (256, r, c) and v is (c, 256)."""
    return ((M * v.T[:, None, :]) % Q).sum(2).T % Q


def share(secret, rng):
    slope = rng.integers(0, Q, secret.shape)
    return {x: (secret + x * slope) % Q for x in POINTS}


def opened(values):
    return interpolate(list(values), list(values.values()), 0)


class Party:
    def __init__(self, A, s1):
        self.A, self.s1 = A, s1

    def nonce(self, K, c0, c1):
        self.y = intt((c0 + times(rows(c1, len(c0)), K)) % Q)

    def commitment(self):
        return (apply(self.A, self.y[:L]) + (self.y[L:] if len(self.y) > L else 0)) % Q

    def response(self, c):
        return (self.y[:L] + mul(c, self.s1)) % Q


def run(seed, form, lasting, attempts=None, passes=None):
    """Honest signing. Gives the true key and the view: for each attempt c0, c1, the opened w or None, and the signature or None."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    parties = {x: Party(key.A, s) for x, s in share(key.s1, rng).items()}
    view, K = [], None
    while len(view) < (attempts or 0) or sum(v[3] is not None for v in view) < (passes or 1):
        if K is None or not lasting:
            K = ntt(rng.integers(-1, 2, (RANK, N)) % Q)
            shares = share(K, rng)
        if form == "second block":
            y = np.concatenate([np.rint(rng.normal(0, WIDTH1, (L, N))), np.rint(rng.normal(0, WIDTH2, (6, N)))]).astype(np.int64)
        else:
            y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
        c1 = rng.integers(0, Q, (RANK, N))
        c0 = (ntt(y % Q) - times(rows(c1, len(y)), K)) % Q
        signers = {x: parties[x] for x in rng.choice(POINTS, 2, replace=False).tolist()}
        for x, p in signers.items():
            p.nonce(shares[x], c0, c1)
        w = opened({x: p.commitment() for x, p in signers.items()})
        message = b"approved %d" % len(view)
        ct, c = challenge(message_hash(key.pk, message), high(w))
        if form == "second block":  # the Gaussian test on both blocks
            shift = np.concatenate([zmul(c, key.s1) / WIDTH1, zmul(c, key.s2) / WIDTH2])
            both = np.concatenate([y[:L] / WIDTH1, y[L:] / WIDTH2]) + shift
            good = np.log(rng.random()) < -(both * shift).sum() + (shift ** 2).sum() / 2 - 0.75
        else:  # the standard's tests
            good = stock_attempt(key, message_hash(key.pk, message), y) is not None
        sig = finish(key.A, key.t1, high(w), ct, c, centre(opened({x: p.response(c) for x, p in signers.items()}))) if good else None
        assert sig is None or verify(key.pk, message, sig)
        view.append((c0, c1, None if form == "hidden" else w, sig))
    return key, view


def eliminate(M, y):
    """Solves M x = y at each root. None if some root lacks full column rank."""
    G, unknowns, at = np.concatenate([M, y[:, :, None]], 2) % Q, M.shape[2], np.arange(N)
    if M.shape[1] < unknowns:
        return None
    for j in range(unknowns):
        pivot = j + (G[:, j:, j] != 0).argmax(1)
        if (G[at, pivot, j] == 0).any():
            return None
        G[at, j], G[at, pivot] = G[at, pivot].copy(), G[at, j].copy()
        G[:, j] = G[:, j] * inverse(G[:, j, j])[:, None] % Q
        factor = G[:, :, j].copy()
        factor[:, j] = 0
        G = (G - factor[:, :, None] * G[:, j][:, None, :]) % Q
    return G[:, :unknowns, -1].T


def from_commitments(pk, view, count):
    A, M, y = expand_a(pk[:32]).transpose(2, 0, 1), [], []
    for c0, c1, w, _ in view[:count]:
        full = np.concatenate([A, np.broadcast_to(np.eye(6, dtype=np.int64), (N, 6, 6))], 2)[:, :, :len(c0)]
        M.append((full[:, :, :, None] * rows(c1, len(c0))[:, None] % Q).sum(2) % Q)
        y.append((ntt(w) - times(full, c0)).T % Q)
    K = eliminate(np.concatenate(M, 1), np.concatenate(y, 1))
    if K is None:
        return None
    c0, c1, _, sig = next(v for v in view if v[3])
    ct, z, _ = sig_decode(sig)
    return divide(z - intt((c0[:L] + times(rows(c1, L), K)) % Q), sample_in_ball(ct))


def from_responses(view, count):
    M, y = [], []
    for c0, c1, _, sig in [v for v in view if v[3]][:count]:
        ct, z, _ = sig_decode(sig)
        M.append(np.concatenate([rows(c1, L), ntt(sample_in_ball(ct) % Q)[:, None, None] * np.eye(L, dtype=np.int64)], 2))
        y.append((ntt(z % Q) - c0).T % Q)
    both = eliminate(np.concatenate(M, 1), np.concatenate(y, 1))
    return None if both is None else centre(intt(both[RANK:]))


def wins(key, s1):
    return s1 is not None and bool((s1 == key.s1).all()) and forges(key.pk, s1, np.random.default_rng(0))


for seed in range(2):
    key, view = run(seed, "second block", True, attempts=10)
    report("event", f"(a) w opens, seed {seed}: s1 found after 10 attempts, and a fresh message signed", wins(key, from_commitments(key.pk, view, 10)))
    report("control", "one attempt fewer", wins(key, from_commitments(key.pk, view, 9)))
    key, view = run(seed, "second block", False, attempts=12)
    report("control", "a fresh opening key for each attempt, 12 attempts", wins(key, from_commitments(key.pk, view, 12)))
    key, view = run(seed, "hidden", True, passes=13)
    report("event", f"(b) w stays hidden, seed {seed}: s1 found after 13 passes, and a fresh message signed", wins(key, from_responses(view, 13)))
    report("control", "one pass fewer", wins(key, from_responses(view, 12)))
    key, view = run(seed, "hidden", False, passes=15)
    report("control", "a fresh opening key for each attempt, 15 passes", wins(key, from_responses(view, 15)))
