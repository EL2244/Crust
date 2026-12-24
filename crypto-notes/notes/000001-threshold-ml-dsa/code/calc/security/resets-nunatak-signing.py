"""Nunatak, signing: processes of the first signer open one nonce under several challenges, with nobody corrupt.

Run: python3 resets-nunatak-signing.py
Models: nonces, attempts, the early test and the whole test at the printed parameters, on an ideal batch. The second
signer and the dealer are honest and run once. Each of several processes of the first signer has an attempt prepared
on one nonce, and the second signer answers them in turn. The network reads psi_A in each message 3, and the last
attempt may end in a published signature, whose challenge c' is public. For another open on this nonce, with a hidden
challenge c, the difference is d = 8(c - c')s, for s a polynomial of piece A of s1. So c = d u + c' for u = 1/(8s),
and |c|^2 = |c'|^2 is one linear equation in the 256 values of u at the roots r and the 128 products u(r)u(1/r).
Three sets of roles give the three pieces, and s1 signs. Control: the other opens lie on nonces of their own.
"""
from _mldsa65 import *
from _mldsa65 import _ROOTS

G = 2 * GAMMA2
THIRD = np.array([0, 0, 1])[:, None, None]
PLACE = {int(r): i for i, r in enumerate(_ROOTS)}
MIRROR = np.array([PLACE[pow(int(r), -1, Q)] for r in _ROOTS])  # the slot of 1/r
HALF = np.flatnonzero(np.arange(N) < MIRROR)


def index(x, b):
    return (x << b) // Q


def early(lo, hi, w1, ct0):
    hints = ((hi + w1 - 8 * G + 432) // 16 + ct0 > GAMMA2) | (-((429 - (lo + w1 - 8 * G)) // 16) + ct0 <= -GAMMA2)
    return lo.min() >= 3648 and hi.max() < Q - 3648 and hints.sum() <= OMEGA


def attempt(key, s1, s2, X, AY, g, mu, rng):
    """One attempt on the nonce X, with pieces in the order A, B, C (s1 and s2 transformed). None if it closes, and
    else psi_A with the challenge of the published signature, if there is one."""
    m, m2, u2 = rng.integers(-171, 171, (3, L, N)), rng.integers(-9, 9, (3, K, N)), rng.integers(0, 16, (3, K, N))
    X2 = (16 * ((AY - apply(key.A, m) + m2) % Q) + u2 + 8 * G * THIRD) % (16 * Q)
    w1 = (index(X2, 14).sum(0) + 1 >> 14) % 16
    ct, c = challenge(mu, w1)
    low = (X2 - 16 * intt(ntt(c) * s2 % Q)) % Q
    top = low[1] >> 7
    lo = (low[0] + low[2] + 128 * top) % Q
    if not early(lo, lo + np.where(top == 65472, 0, 127), w1, zmul(c, key.t0)):
        return None
    psi = (X + 8 * intt(ntt(c) * s1 % Q)) % Q
    whole = psi.sum(0) % Q
    if whole.min() < 1696 or whole.max() >= Q - 1696:
        return psi[0], None
    sig = finish(key.A, key.t1, w1, ct, c, (whole + g - (X % 8).sum(0)) // 8 - G - m.sum(0))
    return psi[0], sample_in_ball(sig_decode(sig)[0])


def nonce(key, rng):
    X = rng.integers(0, 8 * Q, (3, L, N))
    g = (index(X, 16).sum(0) + 1 >> 16) % 8
    return X, apply(key.A, X // 8 - THIRD * (2 * G * g + G)), g


def record(key, s1, s2, processes, pairs, rng, apart):
    """What the network reads under one set of roles: differences of opens, each with its public challenge."""
    seen, signed = [], 0
    while len(seen) < pairs:
        mu, shared = message_hash(key.pk, rng.bytes(16)), nonce(key, rng)
        last = attempt(key, s1, s2, *shared, mu, rng)
        if last is None or last[1] is None:
            continue
        signed += 1
        for _ in range(processes - 1):
            other = attempt(key, s1, s2, *(nonce(key, rng) if apart else shared), mu, rng)
            if other is not None:
                seen.append(((other[0] - last[0]) % Q, last[1]))
    return seen[:pairs], signed


def piece(seen):
    """Piece A of s1 from the differences, or None. The system is homogeneous, so its last unknown is set to 1."""
    d, c = ntt(np.array([x[0][0] for x in seen])), ntt(np.array([x[1] for x in seen]))
    rows = np.concatenate([d * c[:, MIRROR] % Q, d[:, HALF] * d[:, MIRROR[HALF]] % Q], 1)
    x, _ = solve(rows[:, :-1], -rows[:, -1])
    if x is None:
        return None
    u = x[:N] * inverse(x[HALF[-1]] * x[MIRROR[HALF[-1]]] % Q) % Q
    i = int(np.flatnonzero(d.all(1))[0])  # a difference whose factor c - c' is a unit
    if np.abs(centre(intt(d[i] * u % Q) + seen[i][1])).max() > 1:
        return None  # no challenge fits
    return intt(ntt(seen[i][0]) * inverse(8 * d[i] * u % Q) % Q)


def play(seed, processes, apart):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    s1, s2 = rng.integers(0, Q, (3, L, N)), rng.integers(0, Q, (3, K, N))
    s1[2], s2[2] = (key.s1 - s1[0] - s1[1]) % Q, (key.s2 - s2[0] - s2[1]) % Q
    found, signed = [], 0
    for a in range(3):  # the set of roles whose second signer has the number a
        order = [a, (a + 1) % 3, (a + 2) % 3]
        seen, n = record(key, ntt(s1[order]), ntt(s2[order]), processes, N + N // 2 - 1, rng, apart)
        found.append(piece(seen))
        signed += n
        if found[-1] is None:
            return False, signed
    return forges(key.pk, centre(sum(found)), rng), signed


if __name__ == "__main__":
    for kind, seed, processes in [("event", 1, 16), ("control", 2, 64)]:
        got, signed = play(seed, processes, kind == "control")
        report(kind, f"{processes} processes, 383 differences a piece, {signed} signatures in all, seed {seed}", got)
