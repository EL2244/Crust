"""The signature of a message for the stateless signer among four parties, in the clear (proofs/stateless-four.md, section 2), on the four seeds and the key.

It stands for an ideal signing engine. Piece j comes from seed j. A generator seeded by SHAKE256 stands for the PRF.
The last part holds judges on the stock verifier of the package cryptography.
"""
import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa65 import (BETA, GAMMA1, GAMMA2, K, L, N, OMEGA, Q, apply, centre, challenge, divide, expand_a, finish, high, intt, message_hash, ntt, pack, power2round,
                      shake256, sig_decode, solve, zmul)

G = 2 * GAMMA2


def draw(seed, *label): return np.random.default_rng(list(shake256(seed + repr(label).encode(), 32)))


def nonce(seeds, kd, mu, nu):
    """The pieces X_j and the rounding g."""
    X = np.array([draw(k, kd, mu, nu).integers(0, 8 * Q, (L, N)) for k in seeds])
    return X, (((X << 17) // Q).sum(0) + 1 >> 17) % 8


def attempt(seeds, kd, A, mu, nu, a):
    """All that needs no key: the sums of xi and xi', w1, the challenge, g, the sums of u and m."""
    X, g = nonce(seeds, kd, mu, nu)
    r = [draw(k, kd, mu, nu, a) for k in seeds]
    m, m2, u2 = (np.array([x.integers(lo, hi, (rows, N)) for x in r]) for lo, hi, rows in ((-126, 126, L), (-9, 9, K), (0, 16, K)))
    shift = (16 * (-apply(A, 2 * G * g + G) % Q) + 8 * G) % (16 * Q)
    X2 = np.concatenate([16 * ((apply(A, X // 8 - m) + m2) % Q) + u2, shift[None]])
    w1 = (((X2 << 15) // Q).sum(0) + 2 >> 15) % 16
    return X.sum(0) % Q, X2.sum(0) % Q, w1, *challenge(mu, w1), g, (X % 8).sum(0), m.sum(0)


def low_passes(psi2, w1, c, t):
    y, ct0 = psi2 + w1 - 8 * G, zmul(c, power2round(t)[1])
    hints = (((y + 576) // 16 + ct0 > GAMMA2) | (-((572 - y) // 16) + ct0 <= -GAMMA2)).sum()
    return psi2.min() >= 592 + 16 * BETA and psi2.max() < Q - 592 - 16 * BETA and hints <= OMEGA


def high_passes(psi): return psi.min() >= 128 + 8 * BETA and psi.max() < Q - 64 - 8 * BETA


def signature(seeds, kd, A, t, s1, mu):
    """sig(mu): the first attempt of a nonce that passes (T1) and (T2), on the first nonce on which it passes (T3)."""
    s1 = centre(s1)
    s2 = centre(t - apply(A, s1))
    for nu in range(1024):
        for a in range(1024):
            xi, xi2, w1, ct, c, g, u, m = attempt(seeds, kd, A, mu, nu, a)
            if low_passes((xi2 - 16 * zmul(c, s2)) % Q, w1, c, t):
                break
        else:
            continue
        psi = (xi + 8 * zmul(c, s1)) % Q
        if high_passes(psi):
            return finish(A, power2round(t)[0], w1, ct, c, (psi + g - u) // 8 - G - m)


def key_from_signature(seeds, kd, A, mu, sig, nonces=8, attempts=40):
    """With all four seeds, the attempt whose challenge the signature holds gives the nonce y, and s1 = (z - y) / c."""
    said, z, _ = sig_decode(sig)
    for nu in range(nonces):
        for a in range(attempts):
            xi, _, _, ct, c, g, u, m = attempt(seeds, kd, A, mu, nu, a)
            if ct == said:
                return divide(8 * (z + G + m) - g + u - xi, 8 * c)


def s1_from_s2(A, t, s2):
    """Solves A s1 = t - s2, slot by slot of the transform."""
    right = ntt(np.asarray(t).reshape(K, N) - s2)
    return centre(intt(np.array([solve(A[:, :, i], right[:, i])[0] for i in range(N)]).T))


# Judges.
def public_key(rho, t): return rho + pack(power2round(np.asarray(t).reshape(K, N))[0], 10)


def stock(pk, message, sig):
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except Exception:
        return False


def forges(rho, t, s1, message=b"a message that nobody approved"):
    """A signature from s1 and the public key alone passes the stock verifier."""
    s1, pk, rng = centre(s1).reshape(L, N), public_key(rho, t), np.random.default_rng(0)
    if np.abs(s1).max() > 4:
        return False
    A, t1, mu = expand_a(rho), power2round(np.asarray(t).reshape(K, N))[0], message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        sig = finish(A, t1, w1, ct, c, y + zmul(c, s1))
        if sig:
            return stock(pk, message, sig)
    return False
