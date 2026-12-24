"""Nunatak, key generation: one resumed copy of the second signer gives the key to a corrupt dealer.

Run: python3 randomness-nunatak-keygen.py
Models: a variant of rounds 2 and 3 of key generation whose pad has no synthetic nonce, at ML-DSA-65's sizes, with KMAC replaced by SHAKE256. The second signer sends
its message d2 to the first under a pad that reads the pair key, the session and the place alone. The dealer runs the
network, resumes a copy of the second signer on other dealt values, and sees the two padded messages. The first signer
is good. Proofs are left out, since the signer sends d2 before it accepts the dealer's proof.
Mend: the pad also reads a MAC of the plain body (a synthetic nonce), at no byte. It stops this play. Equal bodies still show,
and resets-nunatak-keygen.py plays the slower move that tests for equality, on the digest of the body.
"""
from _mldsa65 import *

C = (K + L) * N
ELL = np.array([[0, 1, 2], [1, 1, -1], [2, -2, -1]])  # (l0, l1, l2) for a digit of piece C
W = np.array([3, 3, 1, 1])


def xor(a, b):
    return (np.frombuffer(a, dtype=np.uint8) ^ np.frombuffer(b, dtype=np.uint8)).tobytes()


def message(o, xc, s):
    """d = sum of w * o * l over the four slots of a coefficient, less the piece."""
    v = ELL[xc][:, :, 1:].reshape(C, 4)
    return ((W * o.reshape(C, 4) % Q * v).sum(1) - s) % Q


def frame(key, body, mend):
    tag = shake256(b"link" + key + body, 32)
    return xor(body, shake256(b"pad" + key + (tag if mend else b""), len(body)))


def play(seed, mend, copy=True):
    rng = np.random.default_rng(seed)
    xa, xb, xc = (rng.integers(0, 3, (C, 2)) for _ in range(3))
    o1, sa, sb, kc = rng.integers(0, Q, (C, 2, 2)), rng.integers(0, Q, C), rng.integers(0, Q, C), rng.bytes(32)
    a = (xa + xb) % 3
    o2 = (np.stack([a == 1, a == 2], -1) - o1) % Q
    d1, d2 = message(o1, xc, sa), message(o2, xc, sb)
    sc = (d1 + d2 + 3 * xc[:, 0] + xc[:, 1] - 4) % Q
    s = centre(sa + sb + sc)
    assert np.abs(s).max() <= 4
    key = Key(rng, s[:L * N].reshape(L, N), s[L * N:].reshape(K, N))
    # The dealer's view: seeds A and B, and two frames.
    false = rng.integers(0, Q, (C, 2, 2)) if copy else o2
    seen = unpack(xor(frame(kc, pack(d2, 23), mend), frame(kc, pack(message(false, xc, sb), 23), mend)), 23)
    guess = np.zeros((C, 2), dtype=np.int64)
    for x in range(3):
        for y in range(3):
            g = np.tile([x, y], (C, 1))
            guess[(message(o2, g, sb) ^ message(false, g, sb)) == seen] = x, y
    digits = (a + guess) % 3
    s1 = (3 * digits[:, 0] + digits[:, 1] - 4)[:L * N].reshape(L, N)
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


for seed in (1, 2, 3):
    report("event", f"one resumed copy on other dealt values, seed {seed}", play(seed, False))
    report("control", f"the copy gets the true dealt values, seed {seed}", play(seed, False, False))
    report("mend", f"pad under a synthetic nonce, seed {seed}", play(seed, True))
