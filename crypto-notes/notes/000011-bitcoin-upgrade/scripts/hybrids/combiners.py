#!/usr/bin/env python3
"""Four ways to join the parts of a hybrid signature (Appendix D).

The elliptic-curve part is a Schnorr signature (R, s) over P-521, in the style of BIP 340: R is an x coordinate,
and y is even. The curve is from ../schnorr/schnorr.py.

    concatenated     both parts sign the sighash
    sequential       SHRINCS also signs (R, s) (Pieter Wuille, delvingbitcoin.org/t/3288/1)
    nonce only       SHRINCS also signs R
    Bird-of-Prey-2   SHRINCS also signs the EC key and R, the Schnorr challenge is a hash of the SHRINCS
                     signature, and R is left out (Jonas Janneck, eprint.iacr.org/2025/1844)

    python3 combiners.py    (under a minute)
"""

import itertools
import math
import random
import sys
from hashlib import sha256, shake_256

sys.path[:0] = ["../shrincs", "../schnorr"]
from reference import load, words
from schnorr import G, N, P521

S = load()
rng = random.Random(1)
rand = rng.randbytes
COMBINERS = ("concatenated", "sequential", "nonce only", "Bird-of-Prey-2")

add = P521.add


def mul(k, a=G):
    return P521.mul(k, a)


def field(x):
    return x.to_bytes(66, "big")


def number(b):
    return int.from_bytes(b, "big")


def nonce(T=None):
    """A secret k such that kG + T has even y, and the x coordinate of that point."""
    while (R := add(mul(k := rng.randrange(1, N)), T))[1] % 2:
        pass
    return k, field(R[0])


ec_secret, ec_public = nonce()
EC_POINT = mul(ec_secret)
secret, public = S.shrincs_keygen(rand(48), bytes([S.FXMSS_SHAPE_UNBALANCED, 3]))


def challenge(combiner, m, R, shrincs):
    data = shrincs if combiner == "Bird-of-Prey-2" else R + ec_public + m
    return number(shake_256(data).digest(82)) % N


def shrincs_message(combiner, m, R, s, ec=ec_public):
    return {"concatenated": m, "sequential": m + R + s, "nonce only": m + R}.get(combiner, m + ec + R)


def sign(combiner, m, state=0, chosen=None, key=secret):
    """A hybrid signature (SHRINCS part, R, s). A state of None means stateless."""
    k, R = chosen or nonce()
    if combiner == "Bird-of-Prey-2":
        shrincs = S.shrincs_sign(shrincs_message(combiner, m, R, b""), b"", key, state, None)
        return shrincs, R, field((k + challenge(combiner, m, R, shrincs) * ec_secret) % N)
    s = field((k + challenge(combiner, m, R, None) * ec_secret) % N)
    return S.shrincs_sign(shrincs_message(combiner, m, R, s), b"", key, state, None), R, s


def verify(combiner, m, shrincs, R, s, skip=None):
    """A Bird-of-Prey-2 verifier would compute R. Checking it against a supplied value is equivalent.

    A faulty verifier skips one check: "range", "parity" or "SHRINCS".
    """
    point = add(mul(number(s)), mul(-challenge(combiner, m, R, shrincs), EC_POINT))
    return (
        (number(s) < N or skip == "range")
        and point is not None
        and (point[1] % 2 == 0 or skip == "parity")
        and field(point[0]) == R
        and (skip == "SHRINCS" or S.shrincs_verify(shrincs_message(combiner, m, R, s), shrincs, b"", public))
    )


def weight(combiner, shrincs):
    """A single-key input, as in ../weights.py."""
    ec = 66 if combiner == "Bird-of-Prey-2" else 132
    return 164 + 1 + (3 + len(shrincs) + ec) + (1 + 2 + 115 + 1) + 34


def accepted(combiner, m, honest, attempts, skip=None):
    """The weights of the input with each replacement that verifies."""
    weights = [weight(combiner, a[0]) for a in attempts if a != honest and verify(combiner, m, *a, skip)]
    return ", ".join(map(str, weights)) or "none"


def with_ec_key(combiner, m, honest, skip=None):
    """A fresh nonce, the negated nonce, and the same response plus the group order."""
    shrincs, R, s = honest
    k, fresh = nonce()
    attempts = [
        (fresh, (k + challenge(combiner, m, fresh, shrincs) * ec_secret) % N),
        (R, (2 * challenge(combiner, m, R, shrincs) * ec_secret - number(s)) % N),
        (R, number(s) + N),
    ]
    return accepted(combiner, m, honest, [(shrincs, r, field(x)) for r, x in attempts], skip)


def with_shrincs_key(combiner, m, honest):
    """Another randomizer, the next two states, and the stateless mode."""
    _, R, s = honest
    message, other = shrincs_message(combiner, m, R, s), secret[:16] + rand(16) + secret[32:]
    attempts = [(other, 0), (secret, 1), (secret, 2), (secret, None)]
    return accepted(
        combiner, m, honest, [(S.shrincs_sign(message, b"", k, q, None), R, s) for k, q in attempts]
    )


def adaptor(combiner, m):
    """Whether both parts can be handed over before the secret t that completes the EC part is known."""
    t = rng.randrange(1, N)
    shrincs, R, partial = sign(combiner, m, chosen=nonce(mul(t)))
    assert not verify(combiner, m, shrincs, R, partial)
    return verify(combiner, m, shrincs, R, field((number(partial) + t) % N))


def with_no_key(combiner, m):
    """Any bytes for the SHRINCS part, any s, and the R that a guessed challenge gives."""
    shrincs = rand(548)
    e = challenge(combiner, m, bytes(66), shrincs)
    while (R := add(mul(s := rng.randrange(N)), mul(-e, EC_POINT)))[1] % 2:
        pass
    return shrincs, field(R[0]), field(s)


def forge(seen, target):
    """Forge from (message, signature) pairs under the first one-time key, using public data only.

    Takes the lowest revealed link of each chain, and searches for a digest with no digit below it.
    Returns the expected number of hashes and, if there is a target, the signature and the number tried.
    """
    seed, sl_root, sf_root = words(public)
    first = seen[0][1]
    height, index = first[0], first[17]

    def digest(R, message):
        return S.H_msg_sf(R, seed, sf_root, height, index, b"\0\0" + sl_root + message)

    opened = [
        zip(
            S.wots_c_map_digest(
                seed, digest(sig[1:17], message), height, index, int.from_bytes(sig[18:20], "big")
            ),
            words(sig[20:532]),
        )
        for message, sig in seen
    ]
    lowest = [min(chain) for chain in zip(*opened)]
    ways = {0: 1}  # the number of signable digit strings, by their sum
    for low, _ in lowest:
        ways = {t: sum(ways.get(t - d, 0) for d in range(low, 16)) for t in range(241)}
    expected = 128 - math.log2(ways[240])
    if target is None:
        return expected, None, None
    allowed = [
        {b for b in range(256) if b >> 4 >= hi and b & 15 >= lo}
        for (hi, _), (lo, _) in zip(lowest[::2], lowest[1::2])
    ]
    counters = [c.to_bytes(2, "big") for c in range(1 << 16)]
    for attempt in itertools.count():
        R = rand(16)
        d = digest(R, target)
        prefix = seed + bytes(48) + S.WotsCGrind(height, index).serialize()[:10] + d + bytes(8)
        for c, encoded in enumerate(counters):
            if not all(map(set.__contains__, allowed, sha256(prefix + encoded).digest())):
                continue
            if digits := S.wots_c_map_digest(seed, d, height, index, c):
                chains = (
                    S.wots_c_chain_iter(value, start, stop, seed, height, index, i)
                    for i, ((start, value), stop) in enumerate(zip(lowest, digits))
                )
                return (
                    expected,
                    first[:1] + R + first[17:18] + encoded + b"".join(chains) + first[532:],
                    (attempt << 16) + c + 1,
                )


if __name__ == "__main__":
    m = rand(32)
    print("1. Replacing the signature on a signed input, given some of its secret keys (weights in WU)\n")
    print(f"{'':16}{'as signed':>10}{'SHRINCS key':>26}{'EC key':>10}{'both':>8}{'adaptor':>10}")
    for combiner in COMBINERS:
        honest = sign(combiner, m)
        assert verify(combiner, m, *honest) and not verify(combiner, rand(32), *honest)
        by_shrincs, by_ec = with_shrincs_key(combiner, m, honest), with_ec_key(combiner, m, honest)
        by_both, works = accepted(combiner, m, honest, [sign(combiner, m, None)]), adaptor(combiner, m)
        assert (by_shrincs == "none") == (combiner == "Bird-of-Prey-2") and by_both != "none"
        assert (by_ec == "none") == (combiner != "concatenated") and works == (combiner != "sequential")
        print(
            f"{combiner:16}{weight(combiner, honest[0]):>10}{by_shrincs:>26}{by_ec:>10}{by_both:>8}"
            f"{'works' if works else 'fails':>10}",
            flush=True,
        )

    print("\n2. Signing one sighash three times from one state: distinct SHRINCS signatures\n")
    print(f"{'':16}{'fresh nonces':>14}{'one nonce':>12}")
    for combiner in COMBINERS:
        fixed = nonce()
        counts = [len({sign(combiner, m, chosen=c)[0] for _ in range(3)}) for c in (None, fixed)]
        assert counts == [1 if combiner == "concatenated" else 3, 1]
        print(f"{combiner:16}{counts[0]:>14}{counts[1]:>12}")

    seen = [(m + R + s, shrincs) for shrincs, R, s in (sign("sequential", m) for _ in range(3))]
    target = rand(32 + 132)
    expected, forgery, hashes = forge(seen, target)
    assert S.shrincs_verify(target, forgery, b"", public)
    print(
        f"\nSequential: a forged SHRINCS part is expected in 2^{forge(seen[:2], None)[0]:.1f} hashes after these "
        f"first two attempts\nand 2^{expected:.1f} after all three. One that verifies was found in 2^{math.log2(hashes):.1f}."
    )

    fixed = nonce()
    (a, R, s), (b, _, t) = (sign("Bird-of-Prey-2", m, q, fixed) for q in (0, 1))
    e, f = (challenge("Bird-of-Prey-2", m, R, x) for x in (a, b))
    assert (number(s) - number(t)) * pow(e - f, -1, N) % N == ec_secret
    print("Bird-of-Prey-2: one nonce used from two states gives away the EC key.")

    offset = rng.randrange(1, N)
    related, moved = add(EC_POINT, mul(offset)), (number(s) + e * offset) % N
    assert field(add(mul(moved), mul(-e, related))[0]) == R
    for ec in (ec_public, field(related[0])):
        assert S.shrincs_verify(shrincs_message("Bird-of-Prey-2", m, R, b"", ec), a, b"", public) == (ec == ec_public)
    print("Bird-of-Prey-2: anyone can move s to a related EC key, and only the key that SHRINCS signs stops it.")

    print("\n3. Lengths of stateful signatures, by state\n")
    for name, shape in (("unbalanced", S.FXMSS_SHAPE_UNBALANCED), ("balanced", S.FXMSS_SHAPE_BALANCED)):
        key, _ = S.shrincs_keygen(rand(48), bytes([shape, 3]))
        lengths = [len(S.shrincs_sign(m, b"", key, q, None)) for q in range(4)]
        assert (len(set(lengths)) == 1) == (name == "balanced")
        print(f"{name} tree of depth 3:", *lengths)
    key, _ = S.shrincs_keygen(rand(48), bytes([S.FXMSS_SHAPE_UNBALANCED, 10]))
    lengths = [len(S.shrincs_sign(m, b"", key, q, None)) for q in range(11)]
    steps = [b - a for a, b in zip(lengths, lengths[1:])]
    assert set(steps[:-1]) == {16, 17} and steps[-1] == 0
    print("unbalanced tree of depth 10, steps:", *steps)

    print("\n4. Verifiers that skip one check\n")
    print(f"{'':16}{'s < n, EC key':>16}{'even y, EC key':>16}{'SHRINCS, no key':>18}")
    for combiner in COMBINERS:
        honest, forged = sign(combiner, m), with_no_key(combiner, m)
        lax = [with_ec_key(combiner, m, honest, skip) for skip in ("range", "parity")]
        passes = verify(combiner, m, *forged, "SHRINCS")
        assert not verify(combiner, m, *forged) and passes == (combiner == "Bird-of-Prey-2")
        assert all((x == "none") == (combiner == "sequential") for x in lax)
        print(f"{combiner:16}{lax[0]:>16}{lax[1]:>16}{'forged' if passes else 'rejected':>18}")
