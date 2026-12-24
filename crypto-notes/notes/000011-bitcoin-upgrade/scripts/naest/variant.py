#!/usr/bin/env python3
"""Key and address derivation for our variant of NAEST, with sizes, key-search costs and the levels
that its theorems give (Appendix K).

The signer and verifier are in ../faest.

    python3 variant.py    (needs cryptography)
"""

from hashlib import shake_128
from functools import cache
from itertools import count
from math import exp, lgamma, log, log1p, log2
from pathlib import Path
from struct import pack, unpack
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes


def aes(key, block):
    return Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(block)


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


def mul(a, b):
    """Product in GF(2)[x] / (x^128 + x^7 + x^2 + x + 1), little-endian."""
    a, b, out = int.from_bytes(a, "little"), int.from_bytes(b, "little"), 0
    for i in range(128):
        out ^= a * (b >> i & 1)
        a = a << 1 ^ (a >> 127) * (1 << 128 | 0x87)
    return out.to_bytes(16, "little")


FORMS = {"AES": lambda J, r: aes(J, r), "EM": lambda J, r: xor(aes(r, J), J)}
SALT_BITS = 20


def salt(X):
    """The first SALT_BITS bits of X, padded with zeros."""
    return (int.from_bytes(X, "little") % 2**SALT_BITS).to_bytes(16, "little")


def restrict(k):
    """Clear a key's first two bits."""
    return bytes([k[0] & ~3]) + k[1:]


def keygen(seed):
    """Return (k, X) with X = AES_k(salt(X))."""
    prg, (a, b, c, d) = Cipher(algorithms.AES(seed[:16]), modes.ECB()).encryptor(), unpack("<4I", seed[16:])
    for i in count():
        k, s = (prg.update(pack("<4I", (a + i) % 2**32, b, c, (d + j) % 2**32)) for j in (0, 1))
        k, s = restrict(k), salt(s)
        if salt(X := aes(k, s)) == s:
            return k, X


def commit(f, rh, J, X):
    """Return y1 || y2, given rh = r1 || r2 || h1 || h2."""
    return b"".join(xor(f(J, rh[i : i + 16]), mul(rh[32 + i : 48 + i], X)) for i in (0, 16))


def address(f, X, z):
    """Return J and the address key. The 32-byte secret z comes from a viewing seed or from the payer."""
    out = shake_128(b"xpub/address" + X + z + b"\0").digest(80)
    J, rh = restrict(out[:16]), out[16:]
    return J, rh + commit(f, rh, J, X)


def is_witness(f, key, k, J, X):
    """The relation that a signature proves."""
    return (k[0] | J[0]) & 3 == 0 and aes(k, salt(X)) == X and commit(f, key[:64], J, X) == key[64:]


def fullest_salt(wallets):
    """Median number of wallets that share the most common salt (Poisson approximation)."""
    mean, cdf = wallets / 2**SALT_BITS, 0
    for d in count():
        cdf += exp(d * log(mean) - mean - lgamma(d + 1))
        if cdf**2**SALT_BITS >= 0.5:
            return d


@cache
def mean_fullest_salt(wallets):
    """An upper bound on the mean of that number: P(some salt has more than d) <= 2^20 P(one salt has)."""
    p, total = 2.0**-SALT_BITS, 0
    log_pmf = [wallets * log1p(-p)]  # binomial, built up term by term
    for d in range(min(wallets, int(wallets * p * 2) + 200)):
        log_pmf.append(log_pmf[-1] + log((wallets - d) / (d + 1)) + log(p) - log1p(-p))
    tail = 0
    for d in range(len(log_pmf) - 1, 0, -1):
        tail += exp(log_pmf[d])
        total += min(1, tail / p)
    return total


def bits(bound, hi=128.0):
    """log2 of the q at which bound(q) reaches 1, or hi if that is smaller."""
    lo = 0.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < 1 else (lo, mid)
    return lo


N, K = 2.0**128, 2.0**126


def eps_X(q, wallets):
    """Part (a) of Appendix K's lemma, for q classical queries to an ideal cipher."""
    assert q + wallets <= K
    return (1.001 * q * mean_fullest_salt(wallets) + 4 * wallets**2) / K


def eps_X_many_keys(q, wallets):
    """Its value by way of AES's security under many keys, about 2^20 for each wallet, on random salts."""
    return (1.001 * q * wallets + 4 * wallets**2) / K


def eps_f(q, keys, em):
    """Part (b). The mean of m is at most the sum over j of the chance that j inputs or j outputs agree."""
    assert max(q, keys) <= 2**122
    log_chance = lambda j: log(2 * N) + j * log(2 * keys / N) - lgamma(j + 1)
    m = sum(exp(min(0, log_chance(j))) for j in range(1, 200))
    return ((1.27 if em else 1.04) * q * m + 2 * keys) / K


def classical(q, wallets, em, outputs=None, qs=2.0**64, eps_X=eps_X):
    """The unforgeability bound, or the unlinkability bound for a number of outputs, with the fast set,
    qs signatures and q queries to each oracle and to AES. The proof system's terms are those of note 000006:
    Theorem 4.3, Lemmas 4.4 and 4.6 with eta = 0, and Theorems A.1 and A.5. Terms below 2^-90 at
    q = 2^122 are dropped."""
    tau, leaves, depth, gates, witness = 17, 2304, 12, 312, 2240 if em else 2560
    stream = -(-(witness + 80) // 128)
    # The reductions' own calls: every tree, the address keys signed for, and 2^30 tries for each wallet.
    calls = q + qs * (leaves * (8 + stream) + 2) + 2.0**30 * wallets
    gamma = exp(qs * (9 + 4 * tau * (depth - 1) + tau * (4 + stream) ** 2) / N)
    assert gamma - 1 <= qs / 2**114
    hybrid = (depth + (1 if em else 2)) * (2.0001 * calls + 2**30) / N
    key = 4 * eps_X(calls + q + 6 * (q + gates * (qs + 1)), wallets)
    simulation = hybrid + key + (q + qs) ** 2 / 2 / N**2
    if outputs:
        return gamma - 1 + gamma * simulation + eps_f(calls, outputs, em)
    # In the game for soundness, each query to H costs four calls.
    ambiguous = 1.01 * ((calls + 4 * q) ** 2 / N**2 + leaves / N) if em else tau * (q + qs + 1) / 2 / N
    sound = 8.001 * q / N + 3 * (q + (tau + 1) * (qs + 1)) ** 2 / N**2 + ambiguous
    return gamma * (simulation + 12 * sound + 16 * eps_X(calls, wallets) + 16 * eps_f(calls, q + qs + 1, em))


def size(witness_bits, tau, t_open, leaf_blocks):
    """Signature bytes at 128-bit security (FAEST v3 specification, section 3.1), with 312 gates."""
    return tau * witness_bits // 8 + 390 + 16 * (t_open + tau * leaf_blocks) + 196


if __name__ == "__main__":
    k, X = keygen(bytes(range(32)))
    print(f"Test vectors, which match ../faest/test.out: seed = 00..1f, z = 20..3f\n  X = {X.hex()}")
    for name, f in FORMS.items():
        J, key = address(f, X, bytes(range(32, 64)))
        assert is_witness(f, key, k, J, X) and not is_witness(f, key, bytes(16), J, X)
        assert not is_witness(f, key, k, xor(J, b"\4" + bytes(15)), X)
        expected = (Path(__file__).parent / "../faest/test.out").read_text()
        assert f"variant-{name.lower()} with seed" in expected
        assert f"  X {X.hex()}\n  y {key[64:].hex()}\n" in expected.split(f"variant-{name.lower()} with seed")[1]
        print(f"  {name:3} address key = {key.hex()}")

    print(
        "\nlog2 of the work to find one wallet's AES key\n  wallets  NAEST (128-bit k)  ours (126-bit k)  wallets on one salt"
    )
    for n in (0, 10, 20, 30):
        d = fullest_salt(2**n)
        print(f"  2^{n:<2}{128 - n:22}{126 - log2(d):18.1f}{d:21}")

    print("\nThe same for any key that spends from some wallet: by search, and the ideal-cipher lower bound")
    print("  wallets  NAEST, search  ours, search  ours, bound  eps_X reaches 1")
    for n in (0, 10, 20, 30):
        W, d = 2**n, fullest_salt(2**n)
        find = bits(lambda q: eps_X(q, W) + q * mean_fullest_salt(W) / (N - q), 126 - 1e-9)
        reach = bits(lambda q: eps_X(q, W), 126 - 1e-9)
        print(f"  2^{n:<2}{127 - n:18}{126 - log2(5 * d / 4):14.1f}{find:13.2f}{reach:17.1f}")

    print("\nlog2 q at which the classical bounds reach 1 (128f, 2^64 signatures, 2^40 unlinkable outputs)")
    print("  wallets  forging: AES      EM  linking: AES      EM")
    for n in (0, 20, 30):
        row = [bits(lambda q: classical(q, 2**n, em, out), 121.9) for out in (None, 2.0**40) for em in (False, True)]
        print(f"  2^{n:<2}" + "{:17.1f}{:8.1f}{:14.1f}{:8.1f}".format(*row))
    print("log2 of the same bounds at q = 1 and at q = 2^76")
    for q, n in ((q, n) for q in (1, 2.0**76) for n in (0, 20, 30)):
        row = [log2(classical(q, 2**n, em, out)) for out in (None, 2.0**40) for em in (False, True)]
        print(f"  2^{n:<2}" + "{:17.1f}{:8.1f}{:14.1f}{:8.1f}".format(*row))
    print("Forging with 2^20 wallets, AES and EM")
    row = [bits(lambda q: classical(q, 2**20, em, eps_X=eps_X_many_keys), 121.9) for em in (False, True)]
    print("  eps_X from many-key security: {:.1f} and {:.1f}".format(*row))
    row = [bits(lambda q: 2**20 * classical(q, 1, em), 121.9) for em in (False, True)]
    print("  guessing the attacked wallet: {:.1f} and {:.1f}".format(*row))

    # Adomnicai and Peyrin, Table 2, Cortex-M4, fully fixsliced: cycles per block, and for two key schedules.
    per_try = 3 * 1275 + 3538 / 2
    print(f"\nKey generation at 100 MHz: {per_try:.0f} cycles a try, {per_try * 2**SALT_BITS / 1e8:.0f} s")

    # Witness bits for a hidden 16-byte value, a key schedule, and the inside of one block.
    VALUE, SCHEDULE, BLOCK = 128, 320, 512
    # Small and fast sets, from the specification's Table 3.2.
    SETS = {"AES": [(11, 102, 3), (17, 108, 3)], "EM": [(11, 103, 2), (17, 105, 2)]}
    print(f"\n{'Relation':38} witness bits   small    fast")
    for label, family, values, schedules, blocks, published in [
        ("FAEST", "AES", 1, 1, 1, [4066, 5170]),
        ("FAEST-EM", "EM", 1, 0, 1, [3466, 4170]),
        ("Our variant, AES", "AES", 3, 2, 3, None),
        ("Our variant, EM", "EM", 3, 1, 3, None),
        ("NAEST, two calls, AES", "AES", 2, 2, 2, None),
        ("NAEST, two calls, EM", "EM", 2, 0, 2, None),
        ("NAEST, three calls, AES", "AES", 3, 2, 3, None),
        ("NAEST, three calls, EM", "EM", 3, 1, 3, None),
        ("Four calls with a 128-bit salt, AES", "AES", 4, 2, 4, None),
    ]:
        bits = values * VALUE + schedules * SCHEDULE + blocks * BLOCK
        sizes = [size(bits, *p) for p in SETS[family]]
        assert published in (None, sizes)
        print(f"{label:38}{bits:13}{sizes[0]:8}{sizes[1]:8}")
