"""Signs and verifies with all twelve parameter sets, or with those named as arguments."""

import os
import sys

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

from faest import PARAMS, Faest, enc, keyexp


def refused(F, k, pk):
    try:
        F.sign(b"msg", k, pk)
    except ValueError:
        return True
    return False


for size in (16, 24, 32):
    for _ in range(20):
        key, block, rounds = os.urandom(size), os.urandom(16), size // 4 + 6
        expected = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(block)
        assert enc(block, keyexp(key, size // 4, 4, rounds), 4, rounds) == expected
print("PASS AES agrees with OpenSSL")

for name in sys.argv[1:] or PARAMS:
    F = Faest(name)
    k, pk = F.keygen()
    sig = F.sign(b"msg", k, pk)  # this also checks that every constraint has degree 7 and holds
    assert F.verify(b"msg", pk, sig)

    # Key generation draws again exactly if the two low bits of the key are set.
    for low in range(8):
        draws = iter([bytes([low]) + k[1:], k, pk[0]] if low & 3 == 3 else [bytes([low]) + k[1:], pk[0]])
        assert F.keygen(lambda n: next(draws))[0][0] == (k[0] if low & 3 == 3 else low)

    # The sizes and counts are those of Tables 3.2 and 3.3.
    assert len(sig) == F.sz_spec and F.nmult == F.nm_spec
    assert F.C == F.ell + 2 * F.Ske + F.beta * 4 * F.Nst * F.R // 2 + 1

    # Property (T3): q = v + Delta * u on every coordinate.
    (u, V, ub, vb), (Q, qb, Delta) = F.last, F.lastv
    assert all(Q[j] == V[j] ^ (Delta if u >> j & 1 else 0) for j in range(F.ell))
    assert all(qb[m] == vb[m] ^ F.mul(ub[m], Delta) for m in range(10))

    # Another message is rejected, and so is a flipped bit in each of six fields.
    assert not F.verify(b"msh", pk, sig)
    c_mult = (F.tau - 1) * F.ell // 8
    opening = len(sig) - 40 - F.lb - F.Topen * F.lb // 2
    for position in (0, c_mult + 1, c_mult + 10 * F.nmb + 1, opening, len(sig) - 10, len(sig) - 1):
        changed = bytearray(sig)
        changed[position] ^= 1
        assert not F.verify(b"msg", pk, bytes(changed))

    # Wrong lengths are rejected, also when a byte moves from the message to the public key.
    x, y = pk
    assert not F.verify(b"sg", (x, y + b"m"), sig)
    for other in ((x + y[:1], y[1:]), (x[:-1], y), (x, y[:-1])):
        assert not F.verify(b"msg", other, sig) and refused(F, k, other)
    assert not F.verify(b"msg", pk, sig + b"\0") and not F.verify(b"msg", pk, sig[:-1])
    assert all(refused(F, other, pk) for other in (k + b"\0", k[:-1], k[:-1] + bytes([k[-1] ^ 1])))
    low_bits = bytes([k[0] | 3]) + k[1:]
    assert refused(F, low_bits, (x, F.owf(low_bits, x)))

    sizes = " + ".join(f"{F.ds.count(d)} x {d}" for d in sorted(set(F.ds), reverse=True))
    print(
        f"PASS {name}: tau {F.tau}, blocks {sizes}, L {F.L}, D {(F.L - 1).bit_length()}, "
        f"ell_hat {F.lh}, n_mult {F.nmult}, {len(sig)} bytes, {F.C} constraints",
        flush=True,
    )
