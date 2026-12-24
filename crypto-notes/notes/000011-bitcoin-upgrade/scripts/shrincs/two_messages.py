#!/usr/bin/env python3
"""A signer can make one signature fit two messages, in either mode (Appendix G).

Stateful: it searches for two messages that give the same digits. Stateless: it fills all but the
top layer with arbitrary bytes, and searches for two messages that select the same top-layer key
and give it the same root to sign. The searches run with one hash cut short, and are priced at
full size. The stateless one runs on shrincs.py alone.

    python3 two_messages.py    (about a minute)
"""

import random
from itertools import count
from math import comb, log2, pi, sqrt

from reference import load


def trials(n):
    """log2 of the expected trials for a collision among strings of n digits with the central sum."""
    s = 15 * n // 2
    valid = sum((-1) ** j * comb(n, j) * comb(s - 16 * j + n - 1, n - 1) for j in range(s // 16 + 1))
    return log2(sqrt(pi / 2 * valid) * 16**n / valid)


SMALL = dict(SPHX_LAYER_COUNT=2, SPHX_XMSS_HEIGHT=3, SPHX_FORS_HEIGHT=7, FXMSS_HEIGHT=8)
full = load()
assert (full.WOTS_C_CHAIN_COUNT, full.WOTS_C_CONSTANT_SUM) == (32, 240)


def collide(f):
    """Two messages with the same value of f, other than None, and the number of trials."""
    seen = {}
    for i in count():
        m = i.to_bytes(32, "big")
        if (y := f(m)) is not None and seen.setdefault(y, m) != m:
            return seen[y], m, i + 1


def stateful(seed, kept):
    """With H_grind cut to 'kept' bytes. The search uses only the public key and R."""
    T, rng = load(**SMALL), random.Random(seed)
    sk, pk = T.shrincs_keygen(rng.randbytes(48), bytes([0, 3]))
    grind = T.H_grind
    T.H_grind = lambda *args: grind(*args)[:kept] + b"\x78" * (16 - kept)
    R, height = bytes(16), T.FXMSS_HEIGHT - 1
    digest = lambda m: T.H_msg_sf(R, pk[:16], pk[32:], height, 1, bytes(2) + pk[16:32] + m)
    digits = lambda m: T.wots_c_map_digest(pk[:16], digest(m), height, 1, 0)
    one, two, n = collide(lambda m: (d := digits(m)) and tuple(d))
    sig = bytes([height]) + R + b"\x01" + T.fxmss_sign(digest(two), sk[:16], 1, height, pk[:16], 0, 3)
    assert T.shrincs_verify(one, sig, b"", pk) and T.shrincs_verify(two, sig, b"", pk)
    assert not T.shrincs_verify(b"another message", sig, b"", pk)
    return n


def stateless(seed, kept):
    """With tree nodes cut to 'kept' bytes."""
    T, rng = load(open("shrincs.py").read(), **SMALL), random.Random(seed)
    node = T.H
    T.H = lambda *args: node(*args)[:kept] + bytes(16 - kept)
    sk, pk = T.shrincs_keygen(rng.randbytes(48), bytes([0, 3]))
    R, fors, low = rng.randbytes(16), rng.randbytes(T.FORS_SIGNATURE_SIZE), rng.randbytes(T.SPHX_XMSS_SIGNATURE_SIZE)

    def below_top(m):
        digest, tree, leaf = T.slh_dsa_digest_message(R, pk[:16], pk[16:32], bytes(2) + pk[32:] + m)
        x = T.fors_pubkey_from_sig(fors, digest, pk[:16], 0, tree, leaf)
        return tree, T.xmss_pubkey_from_sig(leaf, low, x, pk[:16], 0, tree)

    one, two, n = collide(below_top)
    key, root = below_top(two)
    sig = bytes([T.FXMSS_HEIGHT]) + R + fors + low + T.xmss_sign(root, sk[:16], key, pk[:16], 1, 0)
    assert T.shrincs_verify(one, sig, b"", pk) and T.shrincs_verify(two, sig, b"", pk)
    assert not T.shrincs_verify(b"another message", sig, b"", pk)
    return n


def birthday(bits, height):
    """Two paths may also meet j levels below the root, if j more bits of their indices agree."""
    return log2(sqrt(pi / 2 * 2 ** (bits + height) / (2 - 2 ** (1 - height))))


print("One stateful signature for two messages")
print(f"  32-bit hash: found by the signer after 2^{log2(stateful(1, 4)):.1f} trials (2^{trials(8):.1f} expected).")
mean = sum(stateful(seed, 3) for seed in range(100)) / 100
print(f"  24-bit hash: 2^{log2(mean):.1f} trials on average over 100 keys (2^{trials(6):.1f} expected).")
print(f"  Full size: 2^{trials(32):.1f} trials of three hashes.")
print("One stateless signature for two messages")
mean = sum(stateless(seed, 2) for seed in range(40)) / 40
print(f"  16-bit nodes, 8 top-layer keys: 2^{log2(mean):.1f} trials on average over 40 keys (2^{birthday(16, 3):.1f} expected).")
print(f"  Full size: 2^{birthday(128, full.SPHX_XMSS_HEIGHT):.1f} trials, each most of a verification.")
