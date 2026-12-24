#!/usr/bin/env python3
"""A key whose sk_prf is zeroed looks healthy, but its randomizers are predictable (Appendix I).

The forgery runs against the SHRINCS code that reference.py loads, with small trees, and is priced at full size.

    [SHRINCS_BIP=/path/to/shrincs-bip] python3 zeroed_secret.py
"""

import random
from itertools import count, islice
from math import log2

from reference import load, words

rng = random.Random(1)
MESSAGE = bytes(32)


def numbered(prefix, i):
    return prefix + i.to_bytes(32 - len(prefix), "big")


S = load()
seed, shape = rng.randbytes(48), bytes([0, 255])
sk, pk = S.shrincs_keygen(seed, shape)

print("A key whose sk_prf is replaced by zeros")
bad = sk[:16] + bytes(16) + sk[32:]
assert S.shrincs_keygen(bad[:48], shape) == (bad, pk)
assert all(S.shrincs_verify(MESSAGE, S.shrincs_sign(MESSAGE, b"", bad, s, None), b"", pk) for s in (1, None))
print("  Full size: it passes the import check, has the same public key, and signs validly in both modes.")

T = load(SPHX_LAYER_COUNT=2, SPHX_XMSS_HEIGHT=3, SPHX_FORS_HEIGHT=7, FXMSS_HEIGHT=8)
K, A = T.SPHX_FORS_COUNT, T.SPHX_FORS_HEIGHT


def forge_stateless(pk, sign, collect=0):
    """Predict the randomizers, and request signatures that reveal the secrets a forgery needs.

    With collect, first find that many messages for one few-time key, and then the forger's randomizer.
    """

    def digest(m, R=None):
        bound = bytes(2) + pk[32:] + m
        R = R or T.PRF_msg_sl(bytes(16), pk[:16], bound)
        d, *place = T.slh_dsa_digest_message(R, pk[:16], pk[16:32], bound)
        return R, place, T.base_2b(d, A, K)

    target = numbered(b"forged", 0)
    R, place, wanted = digest(target)
    parts, end, candidates = {}, 17 + T.FORS_SIGNATURE_SIZE, count()
    if collect:
        found = (i for i in count() if digest(numbered(b"approved", i))[1] == place)
        candidates = list(islice(found, collect))
        opens = {x for i in candidates for x in enumerate(digest(numbered(b"approved", i))[2])}
        tries = (digest(target, i.to_bytes(16, "big")) for i in count(1))
        R, place, wanted = next(t for t in tries if t[1] == place and opens.issuperset(enumerate(t[2])))
    for i in candidates:
        m = numbered(b"approved", i)
        _, p, opened = digest(m)
        for j in range(K):
            if p == place and opened[j] == wanted[j] and j not in parts:
                sig = sign(m)
                parts[j] = words(sig[17:end], 16 * (A + 1))[j]
        if len(parts) == K:
            return T.shrincs_verify(
                target, sig[:1] + R + b"".join(parts[j] for j in range(K)) + sig[end:], b"", pk
            )


good, pk = T.shrincs_keygen(seed, bytes([0, 3]))
bad = good[:16] + bytes(16) + good[32:]
for name, key, randomized in (
    ("zero sk_prf", bad, False),
    ("zero sk_prf, randomized signing", bad, True),
    ("secret sk_prf", good, False),
):
    forged = forge_stateless(
        pk, lambda m: T.shrincs_sign(m, b"", key, None, rng.randbytes(16) if randomized else None)
    )
    assert forged == (name == "zero sk_prf")
    print(f"  Small trees, {K} chosen messages, {name}: {'forged' if forged else 'not forged'}")

asked = []
assert forge_stateless(pk, lambda m: asked.append(m) or T.shrincs_sign(m, b"", bad, None, None), 150)
assert len(asked) <= K
print(f"  Small trees, zero sk_prf, the forger's randomizer chosen last: forged from {len(set(asked))} signatures")

# At full size it is cheaper to collect n messages for one few-time key, then search for the target.
best = min(n + (1 - (1 - 2**-13) ** n) ** -10 for n in range(1000, 20000))
print(
    f"  Full size: 2^{45 + 13 + log2(sum(1 / j for j in range(1, 11))):.1f} digests for this attack, "
    f"or 2^{45 + log2(best):.1f} if the forger chooses its randomizer last."
)
