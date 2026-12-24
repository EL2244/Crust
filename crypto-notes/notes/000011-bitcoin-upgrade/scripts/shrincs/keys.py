#!/usr/bin/env python3
"""Supplied roots, constant roots and reused state (Chapter 13, Appendix I).

Each is tested against the code that reference.py loads. In its secret keys, bytes 0-47 are the three
seeds, 48-63 the stateless root, 64-65 the stateful tree's shape and 66-81 the stateful root.

    [SHRINCS_BIP=/path/to/shrincs-bip] python3 keys.py    (a few minutes)
"""

from hashlib import sha384
from itertools import count
from math import log2

from reference import DISABLED, load, words

s = load()
SHAPE, TARGET = bytes([0, 1]), b"a message that the owner never signed"
LEAF = (254, 1)  # height and index of the first stateful one-time key
sk, pk = s.shrincs_keygen(sha384(b"test seed").digest(), SHAPE)
P, stateless_root, stateful_root = words(pk)


def sign(key, msg, state):
    return s.shrincs_sign(msg, b"", key, state, None)


def verify(key, msg, sig):
    return s.shrincs_verify(msg, sig, b"", key)


def digest(R, msg):
    return s.H_msg_sf(R, P, stateful_root, *LEAF, b"\0\0" + stateless_root + msg)


# The HSM runs only SLH-DSA's algorithms. The host completes the key with a tree of its own.
host_secret = b"the host's seed!"
host_root = s.fxmss_node(host_secret, 0, 255, P, *SHAPE)
host_key = host_secret * 2 + pk[:32] + SHAPE + host_root
test = b"\xff" + s.slh_dsa_sign(host_root + b"test", b"", *words(sk[:64]), None)
assert verify(pk[:32] + host_root, b"test", test)
assert verify(pk[:32] + host_root, TARGET, sign(host_key, TARGET, 0))
print("Supplied stateful root: the HSM's test signature verifies, and the host signs without the HSM.")

# A constant root closes one mode. A state of None selects the stateless mode.
for name, key, works, closed in (
    ("stateful", sk[:66] + DISABLED, None, 0),
    ("stateless", sk[:48] + DISABLED + sk[64:], 0, None),
):
    public = s.shrincs_pubkey_from_seckey(key)
    assert verify(public, b"test", sign(key, b"test", works)) and not verify(
        public, b"test", sign(key, b"test", closed)
    )
    assert key != s.shrincs_keygen(key[:48], key[64:66])[0]
    print(
        f"Constant {name} root: only the other mode verifies, and the key fails the specification's import check."
    )

# A root that is the hash of a label chosen by the host. Tree hashes are cut to 32 bits here.
t = load()
t.H = lambda *args: s.H(*args)[:4] + bytes(12)
labels = {s.sha256(b"unused %d" % i)[:4] + bytes(12): i for i in range(2**16)}
leaf = s.wots_c_pubkey_gen(host_secret, P, *LEAF, *SHAPE)
i = next(i for i in count() if (root := t.H(P, s.FxmssTree(255, 0), s.to_bytes(i, 16) + leaf)) in labels)
assert t.shrincs_verify(
    TARGET, sign(host_key[:66] + root, TARGET, 0)[:-16] + s.to_bytes(i, 16), b"", pk[:32] + root
)
print(
    f"32-bit roots: the host signs under the cut SHA-256('unused {labels[root]}') after 2^16 labels and {i + 1} roots."
)
print("At 128 bits, the same search takes 2^64 labels and 2^64 roots, or 2^65 hashes.")

assert sign(sk, b"test", 0) == sign(sk, b"test", 0)
assert s.wots_c_pubkey_gen(sk[:16], P, *LEAF, 0, 1) != s.wots_c_pubkey_gen(sk[:16], P, *LEAF, 0, 2)
print("Repeating a message repeats the signature, and each tree shape has its own one-time keys.")

# One state signs four messages. The forger keeps the lowest revealed link of each chain.
openings = []
for msg in (b"fee 1", b"fee 2", b"fee 3", b"fee 4"):
    sig = sign(sk, msg, 0)
    digits = s.wots_c_map_digest(P, digest(sig[1:17], msg), *LEAF, s.from_bytes(sig[18:20]))
    openings.append(zip(digits, words(sig[20:532])))
low = [min(chain) for chain in zip(*openings)]
for n in count():
    R, counter = s.to_bytes(n >> 16, 16), n % 2**16
    digits = s.wots_c_map_digest(P, digest(R, TARGET), *LEAF, counter)
    if digits and all(d >= m for d, (m, _) in zip(digits, low)):
        break
chains = b"".join(s.wots_c_chain_iter(x, m, d, P, *LEAF, j) for j, (d, (m, x)) in enumerate(zip(digits, low)))
assert verify(pk, TARGET, sig[:1] + R + sig[17:18] + s.to_bytes(counter, 2) + chains + sig[532:])
print(f"One state used for four messages: a forgery verifies after 2^{log2(n + 1):.0f} trials.")

# The example in the specification's guide to state management (docs/state.md).
assert len({s.shrincs_sf_leaf_select(bytes([0, 3]), state) for state in range(4)} - {None}) == 4
print("4 one-time keys, 2 bits of state: every value selects a key, so none means exhausted.")
