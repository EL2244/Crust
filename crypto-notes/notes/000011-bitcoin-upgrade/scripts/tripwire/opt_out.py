#!/usr/bin/env python3
"""Which secrets spend an output once ECC leaves are disabled (Chapter 3, Appendix B).

SHRINCS parts are made and checked by ../shrincs/shrincs.py, or by the reference code if SHRINCS_BIP
is set. EC parts are ideal signatures, with the lengths used in ../weights.py. A leaf is a version
and one key, and is signed along with the transaction.
"""

import sys
from collections import namedtuple
from functools import cache
from hashlib import sha256, shake_256
from itertools import count
from math import log2

sys.path[:0] = ["..", "../shrincs"]
import weights as W
from reference import DISABLED, load

S = load()
SMALLEST_TREE = bytes([S.FXMSS_SHAPE_UNBALANCED, 1])
EC_KEY, EC_SIGNATURE = W.P521
Leaf = namedtuple("Leaf", "version shrincs ec")


def expand(label, n):
    return shake_256(label).digest(n)


OWN_SECRET, OWN = S.shrincs_keygen(expand(b"the owner's seed", 48), SMALLEST_TREE)
PUBLISHED_SECRET, PUBLISHED = S.shrincs_keygen(expand(b"a published seed", 48), SMALLEST_TREE)
CLOSED_SECRET = PUBLISHED_SECRET[:48] + DISABLED + PUBLISHED_SECRET[64:]  # a constant stateless root
CLOSED = S.shrincs_pubkey_from_seckey(CLOSED_SECRET)
DEEP_SECRET, DEEP = S.shrincs_keygen(expand(b"a published seed", 48), bytes([S.FXMSS_SHAPE_UNBALANCED, 3]))
DERIVED_SECRET, DERIVED = S.shrincs_keygen(expand(b"the owner's EC secret", 48), SMALLEST_TREE)
EVERYDAY, SECOND = expand(b"first EC key", EC_KEY), expand(b"second EC key", EC_KEY)

ECC_LEAF = Leaf("ECC", b"", EVERYDAY)
OUTPUTS = {
    "No backup": [ECC_LEAF],
    "SHRINCS backup": [ECC_LEAF, Leaf("PQC", OWN, b"")],
    "Hybrid backup": [ECC_LEAF, Leaf("PQC", OWN, SECOND)],
    "Opt-out leaf": [ECC_LEAF, Leaf("PQC", PUBLISHED, SECOND)],
    "  stateful only": [ECC_LEAF, Leaf("PQC", CLOSED, SECOND)],
    "Backup seed from EC": [ECC_LEAF, Leaf("PQC", DERIVED, b"")],
}
EXPECTED = {
    "No backup": ["EC", "nobody", "nobody", "nobody", "nobody"],
    "SHRINCS backup": ["EC or SHRINCS", "SHRINCS", "SHRINCS", "SHRINCS", "SHRINCS"],
    "Hybrid backup": ["EC", "EC and SHRINCS", "EC and SHRINCS", "nobody", "SHRINCS"],
    "Opt-out leaf": ["EC", "EC", "EC", "nobody", "anyone"],
    "  stateful only": ["EC", "EC", "nobody", "nobody", "anyone"],
    "Backup seed from EC": ["EC", "EC", "EC", "EC", "EC"],
}
RULES = BEFORE, PROPOSED, STATELESS_HYBRIDS, PLAIN_ONLY, SKIP_EC = (
    "before disabling",
    "as proposed",
    "hybrids stateless",
    "plain SHRINCS only",
    "EC parts unchecked",
)


def sighash(leaf, transaction=b""):
    return sha256(leaf.version.encode() + leaf.shrincs + leaf.ec + transaction).digest()


def sign_ec(key, message):
    """The ideal scheme's one valid signature. Only a holder of the EC secret, or the verifier, calls this."""
    return expand(key + message, EC_SIGNATURE)


@cache
def sign_shrincs(secret, message, state):
    """A stateful signature from the given state, or a stateless one if that is None."""
    return S.shrincs_sign(message, b"", secret, state, None)


def sign(leaf, held, state):
    """The parts that can be made from the held secrets and the published ones. Any other part is wrong."""
    m = sighash(leaf)
    ec = sign_ec(leaf.ec, m) if "EC" in held else bytes(EC_SIGNATURE)
    known = {PUBLISHED: PUBLISHED_SECRET, CLOSED: CLOSED_SECRET}
    known |= {OWN: OWN_SECRET} if "SHRINCS" in held else {}
    known |= {DERIVED: DERIVED_SECRET} if "EC" in held else {}
    if leaf.shrincs in known:
        return sign_shrincs(known[leaf.shrincs], m, state), ec
    return sign_shrincs(PUBLISHED_SECRET, m, 0), ec


def valid(rule, leaf, shrincs, ec):
    m = sighash(leaf)
    if leaf.version == "ECC":
        return rule == BEFORE and ec == sign_ec(leaf.ec, m)
    if leaf.ec and rule == PLAIN_ONLY:
        return False
    if leaf.ec and rule == STATELESS_HYBRIDS and len(shrincs) != W.STATELESS[1]:
        return False
    if leaf.ec and rule != SKIP_EC and ec != sign_ec(leaf.ec, m):
        return False
    return S.shrincs_verify(m, shrincs, b"", leaf.shrincs)


def who_can_spend(rule, output):
    def spends(*held):
        return any(valid(rule, leaf, *sign(leaf, held, state)) for leaf in output for state in (0, None))

    if spends():
        return "anyone"
    alone = [secret for secret in ("EC", "SHRINCS") if spends(secret)]
    return " or ".join(alone) or ("EC and SHRINCS" if spends("EC", "SHRINCS") else "nobody")


print(f"{'Secrets that spend':20}" + "".join(f"{rule:22}" for rule in RULES).rstrip())
for name, output in OUTPUTS.items():
    row = [who_can_spend(rule, output) for rule in RULES]
    print(f"{name:20}" + "".join(f"{cell:22}" for cell in row).rstrip())
    assert row == EXPECTED[name]

print("\nThe opt-out leaf")
opt_out = OUTPUTS["Opt-out leaf"][1]
for transaction in range(10):
    m = sighash(opt_out, bytes([transaction]))
    for signed in m, m + sign_ec(SECOND, m):  # a concatenated hybrid, and a sequential one
        part = sign_shrincs(PUBLISHED_SECRET, signed, 0)
        assert len(part) == W.STATEFUL[1] and S.shrincs_verify(signed, part, b"", PUBLISHED)
        assert not S.shrincs_verify(signed + b"x", part, b"", PUBLISHED)
print("  A stranger adds the SHRINCS part to ten EC signatures, always from state 0, in either kind of hybrid.")

for name, secret, expected in (
    ("three levels", DEEP_SECRET, [548, 564, 580, 5777]),
    ("one level", PUBLISHED_SECRET, [548, 5777]),
    ("one level and a constant stateless root", CLOSED_SECRET, [548]),
):
    leaf = Leaf("PQC", S.shrincs_pubkey_from_seckey(secret), SECOND)
    m = sighash(leaf)
    deeper = secret[:64] + bytes([S.FXMSS_SHAPE_UNBALANCED, 3]) + secret[66:]
    attempts = [sign_shrincs(secret, m, state) for state in (0, 1, None)] + [sign_shrincs(deeper, m, 2)]
    sizes = {len(a) for a in attempts if valid(PROPOSED, leaf, a, sign_ec(SECOND, m))}
    print(f"  With {name}, a stranger's replacement is accepted at sizes {sorted(sizes)}.")
    assert sorted(sizes) == expected

# The maker's search, with tree nodes cut to 24 bits: a seed whose first one-time key is also an inner node.
T = load()
T.H, T.T_sf = (lambda *args, f=f: f(*args)[:3] + bytes(13) for f in (S.H, S.T_sf))
P, TWO_LEVELS = PUBLISHED[:16], bytes([S.FXMSS_SHAPE_BALANCED, 2])
seeds = {T.wots_c_pubkey_gen(seed, P, 254, 0, *SMALLEST_TREE): seed for seed in (S.to_bytes(i, 16) for i in range(256))}
hidden = expand(b"a hidden key", 32)
leaf = T.wots_c_pubkey_gen(hidden[:16], P, 253, 0, *TWO_LEVELS)
i = next(i for i in count() if (node := T.H(P, S.FxmssTree(254, 0), leaf + S.to_bytes(i, 16))) in seeds)
root = T.fxmss_node(seeds[node], 0, 255, P, *SMALLEST_TREE)
path = S.to_bytes(i, 16) + T.fxmss_node(seeds[node], 1, 254, P, *SMALLEST_TREE)
larger = T.shrincs_sign(m, b"", hidden + P + DISABLED + TWO_LEVELS + root, 0, None)[:-32] + path
assert T.shrincs_verify(m, larger, b"", P + DISABLED + root) and len(larger) == 564
assert not S.shrincs_verify(m, larger, b"", P + DISABLED + root)
print(f"  24-bit nodes: after 256 seeds and {i + 1} inner nodes, a key of one level accepts {len(larger)} bytes.")

# The maker pairs a one-time keys with b inner nodes of one hash each, and needs ab = 2^128.
one_time_key = S.WOTS_C_CHAIN_COUNT * 16 + 1
print(f"  A maker who picks the seed can hide a deeper tree in 2^{log2(4 * one_time_key * 2**128) / 2:.1f} hashes.")

print(f"\n{'Input weight (WU)':32}{'before':>8}{'after':>8}")
print(f"{'No backup':32}{W.input_weight(W.leaf(*W.P521, depth=0)):8}")
for name, sizes in (
    ("SHRINCS backup, stateless", W.STATELESS),
    ("SHRINCS backup, stateful", W.STATEFUL),
    ("Opt-out leaf", W.hybrid(W.STATEFUL, W.P521)),
    ("  if hybrids must be stateless", W.hybrid(W.STATELESS, W.P521)),
):
    print(f"{name:32}{W.input_weight(W.leaf(*W.P521)):8}{W.input_weight(W.leaf(*sizes)):8}")
both = W.hybrid(W.P521, W.SECP256K1)
print(f"{'Opt-out to secp256k1':32}{W.input_weight(W.leaf(*both)):8}{W.input_weight(W.leaf(*W.hybrid(W.STATEFUL, both))):8}")

light, heavy = (W.input_weight(W.leaf(*W.hybrid(mode, W.P521))) for mode in (W.STATEFUL, W.STATELESS))
print(f"\nA stateless backup weighs {W.input_weight(W.leaf(*W.STATELESS)) / light:.1f} times the opt-out")
print(f"A stateless hybrid weighs {heavy / light:.1f} times a stateful one")

before, after = (W.tx_weight([W.leaf(*sizes)], 2) for sizes in (W.P521, W.STATELESS))
print(f"One input and two outputs, signed again statelessly: {before} -> {after} WU ({after / before:.1f} times)")
