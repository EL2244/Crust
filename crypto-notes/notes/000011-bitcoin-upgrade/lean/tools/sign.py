#!/usr/bin/env python3
"""Prints Test/sign.csv: keys and signatures of shrincs.py, each accepted by its verifier. Two are on sparse trees made for the test."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts" / "shrincs"))
import shrincs

SEED, SPARSE = bytes(range(48)), 2
CASES = [  # shape, depth, state, message, context, comment
    (0, 3, 1, b"abc", b"", "unbalanced"),
    (1, 2, 2, b"", b"context", "balanced"),
    (SPARSE, 64, 2**64 - 1, b"abc", b"c" * 255, "the greatest index"),
    (SPARSE, 56, 0x55_5555_5555_5555, b"m" * 100, b"c", "alternating sides"),
    (0, 255, 254, b"abc", b"", "height 0 and index 1"),
    (0, 255, 255, b"abc", b"", "height 0 and index 0"),
    (1, 9, 300, b"abc", b"", "an index of two bytes"),
    (0, 3, None, b"abc", b"context", "stateless"),
]
node, select = shrincs.fxmss_node, shrincs.shrincs_sf_leaf_select


def sparse_node(sk_seed, index, height, pk_seed, shape, depth):
    """A tree of one leaf and the nodes above it; every other place holds the sum of its height and index."""
    if shape == SPARSE and index != state >> height - (255 - depth):
        return (height + index).to_bytes(16, "big")
    return node(sk_seed, index, height, pk_seed, shape, depth)


shrincs.fxmss_node = sparse_node
shrincs.shrincs_sf_leaf_select = lambda s, state: (255 - s[1], state) if s[0] == SPARSE else select(s, state)
stateless_root = shrincs.shrincs_keygen(SEED, bytes([0, 1]))[0][48:64]
print("seed,shape,depth,height,index,message,ctx,pubkey,signature,comment")
for shape, depth, state, message, ctx, comment in CASES:
    structure = bytes([shape, depth])
    if shape == SPARSE:
        secret = SEED + stateless_root + structure + sparse_node(SEED[:16], 0, 255, SEED[32:], shape, depth)
    else:
        secret = shrincs.shrincs_keygen(SEED, structure)[0]
    key, signature = shrincs.shrincs_pubkey_from_seckey(secret), shrincs.shrincs_sign(message, ctx, secret, state, None)
    assert shrincs.shrincs_verify(message, signature, ctx, key)
    height, index = (255, 0) if state is None else shrincs.shrincs_sf_leaf_select(structure, state)
    print(SEED.hex(), shape, depth, height, index, message.hex(), ctx.hex(), key.hex(), signature.hex(), comment, sep=",")
