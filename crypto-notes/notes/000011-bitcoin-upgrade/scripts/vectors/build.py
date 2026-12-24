"""Builds SHRINCS keys and signatures to order, valid or breaking a chosen rule, for generate.py and fuzz.py.

Trees have one real leaf and arbitrary siblings, which makes every position cheap to reach.
"""

import hashlib
import itertools
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, "../shrincs")
from reference import load

S = load()
ZERO = bytes(16)


def stream(label):
    """A repeatable source of bytes. Each row has its own, seeded by its comment."""
    calls = itertools.count()
    return lambda n=16: hashlib.shake_128(f"{label}/{next(calls)}".encode()).digest(n)


def until(make, good):
    return next(x for x in iter(make, None) if good(x))


def digits(data):
    return [int(c, 16) for c in data.hex()]


def pattern(n):
    return bytes(i % 251 for i in range(n))


def flip(data, *places):
    return bytes(b ^ (i in places) << i % 8 for i, b in enumerate(data))


def same(x):
    return x


def always(*_):
    return True


def climb(seed, node, index, path, address):
    """The root that a node and its Merkle path lead to."""
    for level, sibling in enumerate(path):
        pair = sibling + node if index >> level & 1 else node + sibling
        node = S.H(seed, address(level + 1, index >> level + 1), pair)
    return node


def stateful(
    rnd,
    prefix,
    message,
    seed,
    other,
    root_if,
    claim,
    swap,
    depth=1,
    index=1,
    width=None,
    nodes=None,
    sibling=None,
    total=240,
    counter=None,
    digits_if=always,
    R=None,
):
    """A public key and stateful signature. The options set its position, lengths and digit sum."""
    height = 255 - depth

    def tree():
        secrets = [rnd() for _ in range(32)]
        chains = lambda stops: b"".join(
            S.wots_c_chain_iter(secrets[i], 0, stops[i], seed, height, index, i) for i in range(32)
        )
        leaf = S.T_sf(seed, S.WotsCPk(height, index), chains([15] * 32))
        path = [sibling(leaf) if sibling else rnd() for _ in range(depth if nodes is None else nodes)]
        return climb(seed, leaf, index, path, lambda l, i: S.FxmssTree((height + l) % 256, i)), chains, path

    root, chains, path = until(tree, lambda t: root_if(t[0]))
    sl_root, sf_root = (root, other(root)) if swap else (other(root), claim(root))
    while True:
        r = R or rnd()
        digest = S.H_msg_sf(r, seed, sf_root, height, index, prefix + sl_root + message)
        for c in range(2**16) if counter is None else [counter]:
            d = digits(S.H_grind(seed, S.WotsCGrind(height, index), digest, c))
            if sum(d) == total and digits_if(d):
                position = index.to_bytes((min(depth, 64) + 7) // 8 if width is None else width, "big")
                return (
                    seed + sl_root + sf_root,
                    bytes([height]) + r + position + c.to_bytes(2, "big") + chains(d) + b"".join(path),
                )


def stateless(
    rnd,
    prefix,
    message,
    seed,
    other,
    root_if,
    claim,
    swap,
    top=300,
    nodes=9,
    sibling=None,
    position_if=always,
    checksums=[None] * 5,
    R=None,
):
    """A public key and stateless signature.

    Only the top layer needs a real one-time key. Any bytes below it lead to some root.
    """
    secret = rnd()
    leaf = S.wots_tw_pubkey_gen(secret, seed, 4, 0, top)
    top_root = lambda path: climb(seed, leaf, top, path, lambda l, i: S.XmssTree(4, 0, l, i))
    path = until(
        lambda: [sibling(leaf) if sibling else rnd() for _ in range(nodes)], lambda p: root_if(top_root(p))
    )
    root = top_root(path)
    sl_root, sf_root = (other(root), root) if swap else (claim(root), other(root))
    while True:
        r = R or rnd()
        sf_root = other(root) if R else sf_root  # with R fixed, the other root is what varies
        digest, tree, key = S.slh_dsa_digest_message(r, seed, sl_root, prefix + sf_root + message)
        if tree >> 27 == top and position_if(S.base_2b(digest, 13, 10), key):
            break
    sig, size = b"\xff" + r, 2240
    result = lambda part, t=tree, k=key: S.fors_pubkey_from_sig(part, digest, seed, 0, t, k)
    for layer, checksum in enumerate(checksums):
        part = until(
            lambda: rnd(size), lambda p: checksum is None or 480 - sum(digits(result(p))) == checksum
        )
        sig, node, size = sig + part, result(part), 704
        result = lambda part, t=tree, k=key, n=node, l=layer: S.xmss_pubkey_from_sig(k, part, n, seed, l, t)
        tree, key = tree >> 9, tree % 512
    return seed + sl_root + sf_root, sig + S.wots_tw_sign(node, secret, seed, 4, 0, top) + b"".join(path)


def build(
    mode,
    comment,
    message=pattern(32),
    ctx=b"",
    prefix=None,
    signed=None,
    seed=None,
    other=None,
    root_if=always,
    claim=same,
    swap=False,
    key=same,
    sig=same,
    **options,
):
    """A public key, message, context and signature in the given mode, with the comment as their seed.

    prefix, signed   are signed in place of the encoded context and the message
    other            gives the unused mode's root
    root_if          is a condition that the signing mode's root must meet
    claim, swap      alter that root in the public key, or exchange the roots, before signing
    key, sig         alter the public key and the signature after signing
    """
    rnd = stream(f"{mode.__name__}: {comment}")
    pubkey, signature = mode(
        rnd,
        bytes([0, len(ctx) % 256]) + ctx if prefix is None else prefix,
        signed or message,
        seed or rnd(),
        other or (lambda _: rnd()),
        root_if,
        claim,
        swap,
        **options,
    )
    return key(pubkey), message, ctx, sig(signature)
