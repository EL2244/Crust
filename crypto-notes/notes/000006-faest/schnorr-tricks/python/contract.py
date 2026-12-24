"""Sign-to-contract: an ordinary signature that secretly commits to data.

Every signature of an f set has a 32-byte tag: iv_pre, followed by the opened node that
covers the last leaf that is not hidden. The last two leaves lie in one group, so that
node is one of 13. The signer guesses which, makes H(mu, salt, data) the tag, and
starts again with new coins unless the challenge agrees with the guess.
"""

import itertools
import os

from common import are_bytes, cut, require, tagged_hash, to_bytes, to_int

SALT_BYTES = 32


def has_tag(scheme):
    return scheme.name.endswith("f")


def candidates(scheme):
    """The last leaf, its ancestors below the root, and its sibling, in order of precedence."""
    require(has_tag(scheme), "only the f sets have a tag")
    last = node = 2 * scheme.leaf_count - 2
    path = []
    while node:
        path.append(node)
        node = (node - 1) // 2
    return path + [last - 1]


def tag_node(scheme, challenge):
    return next(node for node in candidates(scheme) if node in challenge.opened)


def tag(scheme, signature):
    """The tag of a valid signature. Reading it takes neither the key nor the message."""
    parts = scheme.parse(signature)
    return parts.iv_pre + parts.opened[tag_node(scheme, parts.challenge)]


def commitment(mu, salt, data):
    return tagged_hash(32, b"contract", mu, salt, data)


def sign(scheme, key, public_key, message, data, rho=None):
    """The signature and the salt that opens it, which is secret until it is used."""
    require(scheme.is_key(key, public_key), "not our key")
    rho = os.urandom(16) if rho is None else rho
    mu, nodes = scheme.digest(public_key, message), candidates(scheme)
    for attempt in itertools.count():
        coins = tagged_hash(SALT_BYTES + 48, b"contract coins", key, scheme.name.encode(),
                            scheme.variant.encode(), mu, data, rho, to_bytes(attempt, 8))
        salt, root, guess = cut(coins, SALT_BYTES, 16, 32)
        node = nodes[to_int(guess) % len(nodes)]
        iv_pre, planted = cut(commitment(mu, salt, data), 16, 16)
        state = scheme.prove(scheme.commit(public_key, mu, root, iv_pre, {node: planted}), key)
        counter, challenge = scheme.find_challenge(state, mu)
        if tag_node(scheme, challenge) == node:  # any other attempt must stay secret
            signature = scheme.assemble(state, mu, counter, challenge)
            require(check(scheme, public_key, message, signature, data, salt), "self-check")
            return signature, salt


def check(scheme, public_key, message, signature, data, salt):
    """Whether the signature is valid and commits to data."""
    if not (has_tag(scheme) and are_bytes(data, salt) and len(salt) == SALT_BYTES
            and scheme.verify(public_key, message, signature)):
        return False
    return tag(scheme, signature) == commitment(scheme.digest(public_key, message), salt, data)
