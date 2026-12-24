"""Extractable votes: votes for two messages on one nonce let anyone sign as the voter.

A vote is a FAEST′ signature, the correction e of an eleventh mask rho, and the value
z = rho + g1 k + g2 k^2, where g = (g1, g2) is a hash of the nonce and the message.
Each function takes a FAEST′ scheme, whichever variant the key's ordinary signatures use.

This module keeps no state. The caller must vote at most once for each slot, and under
FAEST′ must never sign an ordinary message that starts with PREFIX.
"""

from typing import NamedTuple

from common import (are_bytes, combine, cut, decode, divide, dot, encode, multiply, powers,
                    require, solver, tagged_hash, to_bytes, to_int, xor)
from faest import GATE_BYTES, MASKS

PREFIX = b"one-time vote"
EXTRA_BYTES = GATE_BYTES + 16
BASIS, SQUARED_BASIS = powers(2, 128), powers(4, 128)


class Evidence(NamedTuple):
    """What an accepted vote says about the key k."""
    delta: int
    s: int  # a constant of the nonce, plus k * delta
    g: bytes
    z: int


def weights(g):
    """The columns of the map from k to g1 k + g2 k^2, which is linear over GF(2)."""
    return [dot(decode(g), pair) for pair in zip(BASIS, SQUARED_BASIS)]


def signed_string(g, z, v):
    return PREFIX + g + encode([z, v])


def commit(scheme, key, public_key, slot):
    require(scheme.variant == "prime", "votes use FAEST'")
    require(scheme.is_key(key, public_key), "not our key")
    coins = tagged_hash(32, b"coins", scheme.identifier, key, *cut(public_key, 16, 16), slot)
    return scheme.commit(public_key, None, *cut(coins, 16, 16), masks=MASKS + 1)


def presign(scheme, key, state):
    """Completes everything that does not depend on the message, the nonce included."""
    scheme.prove(state, key)
    state.e = to_bytes(state.c_mult[MASKS], GATE_BYTES)
    state.nonce = tagged_hash(32, b"nonce", state.chall2, state.e)
    return state


def respond(key, state, message):
    """The values g, z and v."""
    g = tagged_hash(32, b"digest", state.nonce, message)
    return (g, state.u_masks[MASKS] ^ combine(weights(g), to_int(key)),
            state.v_masks[MASKS] ^ dot(weights(g), state.v[:128]))


def make_nonce(scheme, key, public_key, slot):
    """The 32 bytes that the voter registers for a slot."""
    return presign(scheme, key, commit(scheme, key, public_key, slot)).nonce


def make_vote(scheme, key, public_key, slot, message):
    state = presign(scheme, key, commit(scheme, key, public_key, slot))
    g, z, v = respond(key, state, message)
    signature = scheme.finish(state, scheme.digest(public_key, signed_string(g, z, v)))
    return signature + state.e + to_bytes(z, 16)


def check(scheme, public_key, nonce, message, vote):
    """The evidence in a valid vote, or None."""
    require(scheme.variant == "prime", "votes use FAEST'")
    if not are_bytes(public_key, nonce, message, vote):
        return None
    if len(public_key) != 32 or len(vote) != scheme.signature_bytes + EXTRA_BYTES:
        return None
    signature, e, z = cut(vote, scheme.signature_bytes, GATE_BYTES, 16)
    view = scheme.open(public_key, None, signature, extra_corrections=[to_int(e)])
    if view is None or tagged_hash(32, b"nonce", view.chall2, e) != nonce:
        return None
    g, z, q = tagged_hash(32, b"digest", nonce, message), to_int(z), view.q[:128]
    v = view.q_masks[MASKS] ^ dot(weights(g), q) ^ multiply(z, view.delta)
    if not scheme.accepts(public_key, scheme.digest(public_key, signed_string(g, z, v)), view):
        return None
    return Evidence(view.delta, dot(BASIS, q), g, z)


def extract(scheme, public_key, nonce, message, vote, other_message, other_vote):
    """A secret key for public_key, from two conflicting votes; otherwise None."""
    first = check(scheme, public_key, nonce, message, vote)
    second = check(scheme, public_key, nonce, other_message, other_vote)
    if first is None or second is None:
        return None
    if first.delta != second.delta:  # as for Schnorr
        candidates = [divide(first.s ^ second.s, first.delta ^ second.delta)]
    elif first.g != second.g:  # the voter found two messages with one challenge
        solve, kernel = solver(weights(xor(first.g, second.g)))
        root = solve(first.z ^ second.z)
        candidates = [] if root is None else [root ^ offset for offset in [0] + kernel]
    else:
        return None
    keys = (to_bytes(candidate, 16) for candidate in candidates)
    return next((key for key in keys if scheme.is_key(key, public_key)), None)
