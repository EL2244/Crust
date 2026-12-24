"""Buying a key with an ordinary EM-128f signature: a restricted adaptor signature.

The holder knows the secret t of an ordinary public key X, here called the target. It
chooses the key s of one node of the signer's tree, and tells the signer only that node's
children, with t encrypted under s. Signing needs only the children, while verifying needs
the node, so the completed signature gives the signer s and hence t.

    holder = Holder(scheme, t, target)
    signer = Signer(scheme, key, public_key, message, target, holder.first_message)
    offer = holder.offer(public_key, message, signer.second_message)
    signature = holder.complete(signer.presign(offer, records.append))
    extract(scheme, records, message, signature) == (target, t)

Each object serves one session. The caller supplies a private, authenticated channel,
fixes one target for each message, and keeps every record until the message is worthless.
"""

import hashlib
import itertools
import os
from typing import NamedTuple

import aes
from common import chunks, cut, require, to_bytes, to_int, with_lengths, xor
from faest import Faest
from native import prg

LOCKABLE = range(3, 127)  # the nodes of depth 2 to 6

# Some half of the tree is not opened whole, and at most 17 of its 32 nodes of depth 6 are hidden.
LEAST_WEIGHT = 15


def hashed(length, *fields):
    return hashlib.shake_256(with_lengths([b"faest adaptor 1", *fields], 8)).digest(length)


def add_to_word(block, index, amount):
    words = chunks(block, 4)
    words[index] = to_bytes((to_int(words[index]) + amount) % 2**32, 4)
    return b"".join(words)


# The holder's proof

class Statement(NamedTuple):
    """Some s and some valid key t of target have PRG(s, z) = children || ciphertext + t."""
    context: bytes
    target: bytes
    z: bytes
    children: bytes
    ciphertext: bytes


class Link(Faest):
    """FAEST's proof system with t || s as its secret and a Statement as its public key."""

    def __init__(self):
        super().__init__("EM-128f", "v3", witness_bits=640 + 448 + 3 * 512)

    def hash(self, domain, data, length):
        # The prefix gives each input a length that a signature never uses in that domain.
        return super().hash(domain, b"adaptor link" + data, length)

    def digest(self, statement, message=None):
        context, target, *rest = statement
        return hashed(32, b"statement", context, *cut(target, 16, 16), *rest)

    def witness(self, secret, statement):
        t, s = cut(secret, 16, 16)
        blocks = (aes.block_witness(s, add_to_word(statement.z, 0, i)) for i in range(3))
        return (super().witness(t, statement.target)
                + s + aes.key_schedule_witness(s) + b"".join(blocks))

    def constraints(self, algebra, wires, statement):
        t, s = wires[:128], wires[640:768]
        result, keys = algebra.key_schedule(s, wires[768:1088])
        result += algebra.booleans(wires) + [algebra.product(t[0], t[1])]
        result += algebra.even_mansour(t, statement.target, wires[128:640])
        outputs = chunks(algebra.public(statement.children), 128)
        outputs.append(algebra.xor(t, algebra.public(statement.ciphertext)))
        for i, states in enumerate(chunks(wires[1088:], 512)):
            block = algebra.public(add_to_word(statement.z, 0, i))
            result += algebra.block(keys, block, outputs[i], states)
        return result

    def make_proof(self, statement, t, s, fresh):
        mu = self.digest(statement)
        root, iv_pre, high = cut(hashed(42, b"proof coins", fresh, t, s, mu), 16, 16, 10)
        state = self.commit(statement, mu, root, iv_pre, high=high)
        return self.finish(self.prove(state, t + s), mu)

    def check_proof(self, statement, proof):
        mu = self.digest(statement)
        return self.accepts(statement, mu, self.open(statement, mu, proof))


LINK = Link()


# Choosing the node, so that the final challenge is distributed as in an ordinary signature

def weighted_nodes(opened):
    """Each opened lockable node, listed once for every node of depth 6 at or below it."""
    return [node for node in opened if node in LOCKABLE
            for _ in range(2 ** (7 - (node + 1).bit_length()))]


def draw_node(scheme, seed):
    """Draws a dummy admissible challenge, and one of its nodes in proportion to weight."""
    for n in itertools.count():
        dummy, coin = cut(hashed(47, b"node", seed, to_bytes(n, 8)), 15, 32)
        if challenge := scheme.challenge(dummy + bytes(1)):
            nodes = weighted_nodes(challenge.opened)
            return nodes[to_int(coin) % len(nodes)]


def keep(node, opened, coin):
    """If the node is opened, true with probability LEAST_WEIGHT over the total weight."""
    return node in opened and to_int(coin) % len(weighted_nodes(opened)) < LEAST_WEIGHT


# The protocol

def commit_to_nonce(target, nonce):
    return hashed(32, b"commit", *cut(target, 16, 16), nonce)


def session(scheme, public_key, message, target, iv_pre, node):
    """A digest of the session, and the node's first AES input z."""
    context = hashed(32, b"context", scheme.variant.encode(), *cut(public_key, 16, 16), message,
                     *cut(target, 16, 16), iv_pre, bytes([node]))
    iv = scheme.iv(public_key, scheme.digest(public_key, message), iv_pre)
    return context, add_to_word(iv, 3, node)


class Record(NamedTuple):
    """What the signer needs to extract t. Together with the signature, it gives t to anyone."""
    message: bytes
    node: int
    statement: Statement
    presignature: bytes


class Holder:
    """The seller. The target must be the key stored with t, never one from a request."""

    def __init__(self, scheme, t, target, random=os.urandom):
        require(scheme.name == "EM-128f", "parameter set")
        require(scheme.is_key(t, target), "not our key")
        self.scheme, self.t, self.target, self.random, self.s = scheme, t, target, random, None
        self.nonce = hashed(32, b"holder nonce", random(32), t, target)
        self.first_message = commit_to_nonce(target, self.nonce)

    def offer(self, public_key, message, second_message):
        nonce, self.nonce = self.nonce, None
        require(nonce, "session used")
        their_nonce, (self.node,) = cut(second_message, 16, 1)
        require(self.node in LOCKABLE, "node")
        self.public_key, self.message = public_key, message
        self.iv_pre = xor(nonce[:16], their_nonce)
        context, z = session(self.scheme, public_key, message, self.target, self.iv_pre, self.node)
        self.s = hashed(16, b"lock", self.random(32), self.t, context)
        children, pad = cut(prg(self.s, z, 0, 48), 32, 16)
        statement = Statement(context, self.target, z, children, xor(self.t, pad))
        proof = LINK.make_proof(statement, self.t, self.s, self.random(32))
        return nonce + children + statement.ciphertext + proof

    def complete(self, presignature):
        """A valid signature. Showing it to the signer hands over t."""
        require(self.s, "no offer")
        parts = self.scheme.parse(presignature)
        require(parts and parts.iv_pre == self.iv_pre and self.node in parts.opened,
                "not this session")
        signature = self.scheme.replace_node(presignature, self.node, self.s)
        require(self.scheme.verify(self.public_key, self.message, signature), "does not verify")
        return signature


class Signer:
    """The buyer. Its public key must be the one stored with its secret key."""

    def __init__(self, scheme, key, public_key, message, target, first_message, random=os.urandom):
        require(scheme.name == "EM-128f", "parameter set")
        require(scheme.is_key(key, public_key), "not our key")
        require(len(target) == len(first_message) == 32, "length")
        self.scheme, self.key, self.public_key, self.random = scheme, key, public_key, random
        self.message, self.target, self.first_message = message, target, first_message
        coins = hashed(48, b"signer nonce", random(32), key, scheme.variant.encode(),
                       public_key, message, target, first_message)
        self.nonce, self.node = coins[:16], draw_node(scheme, coins[16:])
        self.second_message = self.nonce + bytes([self.node])

    def presign(self, offer, save):
        """The pre-signature. save(record) must store the record durably, or raise."""
        nonce, self.nonce = self.nonce, None
        require(nonce, "session used")
        scheme, public_key, node = self.scheme, self.public_key, self.node
        their_nonce, children, ciphertext, proof = cut(offer, 32, 32, 16, LINK.signature_bytes)
        require(commit_to_nonce(self.target, their_nonce) == self.first_message, "commitment")
        iv_pre = xor(their_nonce[:16], nonce)
        context, z = session(scheme, public_key, self.message, self.target, iv_pre, node)
        statement = Statement(context, self.target, z, children, ciphertext)
        require(LINK.check_proof(statement, proof), "proof")

        mu, fresh = scheme.digest(public_key, self.message), self.random(32)
        planted = {2 * node + 1: children[:16], 2 * node + 2: children[16:]}
        for attempt in itertools.count(1):
            coins = hashed(58, b"attempt", fresh, self.key, context, children, to_bytes(attempt, 8))
            root, high, coin = cut(coins, 16, 10, 32)
            state = scheme.commit(public_key, mu, root, iv_pre, planted, high)
            counter, challenge = scheme.find_challenge(scheme.prove(state, self.key), mu)
            if keep(node, challenge.opened, coin):  # any other attempt must stay secret
                break

        state.tree.nodes[node] = bytes(16)
        presignature = scheme.assemble(state, mu, counter, challenge)
        view = scheme.open(public_key, mu, presignature, planted)
        require(scheme.accepts(public_key, mu, view) and node in view.opened, "self-check")
        save(Record(self.message, node, statement, presignature))
        return presignature


def extract(scheme, records, message, signature):
    """The target and a key for it, from the record that the signature completes; or None."""
    parts = scheme.parse(signature)
    for record in records:
        if not parts or record.message != message or record.node not in parts.opened:
            continue
        s, statement = parts.opened[record.node], record.statement
        t = xor(statement.ciphertext, prg(s, statement.z, 0, 48)[32:])
        if (scheme.replace_node(record.presignature, record.node, s) == signature
                and scheme.is_key(t, statement.target)):
            return statement.target, t
    return None
