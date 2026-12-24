"""The interface of a selection signature.

Signing is Fin(Pre(sk), mu). Pre does not read the message. It outputs a
public part pub, a hidden value a and a table x, both vectors over K (see
field.py). Fin hashes (pub, a, mu) to a challenge and reveals a together with
the image of x under a K-linear map that the challenge selects.

Coins come from a function rng(n) that returns n bytes.
"""
from dataclasses import dataclass


@dataclass
class Challenge:
    """The output of sel."""
    row: bytes        # the value of the last hash H
    counter: int      # the least admissible counter
    hidden: list      # the index of the hidden leaf in each repetition


class SelectionSignature:
    """A parameter set of a scheme, with the plain or the compact table.

    With the plain table, x lists tree nodes and pub holds every leaf
    commitment. With the compact table, x holds a few sums of nodes, pub holds
    the sum of the leaf commitments of each repetition, and enc recovers the
    opened nodes and the hidden commitments. Signatures are the same.
    """
    name: str
    compact: bool
    hidden_length: int   # entries of a
    table_length: int    # entries of x

    def gen(self, rng):
        """A key pair (sk, pk) in the encoding of the scheme."""

    def pre(self, sk, rng):
        """A presignature (pub, a, x); pub is a dictionary of byte strings and arrays."""

    def stored(self, pub):
        """The part of pub that inp reads, as one byte string (pk not included)."""

    def inp(self, pk, stored, a):
        """The input iota of the last hash, apart from the message."""

    def digest(self, msg):
        """The string mu that is signed for the message msg."""

    def last_hash(self, iota, mu):
        """The hash function H. A test may replace it on an instance to program it."""

    def first_admissible(self, row, start, stop):
        """The Challenge at the least admissible counter in [start, stop), or None."""

    def challenge_at(self, row, counter):
        """The Challenge at one counter, or None if the counter is not admissible."""
        return self.first_admissible(row, counter, counter + 1)

    def sel(self, row):
        """The Challenge for a value of H, at the least admissible counter."""

    def phi(self, ch, x):
        """The K-linear map from tables to answers; at most answer_length entries."""

    def enc(self, pub, a, ch, z):
        """The signature, from z = phi(ch, x)."""

    def verify(self, pk, mu, sig):
        """The verifier of the scheme, on mu = digest(msg)."""

    def rec(self, pk, salt, ch, nodes, commitments, masked, free):
        """(pub, a) of the plain form from what a signature shows: the opened nodes,
        the commitments of the hidden leaves, the masked values and the free
        coefficients. It does not call H, and pub does not depend on a."""

    def sim(self, pk, ch, rng):
        """A triple (pub, a, z) of the plain form, from rec on uniform inputs."""

    def fin(self, pub, a, x, mu):
        iota = self.inp(pub["pk"], self.stored(pub), a)
        ch = self.sel(self.last_hash(iota, mu))
        return self.enc(pub, a, ch, self.phi(ch, x))

    def sign(self, sk, msg, rng):
        return self.fin(*self.pre(sk, rng), self.digest(msg))
