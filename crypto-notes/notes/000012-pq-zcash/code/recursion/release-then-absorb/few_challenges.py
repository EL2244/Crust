#!/usr/bin/env python3
"""Rows, round errors, bytes and hash calls for the shapes costed under Theorem 33, and the bits that their short
history guarantees. The output is in few_challenges.out.

The layout follows Part A of short-proofs/release-absorb-proofs.md. A slice holds g Keccak calls, and a position is one round of one call.
 - Data: 1,600 virtual rows hold each round's input state, so a gate's two sides are linear at its own position.
   The last round's outputs go in further rows, one bit per sub-strand.
 - Words: each of the 25 input and 25 output lanes of a call is a class of 64-bit words, and each word has one affine
   equation. The unused positions of a word row serve as the tail of the row that holds it.
 - Quotients: two groups of 800 lanes share one quotient, with one mask row per side.
 - M and the pads have rows of their own, whose tails are the unused coefficients of the pads.
 - Each family of readings has a row R', each message a row R, and the pin a row U_0 over GF(2^64).
A BLAKE3 round is laid out alike. Its data are the state, the message and the 48 x 31 carries. Each carry is a gate, and
so is each bit of state or message that passes to the next round, with an empty product."""

from collections import namedtuple
from itertools import combinations_with_replacement
from math import ceil, e as E, gcd, lgamma, log, log2, prod

import row_proof

S, C, F = 16, 8, 128  # slices, degree of the challenge field over K, and its bits
GROUPS, WORD = 2, 64
PIN_BITS, SALT, NONCE = 64, 32, 6
MOST_GRINDING = 20
Hash = namedtuple('Hash', 'rho lanes outputs classes')  # a round has as many bits of data as lanes
KECCAK, BLAKE3 = Hash(12, 1600, 1600, 50), Hash(7, 48 * 31 + 1024, 512, 24)


def log_binomial(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def log_sum(*bits):
    """The error, in bits, of a sum of errors given in bits."""
    return -log2(sum(2.0**-b for b in bits))


def excesses(e, rho):
    """The excess degree E*d of each family: a and b for each group, then pl, lin and gl."""
    return 2 * GROUPS * [e * F] + [e * C, e * rho * C, e * F]


def merges(e, rho):
    """For each number of messages, the split of the families that has the least largest excess."""
    splits = {()}
    for x in excesses(e, rho):  # the next family joins a message or starts one
        splits = {
            tuple(sorted(m[:i] + (sum(m[i : i + 1]) + x,) + m[i + 1 :])) for m in splits for i in range(len(m) + 1)
        }
    return {n: list(min((m for m in splits if len(m) == n), key=lambda m: m[::-1])) for n in set(map(len, splits))}


class Tree:
    """Merkle nodes of a given width. One call hashes the children of a node, so the rate bounds the arity."""

    def __init__(self, node, rate, levels):
        self.node, self.rate, self.levels = node, rate, levels
        most = (rate - 1) // node
        self.shapes = sorted(
            combinations_with_replacement(range(2, most + 1), levels), key=lambda a: (sum(a), -prod(a))
        )

    def calls(self, nbytes):
        return nbytes // self.rate + 1


NARROW, WIDE = Tree(32, 168, 5), Tree(42, 136, 7)  # TurboSHAKE128, and TurboSHAKE256 cut to 42 bytes


class Shape:
    def __init__(self, coins, e, r0, t, a, messages, arities, tree=NARROW, calls=288, circuit=KECCAK):
        self.rho, self.lanes, outputs, self.classes = circuit
        self.coins, self.e, self.r0, self.t, self.a = coins, e, r0, t, a
        self.messages, self.arities, self.tree = messages, arities, tree
        self.g = ceil(calls / S)
        self.k0 = self.rho * self.g
        self.k = e * self.k0
        self.n = t * min(prod(arities), (2**S - 1) // t)
        self.m1 = self.lanes // GROUPS
        self.words = self.classes * self.g
        self.virtual = self.lanes + ceil(outputs / self.rho) + self.words + self.m1 + 1
        self.tailed = ceil(self.virtual / e)
        self.rows = self.tailed + ceil(4 * C / e) + len(excesses(e, self.rho)) + len(messages)

    def valid(self):
        """The conditions of Theorem 33 and of the lemma on sharper round errors, and room for the tails."""
        kappa = self.k + 2 * self.r0 - 1
        return (
            gcd(self.e, 2**S - 1) == 1
            and self.k0 >= max(F, WORD) + self.t
            and self.g > C
            and self.e * self.rho > self.t
            and self.words >= self.tailed
            and self.a > self.k + 3 * self.r0
            and self.a >= self.r0 + self.k + max(self.messages)
            and self.a <= self.n
            and (self.coins == 4 or self.a**2 > self.n * kappa)
        )

    def pin_error(self):
        k, r0 = self.k, self.r0
        return (
            (r0 + 1) * (PIN_BITS - log2(self.rows))
            - log_binomial(self.n, k + 2 * r0 + 1)
            + log_binomial(self.a - r0 - 1, k + r0)
        )

    def list_size(self):
        kappa = self.k + 2 * self.r0 - 1
        return self.n * (self.a - kappa) / (self.a**2 - self.n * kappa)

    def errors(self):
        """Round errors in bits, before grinding. V is bounded by all strands of all rows."""
        equations = self.words * S
        constant = max(self.lanes + self.m1 + 2 + self.k0, self.classes + 2 * self.k0) + equations
        batch = F - log2((self.rho + S) * self.r0 + max(self.e * self.rows, constant))
        point = F - log2(2 * self.k0 + 2 * (2 * S * GROUPS + 1) * self.r0)
        last = -self.t * log2((self.a - 1) / self.n)
        if self.coins == 4:
            return [self.pin_error(), batch, point, last]
        return [log_sum(self.pin_error(), batch - log2(self.list_size())), point, last]

    def grinding(self):
        return [max(0, ceil(128 - x)) for x in self.errors()]

    def message_bytes(self):
        """The pin, S without its constant term, and the messages of the families."""
        return [
            PIN_BITS // 8 * (self.k + self.r0),
            F // 8 * 2 * self.k0,
            S // 8 * sum(self.k + x for x in self.messages),
        ]

    def leaf_bytes(self):
        return SALT + S // 8 * self.rows + PIN_BITS // 8

    def upload(self):
        # The checks at a column fix its entries of U_0 and of the rows R, which are not sent.
        column = SALT + S // 8 * (self.rows - len(self.messages))
        path = self.tree.node * sum(x - 1 for x in self.arities)
        return self.t * (column + path) + sum(self.message_bytes()) + 32 + self.coins * NONCE + 64

    def absorb_calls(self):
        # With three challenges the pin and S are one message. Each round adds one link to the chain of digests.
        pin, s, families = self.message_bytes()
        sent = [pin, s, families] if self.coins == 4 else [pin + s, families]
        h = self.tree.calls
        return (
            self.t * (h(self.leaf_bytes()) + self.tree.levels)
            + h(self.tree.node * self.t)
            + sum(map(h, sent))
            + self.coins
        )

    def show(self, name):
        assert self.valid()
        print(name)
        print(
            '  e %d, r0 %d, t %d, A* %d, points %d, rows %d, messages %d (excess degrees %s), arities %s'
            % (self.e, self.r0, self.t, self.a, self.n, self.rows, len(self.messages), self.messages, self.arities)
        )
        print(
            '  round errors in bits %s, grinding %s' % (['%.1f' % x for x in self.errors()], self.grinding())
            + (', list size %.1f' % self.list_size() if self.coins == 3 else '')
        )
        print('  upload %.1f kB, hash calls to absorb %d' % (self.upload() / 1000, self.absorb_calls()))


def best_for(coins, e, t, messages, arities, **kw):
    """The largest A* that the last round allows, then the least r0 that the first round allows."""
    probe = Shape(coins, e, 1, t, 2, messages, arities, **kw)
    a = int(probe.n * 2 ** (-(128 - MOST_GRINDING) / t)) + 1
    lo, hi = 1, min((a - probe.k - 1) // 3, a - probe.k - max(messages))
    make = lambda r0: Shape(coins, e, r0, t, a, messages, arities, **kw)
    if hi < 1 or a > probe.n or make(hi).pin_error() < 128:
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if make(mid).pin_error() >= 128 else (mid + 1, hi)
    s = make(lo)
    return s if s.valid() and max(s.grinding()) <= MOST_GRINDING else None


def search(coins, tree=NARROW, calls=288, circuit=KECCAK):
    """The shape of least upload that reaches 2^-128 in every round with at most 20 bits of grinding."""
    best = None
    for e in 2, 4, 7, 8, 11, 13, 14, 16:
        for messages in merges(e, circuit.rho).values():
            for t in range(8, 100):
                room = (2**S - 1) // t
                # Trees that fill the points, and the best ones that leave some unused.
                fits = [a for a in tree.shapes if prod(a) >= room][:1]
                fits += [a for a in tree.shapes if 0.8 * room <= prod(a) < room]
                for arities in fits:
                    s = best_for(coins, e, t, messages, arities, tree=tree, calls=calls, circuit=circuit)
                    if s and (best is None or s.upload() < best.upload()):
                        best = s
    return best


def work_multi(sigma, k):
    """log2 W_k, from Assumption (multicollision level)."""
    return min(254, log2(k / (2 * E)) + (sigma * (k - 1) - 2) / k)


def guaranteed(errors, grinding, points, sigma, k, work, extra=lambda x: 0, work_k=None):
    """The bits of Theorem 41's bound for one role, at Q = T = 2^x. Here work is log2 of the work factor for
    collisions among what the extractor pastes together, and T has a factor for asking the rounds in order."""
    K, M, rounds = k - 1, 4 * (points + 1), len(errors)
    work_k = work_k or work_multi(sigma, k)

    def bound(x):
        Q, T = 2.0**x, rounds * 2.0**x
        Qp = Q * sum(2.0**-b for b in grinding)
        lucky = 2 * K * Q * sum(2.0 ** (-a - b) for a, b in zip(errors, grinding))
        return (
            lucky
            + T * (1 + K * Qp) / 2**work_k
            + T * (1 + (M + 1) * K * Qp) / 2**work
            + T * T / 2 ** (sigma + 1)
            + T * T / 2**257
            + extra(x)
        )

    lo, hi = 1.0, 128.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(mid) <= 0.5 else (lo, mid)
    return lo


def history(s, on_chain, node_work, grinding=None):
    """The best k from 3 to 63 for digests that share the given bytes on chain."""
    sigma, b = 8 * (on_chain // s.coins), grinding or s.grinding()
    bits, k = max((guaranteed(s.errors(), b, s.n, sigma, k, node_work), k) for k in range(3, 64))
    return sigma, k, bits


THREE = Shape(3, 8, 107, 44, 11845, merges(8, 12)[1], (4, 4, 4, 5, 5))
FOUR = Shape(4, 7, 178, 26, 3538, merges(7, 12)[3], (4, 5, 5, 5, 5))
THREE_WIDE = Shape(3, 8, 107, 44, 11845, merges(8, 12)[1], (3,) * 7, tree=WIDE)

if __name__ == '__main__':
    print('A spend of 288 calls of 12 rounds')
    THREE.show('three challenges, the parameters of the table')
    FOUR.show('four challenges, the parameters of the table')
    THREE_WIDE.show('three challenges, 42-byte nodes')
    search(3).show('three challenges, least upload')
    search(4).show('four challenges, least upload')

    print('Bits guaranteed at Q = T: digest bits, best k, bits')
    # Collisions cost 2^126.5 for TurboSHAKE128 with 32-byte outputs, and 2^167 for 42 bytes of TurboSHAKE256.
    for name, s, size, work in (
        ('three challenges', THREE, 48, 126.5),
        ('three challenges', THREE, 51, 126.5),
        ('three challenges', THREE, 64, 126.5),
        ('three challenges, 42-byte nodes', THREE_WIDE, 64, 167),
        ('four challenges', FOUR, 64, 126.5),
    ):
        print('  %s, %d bytes on chain: %d, %d, %.1f' % (name, size, *history(s, size, work)))
    more = [max(b, 8) for b in FOUR.grinding()]
    print(
        '  four challenges, 64 bytes, 8 bits of grinding in the first round: %d, %d, %.1f'
        % history(FOUR, 64, 126.5, more)
    )
    print('  counting 256-bit hashes in the statement, at work factor 2^127:')
    both = lambda w: -log2(2.0**-w + 2.0**-127)
    for name, s, size, work in (
        ('three challenges', THREE, 48, 126.5),
        ('three challenges, 42-byte nodes', THREE_WIDE, 64, 167),
        ('four challenges', FOUR, 64, 126.5),
    ):
        print('    %s, %d bytes: %d, %d, %.1f' % (name, size, *history(s, size, both(work))))
    print('log2 W_k at 256 bits: k = 12: %.1f, k = 16: %.1f' % (work_multi(256, 12), work_multi(256, 16)))

    print('Other statements, least upload')
    for coins in 3, 4:
        search(coins, calls=640, circuit=BLAKE3).show('640 BLAKE3 calls, %d challenges' % coins)
    print('Upload in kB against the row proof: calls, four challenges, row proof at last errors 2^-100 and 2^-108')
    for calls in 64, 224, 288, 512, 1024:
        ours = search(4, calls=calls)
        print(
            '  %d, %s, %.1f, %.1f'
            % (
                calls,
                '%.1f' % (ours.upload() / 1000) if ours else 'no shape with k0 >= f + t',
                *(row_proof.smallest(calls, last=x).upload / 1000 for x in (100, 108)),
            )
        )
