#!/usr/bin/env python3
"""Sizes of Tachyon's proofs and payments, in bytes, as of 1 December 2026.

The proof sizes are quoted from Ragu's repository, and the payments are counted
field by field from Tachyon's wire format. The numbers in brackets refer to the README's sources.
Run without arguments to print the figures that the notes use."""

POINT, SCALAR, SIGNATURE, AMOUNT, COUNT = 32, 32, 64, 8, 1

# Proofs. A wallet sends a compressed proof. An aggregator verifies such proofs inside its own [1].
WALLET_PROOF = 6_180  # a wallet's compressed proof [2]
BLOCK_PROOF = 17_732  # an aggregator's compressed proof [2]
OPEN_WALLET_PROOF = 34_081_156  # a wallet's proof before compression [2]
OPEN_PROOF = 145_240_484  # an aggregator's proof before compression [2]
ENVELOPE = 28  # the header of a serialized proof [3]
RANK, POLYNOMIALS = 14, 277  # its polynomials have 2^14 coefficients, and there are 277 [4]

# A bundle's body, which stays on chain [5]. Each field is (name, bytes).
ACTION = (
    ("value commitment", POINT),
    ("randomized key", POINT),
    ("signature", SIGNATURE),
    ("two tachygrams", 2 * SCALAR),
)
BUNDLE = (
    ("state", 1),
    ("value balance", AMOUNT),
    ("number of actions", COUNT),  # [6]
    ("commitment to the largest fee", POINT),
    ("length of the memo", COUNT),
    ("binding signature", SIGNATURE),
    ("fee", AMOUNT),  # the fee [7]
    ("commitment of the fee note", SCALAR),
)
STAMP = 2 * POINT + 3 + ENVELOPE  # anchor, commitment to the tachygrams, number of txids [5]
TXID = 32  # a stamp lists the other transactions that it covers [5]
VALUES = 2**14 - 1  # tachygrams under one stamp [8]: 2 per action, 1 per bundle [7]

PER_ACTION = sum(size for _, size in ACTION)
SHAPES = (
    ("two inputs, three new notes", 4),
    ("two inputs, two new notes", 3),
    ("one input, two new notes", 2),
)  # the last new note is the fee note, which is no action


def body(actions):
    return sum(size for _, size in BUNDLE) + actions * PER_ACTION


def capacity(actions):
    """Payments that one stamp can cover."""
    return VALUES // (2 * actions + 1)


def alone(actions, memo=0):
    """A payment with its wallet's proof: what the wallet uploads, and what stays if it is never merged."""
    return body(actions) + memo + STAMP + WALLET_PROOF


def merged(actions):
    """What each further payment adds to a merged block."""
    return body(actions) + TXID


def block(n, actions, memo=0):
    """A block of n payments, merged under as few stamps as will hold them, or unmerged if that is shorter."""
    stamps = -(-n // capacity(actions))
    return min(n * alone(actions, memo), n * (merged(actions) + memo) + stamps * (STAMP + BLOCK_PROOF - TXID))


def draws_level(proof, payment, actions, memo=0):
    """The least n from which a block of proof + n * payment bytes is shorter than Tachyon's, up to one stamp."""
    n = capacity(actions)
    while n > 0 and proof + n * payment < block(n, actions, memo):
        n -= 1
    return n + 1 if n < capacity(actions) else None


if __name__ == "__main__":
    print("Proofs")
    print(f"  wallet's, compressed: {WALLET_PROOF:,}; uncompressed: {OPEN_WALLET_PROOF:,}")
    print(
        f"  aggregator's, compressed: {BLOCK_PROOF:,}; with its stamp {BLOCK_PROOF + STAMP:,},"
        f" or {(BLOCK_PROOF + STAMP) / 910:.0f} per payment at 910 per block"
    )
    dense = POLYNOMIALS * 2**RANK * SCALAR
    print(f"  aggregator's, uncompressed: {OPEN_PROOF:,}, of which {POLYNOMIALS} polynomials take {dense:,}")
    print(f"An action: {PER_ACTION}, of which key and signature {POINT + SIGNATURE}, tachygrams {2 * SCALAR}")
    print(f"One stamp: {VALUES:,} values, so one bundle of {(VALUES - 1) // 2:,} actions")
    loads = (1, 2, 3, 5, 10, 16, 75, 500, 910)
    print("Payments without a memo. Per payment in blocks of", *loads)
    for name, a in SHAPES:
        curve = a * (2 * POINT + SIGNATURE) + POINT + SIGNATURE
        print(
            f"  {name}: body {body(a)}, with txid {merged(a)}, with the wallet's proof {alone(a):,},"
            f" {capacity(a):,} under one stamp"
        )
        print(
            f"    curve data {curve}, keys and signatures of actions {a * (POINT + SIGNATURE)},"
            f" nullifiers and note commitments {(2 * a + 1) * SCALAR}"
        )
        print("   ", *(f"{block(n, a) / n:,.0f}" for n in loads))
    print("Merging shortens a block from", next(n for n in range(1, 9) if block(n, 3) < n * alone(3)), "payments")
    print(
        f"Proof and txids, in blocks of 16, 128, 910: ",
        *(f"{STAMP + BLOCK_PROOF + n * TXID:,}" for n in (16, 128, 910)),
    )
