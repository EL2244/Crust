#!/usr/bin/env python3
"""What disabling does to fees and to groups (Chapter 2), and the proposal's use of block space (Chapter 8).

Encodings are those of weights.py. Blocks are full, and hold nothing else.
"""

import sys
from itertools import count
from pathlib import Path

from weights import *

sys.path[:0] = [str(Path(__file__).parent / folder) for folder in ("sharing", "shrincs")]
from check import separate, sweep  # transactions with one shared stateless signature, or one each (Chapter 10)
from reference import load

RELAY_CAP = 400_000  # the heaviest transaction that nodes relay
PARENT_CAP = 40_000  # the same, if a child pays its fee under BIP 431
ECC, SMALL, LARGE = leaf(*P521), leaf(*STATEFUL), leaf(*STATELESS)
S = load()


def most(weight, cap):
    """The largest n whose weight is within the cap."""
    return next(n for n in count() if weight(n + 1) > cap)


def all_of(n, mode):
    """A transaction with one output, and one input that needs all of n keys."""
    return tx_weight([leaf(*mode, k=n, n=n)], 1)


def payment(witness_bytes):
    return tx_weight([witness_bytes] * 2, 2)


def blocks(weight, n):
    """Blocks per million outputs, if spending n of them takes this weight."""
    return weight / n * 1e6 / BLOCK


def check_sizes():
    """The formulas agree with serialized transactions and with real signatures."""
    for n in (1, 5, 20):
        for size in (548, 5777):
            assert separate(sweep(n), size) == tx_weight([leaf(48, size, extra=SALT)] * n, 1)
        assert separate(sweep(n, hybrid=True), 5777 + 132) == tx_weight([leaf(*hybrid(STATELESS, P521))] * n, 1)
    unbalanced = [(state, stateful(state + 1)) for state in (*range(9), 19, 63, 64, 69)]  # one key at each depth
    balanced = [(state, stateful(3)) for state in range(8)]
    for shape, depth, cases in (
        (S.FXMSS_SHAPE_UNBALANCED, 70, unbalanced),
        (S.FXMSS_SHAPE_BALANCED, 3, [*balanced, (None, STATELESS)]),
    ):
        sk, pk = S.shrincs_keygen(bytes(range(48)), bytes([shape, depth]))
        for state, sizes in cases:
            signature = S.shrincs_sign(bytes(32), b"", sk, state, None)
            assert S.shrincs_verify(bytes(32), signature, b"", pk)
            assert (len(pk), len(signature)) == sizes


def disabling():
    print("1. Disabling\n")
    print("Fee for one input at 1 satoshi per 4 WU")
    for name, w in (("P-521", ECC), ("stateful", SMALL), ("stateless", LARGE)):
        print(f"  {name:10}{vbytes(input_weight(w)):6} satoshis, {input_weight(w) / input_weight(ECC):4.1f} times")

    print("\nA leaf that needs every member's signature")
    for name, mode in (("stateful", STATEFUL), ("stateless", STATELESS)):
        relayed = most(lambda n: all_of(n, mode), RELAY_CAP)
        print(f"  {name:10}{all_of(4, mode) - all_of(3, mode):6} WU per member, relayed with at most {relayed}")
        print(f"{'':19}or with {most(lambda n: all_of(n, mode), PARENT_CAP)}, if a child pays the fee")
    print("  A block holds at most", most(lambda n: all_of(n, STATELESS), BLOCK), "stateless members")

    print("\nOne pre-signed transaction between two parties, with two outputs")
    joint = tx_weight([ECC], 2)
    print(f"  {'one joint P-521 key':24}{joint:6} WU")
    for name, mode in (("stateful", STATEFUL), ("stateless", STATELESS)):
        w = tx_weight([leaf(*mode, k=2, n=2)], 2)
        print(f"  {'two ' + name + ' keys':24}{w:6} WU, {w / joint:4.1f} times")


def moving_in():
    print(f"\n2. Moving in. The new output weighs {4 * TXOUT} WU. Blocks per million old outputs:\n")
    print(f"{'':24}{'one per transaction':>21}{'five':>7}")
    for name, usual, weight in (  # with the usual size of one such input, in units of 4 WU
        ("Taproot key path", 57.5, lambda n: tx_weight([witness(64)] * n, 1)),
        ("P2WPKH", 68, lambda n: tx_weight([witness(72, 33)] * n, 1)),
        ("P2SH-P2WPKH", 91, lambda n: tx_weight([witness(72, 33) + 4 * push(22)] * n, 1)),
        ("P2PK", 114, lambda n: 4 * (10 + n * (TXIN + push(72)) + TXOUT)),
        ("P2PKH", 148, lambda n: 4 * (10 + n * (TXIN + push(72) + push(33)) + TXOUT)),
        ("P2PKH, uncompressed key", 180, lambda n: 4 * (10 + n * (TXIN + push(72) + push(65)) + TXOUT)),
    ):
        assert weight(2) - weight(1) == 4 * usual
        print(f"{name:24}{blocks(weight(1), 1):21.0f}{blocks(weight(5), 5):7.0f}")


def payments():
    print("\n3. Payments with two inputs and two outputs\n")
    print(f"{'':40}{'WU':>7}{'per block':>11}{'of Taproot':>12}")
    rows = [("Taproot key path", payment(witness(64))), ("P-521", payment(ECC))]
    rows += [("P-521 + secp256k1", payment(leaf(*hybrid(P521, SECP256K1))))]
    for name, mode in (("Stateful SHRINCS", STATEFUL), ("Stateless SHRINCS", STATELESS)):
        rows += [(name, payment(leaf(*mode))), (name + " + P-521", payment(leaf(*hybrid(mode, P521))))]
        rows += [(name + " + P-521 + secp256k1", payment(leaf(*hybrid(mode, P521, SECP256K1))))]
    rows += [("Stateful, balanced tree of 2^20 keys", payment(leaf(*stateful(20))))]
    rows += [("One shared stateless signature, salted", sweep(2, outs=2).weight())]
    for name, w in rows:
        print(f"{name:40}{w:7}{BLOCK // w:11}{rows[0][1] / w:12.0%}")
    print("\nAmong SHRINCS payments, the stateless ones fill half the block if they are")
    for depth in (1, 20):
        size = stateful(depth)[1]
        print(f"  1 in {1 + payment(LARGE) / payment(leaf(48, size)):.1f}, and the others' signatures have {size} bytes")
    for name, w in (("P-521", ECC), ("stateless", LARGE)):
        print(f"A relayed transaction has at most {most(lambda n: tx_weight([w] * n, 1), RELAY_CAP)} {name} inputs")


def after_disabling():
    print("\n4. Each owner spends n outputs after disabling, through salted backup leaves\n")
    small, large = leaf(*STATEFUL, extra=SALT), leaf(*STATELESS, extra=SALT)
    salted = lambda depth: leaf(*stateful(depth), extra=SALT)
    ways = {
        "A stateless signature each": lambda n: tx_weight([large] * n, 1),
        "Merged beforehand through ECC leaves": lambda n: tx_weight([ECC] * n, 1) + tx_weight([large], 1),
        "One shared stateless signature": lambda n: sweep(n).weight(),
        "The smallest stateful signature each": lambda n: tx_weight([small] * n, 1),
        "One key's first n, unbalanced tree": lambda n: tx_weight([salted(d + 1) for d in range(n)], 1),
        "From a balanced tree of 2^20 keys": lambda n: tx_weight([salted(20)] * n, 1),
    }
    sizes = (1, 2, 5, 20)
    print(f"{'':38}{'WU':>8}{'blocks per million outputs':>32}{'WU per':>15}")
    print(f"{'':38}" + "".join(f"{f'n = {n}':>8}" for n in (5, *sizes)) + f"{'further input':>15}")
    for name, weight in ways.items():
        row = "".join(f"{blocks(weight(n), n):8.0f}" for n in sizes)
        print(f"{name:38}{weight(5):8}{row}{weight(3) - weight(2):15}")
    further = sweep(3, hybrid=True).weight() - sweep(2, hybrid=True).weight() + SALT  # the model's hybrids have none
    print(f"With a shared signature in SHRINCS + P-521, each further input weighs {further} WU, or {further - SALT} unsalted")
    for n in (2, 5):
        ratio = (n - 1) * input_weight(large) / tx_weight([ECC] * n, 1)
        assert round(ratio * tx_weight([ECC] * n, 1)) + tx_weight([large], 1) == tx_weight([large] * n, 1)
        print(f"Merging {n} beforehand pays at up to {ratio:.1f} times the later fee rate")

    # Faycal's totals for 161.7 million outputs at five per owner, delvingbitcoin.org/t/3338/196
    each, _, shared, smallest, *_ = (blocks(weight(5), 5) * 161.7 / 144 for weight in ways.values())
    assert round(each, -2) == 1700 and 400 < shared < 480 and round(smallest, -1) == 240


def discount():
    print("\n5. Stateless payments, if a byte of a SHRINCS signature weighs 1/d WU\n")
    signatures = 2 * STATELESS[1]
    rest = payment(LARGE) - signatures
    size = payment(LARGE) - 3 * (10 + 2 * TXIN + 2 * TXOUT)
    parity = signatures / (payment(ECC) - rest)
    print(f"{'d':>5}{'per block':>11}{'MB':>7}{'checking time':>15}")
    for d in (1, 2, 4, 8, parity):
        n = int(BLOCK / (rest + signatures / d))
        time = n * 2 * 2792 / 127 / 80_000  # with today's worst as 1, as in validation/budget.py
        print(f"{d:5.0f}{n:11}{n * size / 1e6:7.1f}{time:15.2f}" + ("   as many as with P-521" if d == parity else ""))
    data, whole = 60 * STATELESS[1], input_weight(leaf(*STATELESS, k=60, n=60))
    inputs = BLOCK / (whole - 0.75 * data) / 1e6  # in millions
    assert round(inputs * 1e6 * (whole - data + data / 4)) == BLOCK
    print(f"At d = 4, a block of inputs with 60 signatures each has {inputs * (whole - 3 * TXIN):.1f} MB,")
    chosen = S.SPHX_SIGNATURE_SIZE - S.SPHX_XMSS_SIGNATURE_SIZE  # bytes in each, as in shrincs/payload.py
    print(f"  {inputs * data:.1f} of signatures and {inputs * 60 * chosen:.1f} of chosen data.", end=" ")
    print(f"Its checking time is {inputs * 1e6 * 60 * 2792 / 127 / 80_000:.2f}")
    # SHA-256 compressions per signature byte, from the specification's section on verification
    print(f"\nPer byte, BIP 340 costs {1.98 / 0.483:.1f} times as much to verify as SHRINCS at its worst")


if __name__ == "__main__":
    check_sizes()
    disabling()
    moving_in()
    payments()
    after_disabling()
    discount()
