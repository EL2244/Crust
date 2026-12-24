#!/usr/bin/env python3
"""The weight of an input under each of the proposal's five key types (Chapter 1). Other scripts import this one.

The proposal leaves encodings open. We assume:
  - BIP 360's control block, with no internal key: 1 byte, plus 32 for each level of the tree;
  - by default, a two-leaf tree;
  - the leaf script <key> OP_CHECKSIG, or OP_CHECKSIGADD for multisig;
  - one type byte per key (Pieter Wuille, delvingbitcoin.org/t/3338/202), and no sighash-type byte;
  - a 66-byte key and a 132-byte signature for P-521, and BIP 340's 32 and 64 bytes for secp256k1;
  - hybrids that concatenate their parts;
  - no 520-byte limit on the items that a script handles;
  - today's weight rule (4 WU per non-witness byte, 1 WU per witness byte).
"""

BLOCK = 4_000_000
TXIN, TXOUT = 41, 43  # non-witness bytes; the output has a 32-byte program
SALT = 18  # <16 bytes> OP_DROP

# (key bytes, signature bytes); the stateful signature is the smallest one
P521, SECP256K1, STATEFUL, STATELESS = (66, 132), (32, 64), (48, 548), (48, 5777)


def stateful(depth):
    """Sizes for a one-time key at this depth in the stateful tree: its index and its path grow."""
    return 48, 531 + -(-min(depth, 64) // 8) + 16 * depth


def hybrid(*parts):
    return tuple(map(sum, zip(*parts)))


def varint(n):
    return 1 if n < 253 else 3 if n < 65536 else 5


def push(n):
    return n + (1 if n < 76 else 2)


def witness(*items):
    return varint(len(items)) + sum(varint(i) + i for i in items)


def leaf(key, signature, k=1, n=1, depth=1, extra=0):
    """Witness bytes of a k-of-n leaf, with extra bytes of script, at the given depth in the tree."""
    threshold = 0 if n == 1 else 2 if k <= 16 else 3 if k < 128 else 4  # <k> OP_NUMEQUAL
    script = n * (push(1 + key) + 1) + threshold + extra
    return witness(*[signature] * k, *[0] * (n - k), script, 1 + 32 * depth)


def input_weight(witness_bytes):
    return 4 * TXIN + witness_bytes


def tx_weight(witnesses, outputs):
    """A transaction with one input for each of the given witness sizes."""
    fixed = 4 * (8 + varint(len(witnesses)) + varint(outputs) + outputs * TXOUT) + 2
    return fixed + sum(map(input_weight, witnesses))


def vbytes(weight):
    return -(-weight // 4)


assert (varint(252), varint(253), push(75), push(76)) == (1, 3, 76, 78)  # where the length prefixes grow
assert vbytes(tx_weight([witness(64)], 1)) == 111
assert [witness(64, push(32) + 1, 1 + 32 * m) - 32 * m for m in (0, 7, 8)] == [103, 103, 105]  # BIP 360
assert stateful(1) == STATEFUL and stateful(255)[1] == 4619  # the SHRINCS specification's range
assert vbytes(tx_weight([leaf(*STATELESS)] * 20, 1)) == 30_209  # Faycal's figure, delvingbitcoin.org/t/3338/196
assert [vbytes(tx_weight([leaf(*mode)], 1)) for mode in (STATEFUL, STATELESS)] == [254, 1562]  # the same post
assert 1 + hybrid(STATEFUL, P521, SECP256K1)[0] == 147  # 21Fruits's figure, delvingbitcoin.org/t/3338/182

if __name__ == "__main__":
    print(f"{'Input weight (WU)':44}{'one key':>8}{'2-of-3':>8}")
    print(f"{'Taproot key path':44}{input_weight(witness(64)):8}")
    rows = [("P-521", P521), ("P-521 + secp256k1", hybrid(P521, SECP256K1))]
    for name, mode in (("Stateful SHRINCS", STATEFUL), ("Stateless SHRINCS", STATELESS)):
        rows += [(name, mode), (name + " + P-521", hybrid(mode, P521))]
        rows += [(name + " + P-521 + secp256k1", hybrid(mode, P521, SECP256K1))]
    for name, sizes in rows:
        print(f"{name:44}{input_weight(leaf(*sizes)):8}{input_weight(leaf(*sizes, k=2, n=3)):8}")

    print("\nAn unused second leaf adds", leaf(*P521) - leaf(*P521, depth=0), "WU")
    print("The stateful rows are for a one-time key at depth 1. Deeper keys, for SHRINCS alone:")
    for depth in (2, 5, 20, 255):
        print(f"  depth {depth:3}: {stateful(depth)[1]:5} bytes, {input_weight(leaf(*stateful(depth))):5} WU")

    print("\n2-of-3 on P-521, and also one SHRINCS key (WU)")
    ec_script = 3 * (push(1 + P521[0]) + 1) + 2
    for name, (key, signature) in (("stateful", STATEFUL), ("stateless", STATELESS)):
        mixed = witness(signature, P521[1], P521[1], 0, push(1 + key) + 1 + ec_script, 33)
        shared = leaf(*hybrid((key, signature), P521), k=2, n=3)
        padded = leaf(*hybrid(STATEFUL, P521), k=2, n=3, extra=push(1 + key) + 1) + varint(signature) + signature
        print(f"  {name}")
        print(f"    {'if a leaf could mix the key types':62}{input_weight(mixed):6}")
        print(f"    {'three hybrids that share the SHRINCS key':62}{input_weight(shared):6}")
        print(f"    {'the SHRINCS key, and three hybrids with a published one':62}{input_weight(padded):6}")
