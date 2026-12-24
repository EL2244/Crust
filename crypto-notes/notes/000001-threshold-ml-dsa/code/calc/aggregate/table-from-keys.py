#!/usr/bin/env python3
"""The hashing of a verifier whose table follows the key list, beside that of a plain list checked from key bytes.

Run: python3 table-from-keys.py
It serves ideas/aggregate/unregistered-keys.md and security/precomputation.md. A
position takes one ring pair, drawn as in specs/two-layer-variants.md. It serves one key, or up to four keys with four inner
proofs. The script needs the standard library alone.
"""
PAIR_STREAM, SHA512_OUT = 51600, 64  # bytes that a pair reads, and bytes that one compression gives
RING, PRIMES, WORD = 4096, 2, 3  # degree, primes, and bytes of a value modulo one prime
K, L, RATE128, RATE256, PK = 6, 5, 168, 136, 1952


def blocks(n, size):
    return -(-n // size)


pair_calls = blocks(PAIR_STREAM, SHA512_OUT)
entry_calls = blocks(256 * 3, RATE128)  # the least count for one entry of A
key_calls = K * L * entry_calls + PK // RATE256 + 1  # ExpandA and tr
print(f"one position: {PAIR_STREAM} bytes of hash output in {pair_calls} compressions of SHA-512")
print(f"one key of a list: {K * L * entry_calls * RATE128} bytes of hash output, and {key_calls} permutations of Keccak with tr")
held = 2 * RING * PRIMES * WORD
for n in (171, 683):
    print(f"{n} positions: {n * PAIR_STREAM / 1e6:.1f} MB in {n * pair_calls} compressions, and {n * held / 1e6:.1f} MB to hold at three bytes a value")
for n in (683,):
    print(f"{n} keys of a list: {n * K * L * entry_calls * RATE128 / 1e6:.1f} MB in {n * key_calls} permutations,",
          f"and {n * (K * (L + 1) * 1024 + 64) / 1e6:.1f} MB to hold expanded at four bytes a value")
for keys, positions in ((683, 683), (683, 171)):
    print(f"table of {positions} positions over list of {keys} keys: {positions * PAIR_STREAM / (keys * K * L * entry_calls * RATE128):.2f} times the output,",
          f"{positions * pair_calls / (keys * key_calls):.2f} times the calls")
