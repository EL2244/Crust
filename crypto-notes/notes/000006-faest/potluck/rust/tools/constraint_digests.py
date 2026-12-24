#!/usr/bin/env python3
"""Print the digests that crates/tf-circuit/tests/constraints.rs expects.

Each is 16 bytes of SHAKE128 of y, the witness and the coefficients of all
constraints, for inputs read from SHAKE128 of the empty string.
"""

import hashlib

import faest

for name in ("EM-128f", "128f"):
    p = faest.PARAMETER_SETS[name]
    coins = hashlib.shake_128().digest(32 + 16 * p.witness_bits)
    k, x, v = bytes([coins[0] & 0xfe]) + coins[1:16], coins[16:32], faest.unpack(coins[32:])
    pk, witness = faest.public_key(p, k, x), faest.extend_witness(p, k, x)
    bits = [faest.SignerCommitment([faest.to_int(witness) >> i & 1, v_i]) for i, v_i in enumerate(v)]
    constraints = [z.lifted(faest.DEGREE) for z in faest.owf_constraints(p, pk, bits)]
    coefficients = [z[j] for j in range(faest.DEGREE) for z in constraints]
    print(name, hashlib.shake_128(pk[16:] + witness + faest.pack(coefficients)).hexdigest(16))
