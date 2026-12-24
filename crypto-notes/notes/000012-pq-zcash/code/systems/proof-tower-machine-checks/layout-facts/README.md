# Facts about the layout of hash calls

`python3 layout_facts.py IMAGE` reads a circuit file and checks what limits 3 and 4 of Section 5 of [the page](../../../../notes/systems/proof-tower-machine-checks.md) leave to a script. It needs numpy, and `layout_facts.out` is its output on the main circuit file.

- In the verifiers of V and S, the constraints force the padding byte, the zero capacity, and the kind and number of every Keccak-f call. A column has 11 or 10 blocks.
- In the block proof's program, the BLAKE3 calls of the batch's verifier have length 64, flags 27 and one of 14 counters. A column has 8 or 4 blocks.
- The odd items have no anchor and no index.
- The verifiers of V and S start from their formats' digests, recomputed with Python's SHAKE128.

A bit counts as forced if it follows by substituting known bits into constraints that are XORs of lanes, or that set a linear view of a lane to a constant. Each check is then run on a copy with a planted fault, which it refuses. `circuit_file.py` reads the byte formats.
