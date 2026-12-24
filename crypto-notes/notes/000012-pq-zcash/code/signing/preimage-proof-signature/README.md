# Bounds for the preimage-proof signature

These scripts evaluate the formulas of [the quantum bound for the preimage-proof signature](../../../notes/signing/preimage-proof-signature.md). They need only Python 3.

`python3 bounds.py` prints `bounds.out`: the bits and constant terms of Theorem A and Proposition B, the inverter's cost, and the figures that follow Lemma O.

`python3 sets.py` prints `sets.out`: for each parameter set the round errors, positions, bytes and hash calls, then the cost of forging with collisions, and the estimates behind the inverter's budget.

`python3 profiles.py` prints `profiles.out`: the figures of Sections 4 and 5. These are the terms of Theorem A one at a time, the other parameter sets, the comparison with the hypertree, Proposition D and Corollary C.
