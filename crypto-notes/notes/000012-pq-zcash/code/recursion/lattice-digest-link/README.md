# An extractable lattice digest, and the rounds that check it

These scripts go with [Checking an extractable lattice digest inside a binary-field proof](../../../notes/recursion/lattice-digest-link.md). Run each with `python3`; the outputs are `digest.out` and `link.out`.

- `digest.py` runs the decoder of Lemma X′ on single coefficients, with errors at and just above the lemma's bound. It then evaluates the rate, the conditions of Lemma Hide, the noise, the bits that guessing a path costs, and the block sizes of the LWE instance and of SIS for the short digest, using `../../shared/lattice_size.py`.
- `link.py` runs rounds X0 to X5 at the true fields on a table of 1,024 cells, which holds a digest over a ring of degree 4, two claims (TE) and four constraints (Q). It leaves out the masks and the forests that join in X4, and checks the last claim directly. It runs an honest prover, and then planted faults. For five of them it names, for each of three provers, the check that refuses it: one who keeps the fault and sends true values, one who changes the value ka that X3 receives (the part of the weights that reads the keys) so that its check passes, and one who changes an integer sum and then a value in each layer. It also drops two safeguards in turn, the batching of copies and the shift of the sums by 1. It takes under a minute.

The sizes and times of Section 5 come from [the cost model](../local-merge-verifier).
