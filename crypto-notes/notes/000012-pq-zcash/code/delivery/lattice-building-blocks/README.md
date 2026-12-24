# Programs for the lattice building blocks

These go with [Lattice building blocks](../../../notes/delivery/lattice-building-blocks.md). The folder [`prototype/`](prototype/) holds the batch argument and the cryptographic cores, in C++. Each script runs with `python3`, and its output is stored beside it in a `.out` file.

- `sizes.py` prints the core-SVP block sizes of the lattice instances, using `../../shared/lattice_size.py`, and the byte counts of addresses, records and clues.
- `costs.py` computes the costs of Appendix B from the sizes in `prototype/bench.out`: bytes per cell, break-even rates, daily traffic with the clue, the servers' work, and the share of the hash power that exhausts the clue's padding.
- `figures.py` draws the page's two figures from `costs.py`: `python3 figures.py 1` prints the first, and 2 the second.
- `holders.py` gives the block size, the decoding noise and the byte counts of the holders' flow.
- `packing_demo.py` packs strangers' tickets in a small ring, checks both packing identities, and has each payee decode its seed from the shared element and its own finish.
- `sign_then_finish.py` computes the figures in the theorems on sign-then-finish: the sampler, the decoding noise, and the classical and quantum bounds. It needs numpy.
- `bounds.py` evaluates the error terms of Lemma (weights), Theorem (batch argument) and Assumption (noise) for finish-then-sign and the clue, and the numbers of queries at which the delivery bounds of these and of the holders' flow reach 1. It needs numpy, and takes about ten seconds.
- `batch_thresholds.py` finds the batch sizes from which the bound of Theorem (planted rows) takes effect.
- `signature_sizes.py` estimates the circuit depths and sizes of the tree and ladder signatures in Appendix B.
- `signature_demo.py` runs the tree and the ladder at toy size. It checks that keys open at every tag and that openings add, and runs the attacks on unregistered keys, signed weights and two tags side by side. It needs numpy.
