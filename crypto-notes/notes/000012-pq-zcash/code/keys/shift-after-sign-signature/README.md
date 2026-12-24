# Shift-after-sign: prototype and bounds

This is a C prototype of [the lattice signature that the host shifts after signing](../../../notes/keys/shift-after-sign-signature.md), at its parameter sets I, II and III, with the scripts behind that page's figures.

- `arith.h`, `scheme.h` and `signer.h` implement KeyGen, Rand, Tag, Sign, Shift and Verify, the two integer tests, and the encodings of key, reply and signature.
- `test.c` reports sizes, pass rates and trial counts, and confirms that modified inputs are rejected, as are inputs that break only the norm bound or one part of the relation. Among these parts are the range checks on r and t, which keep the arithmetic exact over the integers. It also mounts the three attacks of Section B against our signer, both with and without the hash inputs that stop them. When called with a second argument, it times the host and the verifier and reports medians over 100 actions.
- `bounds.py` evaluates the statistical terms of the theorems from the pass rates recorded in `test.out`, and the query counts at which the forgery bounds reach 1.
- [`device/`](device/) has the device's signer for a Cortex-M4, with samplers as precise as the bounds assume.
- `sizes.py` prints the core-SVP block sizes of the lattice instances, and the query count at which the Corollary's bound reaches 1.
- `costs.py` tallies the relation's hash calls, constraints and modular products.
- `search.py` models the byte counts, reruns under the same constraints the search that chose set II, with M of 8 and 4 as well as 16, and costs out the baseline of Section H.

`sh run.sh` produces the `.out` files in about a quarter of an hour. It depends on a C compiler, GMP, and Python 3 with numpy and scipy. The stored `time.out` was measured on one core of a Xeon Platinum 8488C. Parameters and padded lengths are hard-coded in the sources.

The prototype is for measuring sizes and completeness, and departs from the scheme that the theorems describe in these ways.

- The samplers' tables carry 53 bits, below the precision that the bounds assume. The acceptance tests are in floating point, and so is the construction of the tables for the entropy coder that packs replies and signatures. No part of the prototype is constant-time.
- It tests the relation directly on the witness.
- SHAKE256 with a role byte serves as every hash, and a fixed seed stands in for the random source.
- The digest of the shifted key reads its packed bytes, and Rand has no cap on its passes.
