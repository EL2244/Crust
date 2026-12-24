# The value proof and value seals of Appendix K

These programs build the option of [Appendix K](../../../../notes/systems/sealed-cell-design.md): the value proof P in 79 calls of Keccak, with its ports, ties and half of the bridge, and the seals K0 and L over many such proofs. They need AVX-512, GFNI, VPCLMULQDQ and SHA-NI, and are not constant-time.

    sh run.sh build DIR
    sh run.sh tests DIR      # about three minutes
    sh run.sh times DIR      # on one core, about five minutes and 9 GB

| File | What it holds |
|-|-|
| `value.h` | The values of K.3, the relation, and its layout in [the row proof](../../../recursion/oracle-free-merging/src/). The table of roots and $\omega$ enter the glue as coefficients |
| `values.cpp` | A generator of transactions, the prover and Check for one cell, and the attacks |
| `seal.c`, `long.c` | The two seals. Both use the front end without cuts of [the short block proof](../../../short-proofs/short-block-proof/prover/). K0 ends in that proof's keel and outer proof, and L in the opening of [the batch prover](../../../recursion/cross-prover-batching/) |
| `seal_shapes.py` | The shapes of K0, by the rules of the short block proof |
| `round_errors.py` | The round errors of P for this layout |
| `costs.py` | The cost of a block, from `times.out` |

`values.out` lists false witnesses. Each is refused by one named group of equations, one tie or one test outside the circuit. Where the witness comes from the generator it is also proved, and Check refuses the proof. Where the group can be deleted, the witness then passes. `bridge.out` proves Au, with [the wallet circuits](../wallet-proofs/), and then P on the same $\mathrm{rk}$ and $y$. `faults.out` plants faults in seals, records, bodies and the table of calls. `times.out` is for one core of an Intel Xeon Platinum 8375C. It gives the median and the mean for P, and a seal's proving time takes grinding at its mean and includes checking the bodies.

The oracle $G$ is SHA-256 for the challenges of P and BLAKE2b for $\omega$, gate salts and the name of the table. Policies, keys and salts are random, and Au's commitments use the matrix of the base design.
