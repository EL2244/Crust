# The link

The link of [the page](../../../../notes/keys/either-order-signing.md), for both schemes: [the wallet proof](../../../shared/wallet-proof/) on a circuit of about 140 hash calls, with the lane of Appendix E. Keys come from [shifted-keys](../../../shared/shifted-keys/).

    bash run.sh                  # files.out, tests.out, rounds.out, times.out; a few minutes
    bash check.sh MATHLIB OUT    # check.out, with Lean

| Files | Contents |
|-|-|
| `lane.h`, `ring.h`, `lane_build.cpp` | The five stages and the cap as lane rows and nodes; the tests (N1)–(N3) |
| `lane_witness.cpp`, `relation.h` | The witness |
| `lane_prover.*`, `lane_verifier.h` | The lane's 68 steps, and its weights on the committed bits |
| `schedule.h`, `prover*.h`, `verifier.h` | Shared steps, and the return to the wallet proof at layer 0 |
| `link_file.h`, `circuit/` | The circuit file, its hash part as text from Lean's relation, and the Lean tests |
| `emit.cpp` | The verifier as the program of a batch slot, with the chains that give the digests of the keys |
| `shapes.py` | Rounds, errors, sizes and the search for shapes |

**Layout.** Lane block $d$ is named by a key, a polynomial and four bits of a coefficient's index, and has 41 words. Bits whose exponents agree up to sign in several lane rows of a stage lie in nodes that those rows share, which leaves 97 nodes, or 122 with the cap. A row of the committed table has 42 words. It holds a lane block, or the first or second part of a hash block, and a radix round (3,2) folds this digit after layer 0. The wallet proof's public weights keep the product of the factors $\epsilon(y)$.

**Many messages.** The cap takes three lane rows for each part, joined by two partial sums of 20 and 21 bits. The hash part is the same relation with a key row of 104 words. A bound link and a free one differ only in the word that they are given as the sighash.

**Tests.** Each false witness is proved by a prover that does not test it, refused by the verifier and by the program, and accepted once the check that should refuse it is removed. `check.sh` runs `checkW` and `laneOk`, the tests that Lean's `ord_lane` assumes, on the one-message file, and their counterparts on the other. They cover the hash part and the description of the lane. The nodes, the prover and the verifier are covered by the tests alone.

The portable build uses AVX2 and PCLMULQDQ.
