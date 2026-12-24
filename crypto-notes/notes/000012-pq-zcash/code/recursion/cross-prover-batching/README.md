# The wallet proofs, their aggregators and the parameters

These are the prototypes of the two wallet proofs and the batch proof from [Batching hash-based proofs from many wallets in about a millisecond each](../../../notes/recursion/cross-prover-batching.md), with the scripts that compute their parameters. The state proof's programs are in this folder, and the row proof's in [`row/`](row/). In the state proof's sources a *leaf* is a wallet proof, the *node* is the aggregator, a *client* is a wallet, a *coin* is a challenge and a *row* is a constraint.

## Running it

The C programs need AVX-512 with VBMI, GFNI and VPCLMULQDQ. The statement, wallet, Keccak layers and transcript are in [`shared/keccak-batch`](../../shared/keccak-batch/), and the field arithmetic is in [`shared/binary-kernels`](../../shared/binary-kernels/).

    sh build.sh bin -DGAPN
    bin/wallets 1024 1 wires      # write and check 1,024 wallet proofs
    bin/node p 10 wires 3 out     # admit and aggregate 2^10 of them
    bin/node v 10 out             # validate the batch

The last two commands print sizes and times. The default is 12-round Keccak, the permutation of TurboSHAKE, and `build.sh` lists the flags for 24 rounds. The flag `-DGAPN` selects the full grinding of Section G; without it, grinding in the folding rounds is capped at 13 bits.

## Files

| File | What it does |
|-|-|
| `node.c` | Admission, the batch prover and the validator |
| `pcs.c`, `pcs_test.c` | The commitment to the inputs of the calls, for both batch proofs, and its test |
| `statement_test.c` | Compares the constraints of the 43-call spend statement with a direct checker |
| `leaf_flip.c` | Flips bits in wallet proofs |
| `leaf_zk.c` | Solves for the randomness with which a real prover produces a given simulated view, as in Theorem C2 |
| `tests.sh` | Runs these tests, and those of the layers and the aggregator, at 12 rounds |
| `timings.sh` | Builds and times all the prototypes on one core, in about 15 minutes |
| `bits.py` | Computes round errors and bits for both wallet proofs, and the errors of the batch proof's opening |
| `shapes.py` | Computes grinding and calls for other shapes of the state proof |
| `row_sizes.py` | Counts the row proof's upload and calls, for the path statement and for larger ones, and scales the aggregator's time from `timings.out` |
| `limits.py` | Computes the quantum ceilings, the bits under honest load, the bits of Theorem F2, the cost of round error $2^{-128}$ for the row proof, and the bias of the batch proof's columns |
| `toy.py` | Tests completeness and hiding in a toy state proof, with the rule that keeps pads out of the constraints, (P) in Section C, kept and broken |

The Python scripts take no arguments, and the shell scripts need none, as in `sh tests.sh`. Their output, and that of `tests.sh` and `timings.sh`, is in the `.out` file of the same name. For the state proof, the time of the direct check is the sum of the stages `read` to `adm` in `timings.out`.

The tests include controls, in which checks are switched off so that a cheat should pass. In the last block of `tests.out`, a bad wallet proof is forced into a batch, and `[a b: c d]` means that the checks in the mask `a` are off, the aggregator cheats in mode `b`, admission rejects `c` proofs, and the validator returns `d`. It returns 1 to accept, and never does so when `a` is 0.

## Limits

A batch has 32 to 4,096 proofs, a power of two, and its proof's size varies by a few kB with the challenges. The state proof's wallet takes randomness with no seed key or prover tag, and nothing runs in constant time. Section H of the page lists the departures from the specification.

The spend statement has a simulation trapdoor, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a preimage of a public 256-bit target also satisfies it. The target is a field of the statement, which validators must fix to a public constant, so that nobody holds a preimage; whoever found one could forge proofs. The prototype's validator takes statements as given, and the tests choose their own target. The fee cap, another field of the statement, bounds an input, and must be set to 0.
