# The wrapping layer: Wrap and Compress

This is the wrapping layer of Appendix C of [the page on short proofs](../../../../notes/short-proofs/short-hash-proofs.md), with the sizes and times of its Appendix F. It proves that a *program*, a list of Keccak calls and operations in GF(2^128), accepts a record. The programs here are the verifiers of [wallet proofs](../../../shared/wallet-proof) and of the layer itself.

| File | What it does |
|-|-|
| `machine.h`, `loader.h` | run a program; find forced bits, the verifier's own calls, copies, hints and stages (Lemma C4) |
| `layers.h`, `front.cpp` | the six layers and the front end (Theorem C2), its paired rounds, and the unit option |
| `sponge.h`, `table.cpp`, `wrap.cpp` | Wrap and the inner wrap (Theorems C3 and C7): oracle, commitment, prover and verifier |
| `builder.h`, `emit.cpp` | the verifier of Wrap or of an inner wrap, written as a program |
| `compress.cpp` | Compress: the front end under the last layer of [the terminals](../../recursive-backend-block-proof/terminal) |
| `programs.cpp` | chooses exports for a wallet proof's verifier, and prints sizes |
| `test_*.cpp` | tests of the front end, the loader and the emitter |
| `shapes.py`, `shapes/` | searches parameters, and checks the errors of the test for every shape |

## Running

`build.sh` needs g++ 13 and AVX-512 with GFNI, VBMI2 and VPCLMULQDQ. `shapes.py` needs NumPy and SciPy. `payments.sh` also needs what [the ledger's proofs](../../../systems/tower-specification/proofs) need.

| Command | Output | Contents |
|-|-|-|
| `python3 shapes.py certify` | `shapes.out`, `certified.h` | bits of each round of the test, grinding included |
| `python3 aborts.py` | `aborts.out` | the probability that an honest prover of Wrap finds no nonce |
| `payments.sh` | | the tower's circuit files, and the wallet proofs of eight payments |
| `inputs.sh` | `inputs.out` | the test circuit of 1,532 calls, eight proofs of it, and the programs |
| `test.sh` | `test.out` | flipped bits, cheating provers, and programs that the loader refuses (5 minutes) |
| `run.sh` | `run.out` | sizes and times on one core (15 minutes) |
| `absorb.sh` | `absorb.out` | the batch prover's time when a slot checks a payment's proofs or their wrap, from the records that checking a wrap returns (13 GB of memory) |

Wrap, the inner wrap and the Wrap above it each have a slice (A.4 of the page), so a chain may fix one shape for each. The inner wrap's tags coincide with those of the terminals' program layer, the first that hashes with Keccak, so a chain that has both must change one set. As a program, Wrap's verifier accepts any 32-bit nonce, repeated positions and zero weights, which the verifier of bytes refuses. The bounds count independent draws, and cover both. In `run.out`, rows that start with `pair` cover the two wallet proofs of a payment, and the others the test circuit's. The shapes `wrap-448`, `wrap-480`, `wrap-528`, `compress-small` and `compress-staggered` are the five that [Lean](../../../../lean/short-proofs/flat-wallet-proof) certifies. The other shapes rest on `shapes.py`, which applies Theorem A1 to Wrap, Theorem 1 of [the page on terminals](../../../../notes/short-proofs/recursive-backend-block-proof.md) to Compress, and Theorem 5 of [the staggered test](../../../../notes/short-proofs/projected-quotient-staggered.md) to its staggered form.
