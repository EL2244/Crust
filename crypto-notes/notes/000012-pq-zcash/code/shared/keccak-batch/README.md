# A wallet proof and the layers of a batch prover for Keccak

This folder holds the wallet's proof and the Keccak layers for [batching across provers](../../../notes/recursion/cross-prover-batching.md). A wallet makes a *state proof*, which commits to every round's state in its Keccak calls. An aggregator proves the Keccak calls of many verifiers with [a batch prover](../../../notes/short-proofs/batch-keccak-prover.md) that commits only to their inputs, and works back from the outputs one round, or *layer*, at a time.

| File | What it holds |
|-|-|
| `params.h`, `transcript.c` | Parameters and interfaces, and Fiat–Shamir on BLAKE3. Keccak has TurboSHAKE's 12 rounds by default |
| `statement.c` | Part of a spend, in 43 Keccak calls, and a witness generator |
| `leaf.c`, `wallets.c` | The state proof's prover and reference verifier, and a program that writes many proofs to a file. With `-DMR=1` the challenges come from the proof's hash, and there is no stub |
| `layers.c`, `layer_kernels.h` | The layers' prover and verifier. They reduce the calls to claims about their inputs, which the caller must then check against its own commitment. By default they send their long messages, the vectors of 1,600 field elements and the coefficients of polynomials. `-DHIDDEN` leaves these unsent, for the outer proof of [the short batch proof](../../../notes/short-proofs/short-batch-proof.md) to prove. `-DSBP` applies the rules of [the short block proof](../../../notes/short-proofs/short-block-proof.md) for challenges and grinding. `-DNODE` builds the prover alone and hands the last vectors to the caller, as [the flat wallet proof's batch prover](../../short-proofs/flat-wallet-proof/batch/) needs |
| `layers_test.c` | Timings, and tests with flipped bits, faults and cheating provers |

Build scripts in other folders, such as [this one](../../recursion/cross-prover-batching/build.sh), compile these files with [`../binary-kernels`](../binary-kernels/). They need AVX-512 with VBMI, GFNI and VPCLMULQDQ, and are not constant-time.
