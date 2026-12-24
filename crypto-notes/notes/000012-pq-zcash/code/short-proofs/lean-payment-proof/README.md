# A proof of a lean payment: code

This folder holds the provers, verifiers and scripts behind [the proof of a lean payment](../../../notes/short-proofs/lean-payment-proof.md).

| Path | What it holds |
|-|-|
| `lib/` | The fields, keyed BLAKE3 and the transcript, the commitment and its opening with tests of its checks, and the front for Keccak. That front has the page's *dense* form and the *structured* form of [the faster verifier](../../../notes/systems/unmerged-ledger-stages.md), which [the unmerged ledger's code](../../systems/unmerged-ledger/) uses. |
| `shake/` | The payment and the device's relation on SHAKE128, with tests (output in `shake.out`) |
| `aes/` | Circuits for AES and Grøstl's permutations, the front with one sumcheck, the payments with Ω nodes and cipher nodes, and the device's relation, with tests (output in `aes.out`) |
| `shapes.py` | The round errors of a shape of the opening, by Theorem 1G and Lemma 6 of [the projected-quotient test](../../../notes/short-proofs/projected-quotient-testing.md), its bytes, and a search for the shortest shape |
| `figures.py` | The errors and bytes of each measured proof, the steps of Section 5, and the bounds of Proposition (knowledge) and Lemma (nodes) (output in `figures.out`) |

Running `sh run.sh` compiles both programs into `bin/`, executes the tests and produces the three output files, which takes roughly three minutes. `sh run.sh time` prints median timings over 41 proofs; `times.out` holds the medians of three such runs. The programs require clang and a CPU supporting AVX-512, GFNI, AES-NI and VPCLMULQDQ, and the scripts depend on numpy. The provers' keys are public test keys (`test key` in each `main.cpp`) and the test data come from fixed seeds, so every run reproduces the outputs exactly and the test proofs hide nothing. The code looks up tables at indices taken from witness data, and it does not run in constant time.

The tests use a cheating prover that omits its own witness check. `false equations` gives the number of equations, meets and S-boxes that its witness violates, and `accepted` records the verifier's verdict, which includes the range check on the public amounts but not the ledger's checks on nullifiers. Some tests rewrite the oracle's answer in a round with a nonce, so that the verifier meets challenges that it must refuse. For cipher nodes, the test closes an entire chunk and a group per input, and derives their salts in two passes. Without a table, only the first $2^{10}$ chunks of the group are real, and the nodes beside them are random. The remaining rows of the table are random, as are the siblings in the other trees. When there is no table, the test payment spends a single note together with a dummy.
