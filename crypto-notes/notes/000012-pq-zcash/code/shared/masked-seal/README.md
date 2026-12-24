# The masked seal: prover and verifier

This is the prover and verifier for [the page on the seal](../../../notes/recursion/masked-wallet-aggregation.md) and [its supplement](../../../notes/recursion/masked-wallet-aggregation-layouts.md), for any circuit files in [the format](../../recursion/masked-wallet-aggregation/circuit/FILES.md) that the Lean development reads. [Another folder](../../recursion/masked-wallet-aggregation/prototype/) runs it on wallet proofs. It uses `../binary-kernels`, needs AVX-512 with VBMI2, GFNI and VPCLMULQDQ, and is not constant-time.

    gcc -O3 -march=native -fopenmp -fno-strict-aliasing -I../binary-kernels main.c -o seal

The head of `main.c` lists the commands, and `seal.h` the variant `-DWITH_LANE`, with one program a slot. With Clang 18, add `-fno-integrated-as`: its assembler encodes a GFNI instruction with a broadcast operand wrongly.

| File | What it holds |
|-|-|
| `seal.h`, `seal.c` | Types and interfaces; loading, proving in up to four attempts, and verifying |
| `hash.c`, `keys.c` | The hash $G$, trees and the transcript (Section S2); the prover's keys, masks and witness digest (Section 6) |
| `image.c`, `format.c` | The circuit files and the list, with the tests on loading: ranges, the schedule, pads and Lemma 3 |
| `longform.c` | The validator of wallet proofs, and the committed lanes of a slot |
| `front.c` | Steps 1 to 6. The prover runs the verifier's code, and adds its messages |
| `witness.c`, `layers.c`, `kernels.h` | The prover's tables, and its sums for steps 2 and 4 |
| `encode.c`, `commit.c`, `open.c` | Steps 0 and 7 to 9, with the tests (H2) to (H4) and on unopened columns |
| `test.c` | Altered seals, lists, witnesses and circuit files, and provers that send one false message or nonce. Its keys and salt are zero |
| `test_open.c`, `formats.py` | The commitment alone, on random tables from a fixed seed, and each condition of Lemma 3. `sh test_open.sh DIR` builds and runs it, and prints `test_open.out` |

Most of the prover's time goes into the 24 layers. It keeps one bit-sliced copy of all Keccak states, and walks it backward by inverting a round for each layer. The first five sumcheck rounds of a layer come from the values of $\chi$ on the grid $\{0,1,\infty\}^5$, which are bits. The basis of Section S6 makes them cheap to weigh: in it, a weight is a multilinear polynomial in three challenges with 16-bit coefficients, so eight bits take 27 products with 16 bits in place of 8 with 128. The columns of level 0 are hashed as they are encoded, and never stored.
