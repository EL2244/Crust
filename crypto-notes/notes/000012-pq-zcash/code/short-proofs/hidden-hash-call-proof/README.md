# A prover for hundreds of hidden hash calls

This is the prototype for [the fast proof of hidden hash calls](../../../notes/short-proofs/hidden-hash-call-proof.md), with the scripts behind that page's numbers. It proves chains of TurboSHAKE128 or SHAKE128 calls, and was written to measure speed.

Its hashing is a simplified version of the hashing in the protocol proved on the page. The oracle chains raw SHA-256 and BLAKE3 compressions, and a test generator supplies the prover's seed. The code does not run in constant time. The differences are listed in Section H of the page.

## Running it

The C code needs clang and a processor with AVX-512, GFNI, VAES, VPCLMULQDQ and SHA-NI. The Python scripts need none of those instructions.

    sh build.sh              # builds prove, test-commitment and test-layer
    sh tests.sh              # prints tests.out
    python3 test-keccak.py   # prints test-keccak.out; needs a C compiler
    python3 bits.py          # prints bits.out; likewise counts.py and search.py
    python3 times.py         # prints times.out, after build.sh

This line makes 1,000 proofs of 324 TurboSHAKE128 calls, and prints times to stderr:

    ./prove 3 1 6 2 2560 79 2 79 8 8 337 20 6 1000 0

## Files

| File | What it holds |
| --- | --- |
| `main.c` | The program `prove`: prover, verifier and trials with altered proofs. Its first lines list the arguments. |
| `statement.h`, `protocol.h`, `transcript.h` | The chains of calls, the protocol of Section E, and the transcript with the weights of the pads. |
| `layer/` | The sumcheck for one Keccak round over all copies. Its `test.c` compares it with a scalar evaluation. |
| `commitment/` | The Reed–Solomon commitment and the gadget. Its `test.c` tries forgeries, cheats at the opened points, and checks by a rank computation that the view hides the data. |
| `tests.h` | A test that the prover can reproduce a simulated view, given an ideal commitment, and a prover that cheats in one round with a shortened challenge. |
| `test-keccak.py` | Checks the scalar Keccak code of `statement.h` against the TurboSHAKE128 vectors of RFC 9861 and against Python's SHAKE128. |
| `shapes.txt` | One parameter set per line: its name, the first thirteen arguments of `prove`, and the last two (blocks and live copies). The page's bounds are for `turboshake-324`. |
| `bits.py` | For each set, the errors at the multipliers, $t$, $\zeta$ and the opened points, in bits. |
| `counts.py` | For `turboshake-324`, the proof's bytes, the fraction of query sets whose Merkle paths fit, the round errors, the cost of grinding, the verifier's hash calls, the prover's randomness and the quantum bound. |
| `search.py` | The search for commitment parameters of least size that led to `shapes.txt`. |
| `times.py` | Times of the prover and the verifier for each set, warm and in new processes. |

## Reading the outputs

"Pin" is the polynomial-multiplier test of Lemma 1. In `tests.out`, `ver=0` and `verify 0` mean that the proof was accepted, and a "law" is a predicted number of successes. The controls leave out some randomness or use a false witness, so the simulation test should fail on them and the rank test should show a leak.
