# A prover and verifier for the standalone proof of a payment

This folder holds a prototype of [A standalone zero-knowledge proof of a payment in 15 kB](../../../notes/short-proofs/standalone-leaf-proof.md), and scripts that evaluate the page's bounds.

## The prototype

The prototype is in C, and needs AVX-512 with VBMI, GFNI and VPCLMULQDQ. It is not constant-time. It builds with GCC or Clang. `build.sh` compiles one program for each parameter set, and `run.sh` writes the two outputs below.

| File | Contents |
|-|-|
| [`field.h`](field.h), [`big.h`](big.h) | The fields $F$, $K$ and $K_0$, and linear maps on bits |
| [`hash.h`](hash.h) | BLAKE3's compression function, and Keccak's round |
| [`relation.h`](relation.h) | The index, the test that it is well formed, and the check of a witness |
| [`statements.h`](statements.h) | The payment, its variants, and the chain of hashes |
| [`commit.h`](commit.h) | Tables, the transcript, the encoder, the salted leaves and the trees |
| [`front.h`](front.h) | Steps 2 to 4, as one routine for both parties |
| [`proof.h`](proof.h) | The other steps, the prover's randomness, the release check and the fault check |
| [`tests.h`](tests.h), [`main.c`](main.c) | Tests and benchmarks |

The page leaves a few choices open, and the code makes them as follows. The modulus of $F$, the normal basis and the points $\zeta_j$ are the first that fit in a fixed order, so the index names only the moduli of $K$ and $K_0$. A projection acts on $\mathcal{R}$ as the trace to $F$ of an inner product over $K$, which is a uniform linear map. Links, gates and single equations may read slots and auxiliary bits, but not checkpoints. The constant of the fault check is computed when the index is registered. Registration tests that the index is well formed and fits the rows, and `rounds.py` checks the side conditions and the round errors.

[`tests.out`](tests.out) gives the counts and the bytes of each statement, and the results of these tests.

- Honest proofs verify, and proofs or statements with a flipped bit are refused.
- For an altered witness, the prover's last error equals the weighted sum of Lemma 1(b), evaluated equation by equation, and the verifier accepts only if the witness is still valid.
- A proof that names a later window, and an ill-formed index, are refused.
- A flipped bit changes the challenge of its own round and no earlier one, and every round meets its grinding threshold.
- Proofs made to fail just one of the verifier's checks are refused. For checks on challenges, the test programs the oracle.
- A payment that breaks one rule, such as the balance, a range or a path, fails the relation.
- Under a stuck nonce, one flipped bit of a leaf in each run reveals all the rows, unless the fault check is on. A bit stuck in a table or in the program's constants stops the release.
- The calls agree with SHAKE128 and SHAKE256 from Python's `hashlib` ([`check_shake.py`](check_shake.py)), and the leaves, trees and first two rounds agree with a direct reading of the page's definitions ([`check_commitment.py`](check_commitment.py)).

Tests and benchmarks use a fixed wallet key and statements drawn from fixed seeds. The tests also use counters as nonces.

[`bench.out`](bench.out) has sizes, single-core times, memory, and the verifier's hash calls, grinding trials and products in $K$. Its last lines run [the mergeable BLAKE3 proof](../../shared/blake3-proof/) on 75 calls.

## Scripts

Run each with `python3`. Its output is stored in the `.out` file of the same name.

- [`sets.py`](sets.py) lists the parameter sets and prints `sets.h`. It finds the moduli and the opening round's threshold, and counts exactly how many sets of positions need a given number of digests.
- [`rounds.py`](rounds.py) evaluates Theorems 1 and 2 on each set, and checks the side conditions. It prints the round errors in bits after grinding, where `algebraic` is the worst of steps 2 to 5, and the other figures that follow from the parameters.
- [`search.py`](search.py) finds the shortest proof for a given field, code length and grinding, by the page's size formula. It also sizes a proof for profile P2. It needs numpy and scipy.
- [`extraction.py`](extraction.py) finds the number of classical or quantum queries at which the bounds of Theorems 4 and 7 reach 1. Its `floor` is the value of the quantum bound, as a power of 2, after $2^{61}$ honest queries and no others. Its last line gives what a tape that is short of entropy adds to the advantage in Theorem 5. It needs mpmath.
- [`one_cell.py`](one_cell.py) tests the four inequalities of Lemma 10 on random cells with 4 to 32 values, and prints the largest ratio of each squared norm to its bound. It needs numpy.
