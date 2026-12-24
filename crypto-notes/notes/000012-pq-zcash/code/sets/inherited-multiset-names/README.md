# Code for naming multisets with lattice commitments

These programs give the sizes, counts and times in Section E of [the page](../../../notes/sets/inherited-multiset-names.md), and test the rules of its seal. Each saved output ends in `.out`. The times were taken on one core of an Intel Xeon Platinum 8488C, which a first line added to their outputs names.

## Scripts

| Script | What it computes |
|-|-|
| `sizes.py` | Block sizes, with [the shared estimator](../../shared/lattice_size.py); the error terms of Theorems 1, 1′ and 3; the constants of Section C.1; the seal's bounds, thresholds and noise |
| `costs.py` | Units and times for Sections E.1 and E.2, from the layouts and the saved times below; the steps that build the evidence root of Section B.5; bytes per path for Section E.3 |
| `norms.py` | The share of challenges that pass the test of Proposition 14, and the share of folds that stay in range on lists with extreme digits. It needs numpy and about ten minutes |
| `seal_rules.py` | A model of the seal with ideal commitments, the six forgeries of Section C.3 and six malformed seals |

Run each with `python3`. The first lines of `costs.py` hold the two rates that it assumes for a proved hash call.

The remaining programs time the main kernels of the three constructions. Each leaves out checks that the theorems need, so none of their verifiers is sound. They need x86-64 with AVX-512 and its integer extensions. They report the fastest of several runs, and `fold` and `discharge` do so phase by phase.

## `fold/`: operations on lists (Section B)

This runs the lattice fold with Union, Quot, Concat and a partition, under Fiat–Shamir, with a verifier and a decider for the accumulator. Each output is a pending commitment (a "handle" in the code). The headers come from [the shared ring arithmetic](../../shared/ring-fold/README.md).

    sh build.sh && ./fold

It departs from Section B in several respects.

- It builds no names. Its partition has one output, and splits by the parity of the cells that a public key selects.
- A bit in a union's statement can ask it to refuse repeated elements. It does not require the inputs of a union, or the smaller input of a difference, to be sorted.
- It orders the cells of a row differently. The first two clauses of Route, and the step of Order from one row to the next, have a form that Lemmas 5 and 6 and their Lean proofs do not cover: for a helper row it checks that all four polynomials are monomials whose cells sum to 1, it fixes the ranks by a running sum from row to row, without $y$ or $u$, and it reads the next row directly rather than through a copied selector.
- A prover can forge in this program by erasing the output of a union, which rule R3 forbids, or by setting the bit against repeats on another operation, where the verifier does not check it.
- Its commitment uses a floating-point FFT with one limb, which fails on maliciously aligned lists. `LIMB=2 sh build.sh` gives a slower build that is [exact](../../shared/ring-fold/README.md#rounding-in-the-commitment).

`TIMING=1 ./fold` skips the cheating provers, and `QUICK=1 ./fold` skips the runs on worst-case lists too. `TIMING` also lets the fold add 15 copies of a list column in 8-bit arithmetic, rather than 8. Honest cells are small enough for this, and it changes only the speed. `DBG=1` prints the number of each failed check. `sh times.sh` prints `times.out`, with one limb and with two.

`cheats.out` holds the results for honest and cheating provers (`./fold | grep plain`). Each runs one step and then an honest parent, and `a/b` gives the two outcomes. An outcome counts 2 if the verifier accepts, plus 1 if the decider does. `ACCEPT` marks a step that is verified and whose parent passes both. A prover is run as it is (`plain`), and twice more with an end value solved so as to pass the sumcheck (`solve`). Where a line has `CHECK-OFF`, the check that should catch the cheat has a switch, and the cheat is run again with it off, to show that it then succeeds (for `page of another V`, against the step's own decider).

## `discharge/`: a seal's opening (Section C)

`sh run.sh` prints `discharge.out`.

`discharge.c` times the proof of one lattice opening inside a proof system over $\mathrm{GF}(2^{192})$, counts the verifier's hash calls and products, and has some tests with tampered proofs. With `-DINOUT` it runs at the 49 rows and 47-bit modulus of Section E.2. Without it, it runs at the 23 rows and 40-bit modulus of the seal in [the companion page](../../../notes/recursion/accumulator-only-ranging.md). The prover's work depends on the number of committed bits rounded up to a power of 2, so the run of a full seal divides the names' digits between the two openings to fit $2^{23}$ and $2^{24}$ bits.

It is a kernel only. Most of the weights on the names are random stand-ins, and the verifier takes the names' part of the sumcheck's claim (`sy`) and the end values of those weights from the prover, unchecked. The prover builds the weights of the residues and quotients four times over, so the 5 ms of the stage `LHpass+w` are an upper figure. It has no pass over the second matrix, which `costs.py` adds in proportion to its size, along with the time for the parent's products modulo the prime. With `-DNOV` it builds without the IFMA and wide carry-less instructions.

`create.c` times the creation of a name from the coefficients of a polynomial: digits in base 332, both commitments in exact arithmetic, and the three SIS stages.

## `fingerprints/`: tree paths (Section D)

`sh build.sh && ./paths` prints `paths.out`. It proves and verifies paths at public positions in a tree of $2^{26}$ keys, without sub-levels, and runs some cheating provers. Its matrices have rank 13 over a ring of degree 128, so 1,664 rows, at a 32-bit modulus. That is the least rank that reaches a core-SVP block size of 638, the figure for ML-DSA-65, at 4,096 paths (see the last line of `costs.out`).

The verifier has no anchor or nonce, and draws $r_i$ and $\gamma$ with coefficients in $[-8,8]$. Names are computed in floating point, without a proved bound on the rounding error.
