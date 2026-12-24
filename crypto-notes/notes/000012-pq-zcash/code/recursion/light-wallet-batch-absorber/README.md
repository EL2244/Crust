# Batching fast wallet proofs with no random oracle in the circuit

Calculations and prototypes for [the page of this name](../../../notes/recursion/light-wallet-batch-absorber.md).

## Scripts

Run each with `python3`. Its output is stored in the `.out` file of the same name.

- `params.py` computes the wallet proof's round errors, the knowledge and hiding bounds, the lower bounds of Section F and the on-chain bytes.
- `shapes.py` searches for the shape of the matrix with the smallest upload, and the one with the fewest hash calls, for four sizes of witness. It lets up to 64 columns be expanded from seeds. Its last lines give the smallest upload at 512 columns with none expanded, for both widths of digest.
- `count_check.py` tests Lemma 6 and the first-round error of Lemma 7 over GF(13). It draws structured columns at random, and counts every challenge that lets them pass.

## Prototypes

- `wallet/` proves and verifies the benchmark statement over hashed Reed–Solomon columns (Section E). With `-DABSORB` it lays out its hashes for the block proof and checks its table (step 1 of Section B). `absorb.h` lists the permutation calls and the weights of the constraints, and `batch.h` makes the records and bodies of a batch.
- `block/` is the block prover and the validator (Section D). It links with the wallet's code. The validator reads the records, its own table and the block proof, and never the bodies.

The statement comes from [`shared/gate-statement`](../../shared/gate-statement/) and the vector kernels from [`shared/simd`](../../shared/simd/). They need clang and an x86-64 processor with AVX-512 (VBMI included), GFNI, VAES, VPCLMULQDQ and SHA-NI.

`sh build.sh` builds into `bin/`, for TurboSHAKE256 with 512-bit digests, and for TurboSHAKE128 and SHAKE128 with 256-bit digests. It also builds two wallets without `-DABSORB`, on BLAKE3 compressions and on TurboSHAKE128, for the first two tests. `sh tests.sh` prints sizes, call counts and the results of cheating runs, which are stored in `tests.out`. Its first lines explain the arguments and environment variables. `sh times.sh` prints timings, and `times.out` holds three runs of it.

Section G of the page lists the differences from the specification. The code does not run in constant time. The block prover needs at least 2^13 calls, and handles wallet proofs of the shape in Section G.

## Reading tests.out

- `self=0` and `verify=0` mean that the prover's own checks and the verifier passed. The block programs abort if an honest wallet's check fails or its attempt is degenerate.
- Proofs are passed in memory. Their bytes are counted from the fields that the verifiers read.
- The calls on a wallet's line are counted by formula, without padding, and the calls for the tree vary with the challenges. The block proof's layout has 505 or 325 calls for every wallet.
- Padding calls have zero weights, so flipping a bit of their inputs is accepted, as it should be.
- In the tests of the layouts, a *row* is a constraint. Each cheat is run again with the constraints that should catch it removed.
- Two shapes open only 4 columns, so that a cheating prover succeeds often enough to compare its rate with the predicted one. They run on the two wallets without `-DABSORB`.
- `miss law` is the expected number of runs in which no corrupted column is opened.
- `error cancelled under known weights` is the forgery of Section D against a block proof without step 0.
- The last five lines for each width skip a grind or change the table's digest in one record, and are run again with the check that catches them off.
- Witnesses, tables and seeds come from fixed generators.
