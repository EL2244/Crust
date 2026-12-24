# Code for the one-challenge proofs

These programs go with [Three proofs with one challenge and an oracle-free check](../../../notes/short-proofs/single-challenge-proofs.md). Run each in its own folder. The stored output of a program is the `.out` file of the same name. `sh time.sh` times the three wallets and verifiers, and `time.out` holds a run.

All three prove the hash calls of one demonstration payment, which `common/payment.h` describes. Their tests compare the calls with the BLAKE3 library, verify honest proofs, change bits of bodies, digests and statements, and plant false witnesses. A verdict of 0 means accept, and other numbers say which check failed. For lanes and scalar folds, each cheater runs again with the check that caught it removed.

The wallets derive their randomness as in Section F. The grid takes a fixed string for its build. The two lattice wallets use floating point, so they add a digest of the program, its libraries and the processor (`machine_digest` in `common/format.h`). One test of each runs with that digest. The other tests and the timings leave it out, so that their outputs are the same on every machine. In the tests, the seeds of the keys and wallets and the fresh bytes are fixed.

## The lane scheme (Sections B and C)

- `lanes/wallet.cpp` tests the wallet and verifier of `scheme.h`, on the layout of `layout.h` and the parameters in `shapes.txt`. It also plants the wire key and reads the table with the trapdoor. Build it with `sh ../common/build.sh wallet.cpp` and run `./wallet`.
- `lanes/lanes.py`, with `field.py`, is a toy of the whole scheme, with four lanes and $\ell=13$. It tests honest proofs, extraction, what the planted rows read, false gates and an unbounded prover. Its controls drop a condition and show a forgery. A machine that cannot see the hidden weights escapes them once in 4,000 trials, where the expected rate is one in 4,096. It needs numpy and sympy.
- `lanes/lifts.py` shows why the prover lifts to even classes: power-basis lifts let an observer tell the true witness from another, and even lifts fit both equally. For a challenge matrix of 162 by 74, it recovers the prover's randomness from two responses to one first message, and samples the operator norm.

## Scalar folds (Section D)

`folds/wallet.cpp` tests the two-field variant with the encryption row, on the layout of `layout.h` and the parameters in `shape.txt`. It is built and run in the same way. The verifier rebuilds $y'$ and $v$ from the responses, so a failed equation shows as a wrong digest. The tests also check the Gaussian sampler, print the row and column sums of the matrix $U$, and decrypt through a planted row.

`common/` holds what the two lattice wallets share: Keccak, arithmetic modulo primes below $2^{50}$, the Gaussian sampler, bit packing, and the prehash, digest and grinding of Section C. The build needs GMP, and the variable `BLAKE3` set to the `c` folder of the BLAKE3 sources.

## The grid (Section E)

`grid/` holds a wallet and a verifier over $GF(2^{16})$, with one call per lane and hash trees with 512-bit nodes. It includes the field and hash modules of `code/shared/escrow-ledger-seal`. The masks of the strings $U_r$ start right after the last wire, in positions whose bits no gate reads. The statement is hashed into the digest, and $G$ reads only ctx and the digest.

    RUSTFLAGS="-C target-cpu=native" cargo run --release --bin tests

The last tests run cheaters that make chosen rows and columns pass everywhere, and rebuild one opened view from a second witness.

## Bounds and parameters (Sections B to G)

- `counts/lemma_constants.py` evaluates the constants in the proofs of Lemmas B2 to B5.
- `counts/lane_shapes.py` and `counts/fold_shape.py` compute widths, norm bounds, errors and uploads, and write the parameter files of the two wallets. The second also prints the shape with $\ell=16$.
- `counts/digest_table.py` computes the digest table of Section G, and the bounds for slower proofs and larger errors.
- `counts/lattice_sizes.py` prints the core-SVP block sizes of the lattice instances, using `code/shared/lattice_size.py`. It takes a minute or two.
- `counts/grid_bound.c` evaluates the error bound of Theorem E. `sh grid_bound.sh` runs it on the three shapes of Section E and the one of Section G, and counts the bytes of their bodies.
- `counts/adder.py` tests the adder of Lemma E5 on all words of up to four bits, and prints the number of mismatches.

The C++ and Rust code needs AVX-512, with IFMA, VNNI and VPCLMULQDQ for the lattice wallets. It is not constant-time.
