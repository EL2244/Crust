# The flat ledger: wallet proof, toy chain and symbolic privacy model

This code accompanies [the flat ledger's theorems](../../../notes/systems/flat-ledger-theorems.md). Stored outputs are the `.out` files beside each script. It needs g++, an OpenSSL with SLH-DSA and ML-KEM (found through `OPENSSL` and `pkg-config libcrypto`), and Python with numpy, blake3 and pycryptodome.

`sh run.sh` builds the three prototypes and rewrites their outputs. The oracles come from [`shared/flat-oracles`](../../shared/flat-oracles/). They are keyed BLAKE3 and whole BLAKE2b by default. With `BLAKE2B_CHAIN=1` in the environment they are [the BLAKE2b chain](../../../notes/quantum-proofs/chained-blake2b-oracles.md), and the outputs are the files `*-chain.out`.

All keys, payments and provers' randomness in the tests come from fixed seeds, and no program is constant-time.

The code says *payment proof* for wallet proof, *form* for version, *era* for epoch, *file* for epoch tree, *symbol* for row function, and often *rows* for constraints.

`python3 many_users.py` prints the terms that count users (Section 9) and the work of a wallet's restore (Section 8).

## payment-proof

The prover and verifier of the wallet proof (Section 6), in C++ on `shared/tower-kernels`, for AVX-512 with GFNI and VBMI. They can be built for a capacity of K epochs, for two or four inputs, and for SLH-DSA-SHAKE-128f or SLH-DSA-SHA2-128f. With `-DMIDDLE` they use the *middle set* of [the quantum reductions](../../../notes/quantum-proofs/quantum-ledger-reductions.md): 151 opened columns in strata of 432 points, a first challenge over GF(2¹²⁸), and 19 masking bits in each row. Its trees pad each stratum to 512 leaves, and a path's nodes over padding alone are public, so two proofs can share them.

`bash test.sh sizes` prints the proof sizes. Times are in [`bench.out`](../../quantum-proofs/chained-blake2b-oracles/bench.out). The arguments `two`, `middle`, `four` and `sha` run the tests: flipped bits, rounds short of a grinding bit, proofs forced from false witnesses, the ranks of the masks, the simulator, and the constraints against a direct checker of the relation. `deletions` leaves out one family of the SHA-2 signature's constraints at a time, to see whether a bad signature then passes.

In `portable/`, `bash test.sh` writes AVX-512BW and AVX2 variants of the prover and compares their proofs with the GFNI one.

## chain

A toy chain with a device, a host, and pruned and unpruned validators (Sections 3 and 4). It runs on ideal proofs, on the constraints, or on real wallet proofs. Epochs have 16 blocks, epoch trees are tiny or synthetic, transparent signatures are ideal, and blocks carry whole proof bodies, except in the stage `block`. There each block carries its stubs and one [block proof](../../shared/keccak-block-proof/), and some blocks are proved with one false payment.

Run `bash run.sh build`, and then the stages `model`, `mutants`, `proofs`, `attacks`, `sha`, `middle` and `block`. They run attacks on our ledger with each rule on and off, random walks with reorganizations, false witnesses, and a second verifier in numpy that reads the same constraint tables. The attacks and false witnesses on real proofs use 4 grinding bits a round.

`mutants` turns off one rule at a time and shows the fault that follows. For three of the rules, the seed or the length of the walk is chosen so that it reaches the fault. Counts from random runs change when the code does, since a hash of the sources enters the type and build names.

## block-proof

The block proof's records, public words and constraint program. [The block prover](../../shared/keccak-block-proof/) reads them. A record's digest also covers the payment's transparent signatures, which its statement omits. `bash test.sh`, run after `chain/run.sh proofs`, tests the records and words, and runs the program against a direct computation of Check and Tie, on flipped bits and on bodies that fail one test each. `free_bits` confirms that the constraints on formats and copies leave free exactly the bits of the body, as Lemma S2.1 of [the supplement](../../../notes/systems/flat-ledger-theorems-details.md) needs. `bash test.sh middle` does the same for the middle set, after `chain/run.sh middle`. One constraint over GF(2¹²⁸) holds eight equations over GF(2¹⁶), which is enough for an opened column's seven tests on g and one on z. In the middle set g has eight, so the test on z joins them under a challenge of the block proof, `pw_kap`.

## symbolic-privacy

The real and ideal worlds of the privacy theorem (Section 5), with hashes as free terms and a test of static equivalence. It tests the last step of that proof, from the last game to the ideal world, and leaves out the hops, collisions and stale tries.

- `python3 traces.py` runs fixed traces and tests the tightness of the leak.
- `sh search.sh` runs random malicious scripts and counts mismatches between the two worlds.
- `sh mutants.sh` does the same with a wallet rule changed or a part of the leak dropped, where mismatches are expected.
