# Prototypes of the flat wallet proof

These are the provers and verifiers for [Halving a hash-based wallet proof without recursion](../../../notes/short-proofs/flat-wallet-proof.md), with the scripts that compute its error bounds and time the programs.

| Folder | What it holds |
| --- | --- |
| `one-tree/` | The proof of section 4.1 |
| `dials/` | The same with the options of section 4.2 |
| `three-trees/` | The prover and verifier with three trees (4.3), the product proof (4.4) and separators in the hash tags |
| `multiplier/` | The table and rounds of 4.1 with the base proof's opening test, for the comparison in section 2 |
| `common/` | The encoding and helper rounds that the first two share, and the extractor with its test hooks. A header in a prototype's own folder takes the place of a common or shared one |
| `batch/` | A miner's bulk check, and a batch prover that takes encoded proofs, with the compiler and check of the batch verifier |
| `portable/` | `make_portable.py DIR` writes the three-tree prover and checker for AVX2 or SSE4.2. The format is the same, and test programs (code digest 0) give equal bytes |

The code has its own words for some things. A *leaf* is a wallet proof, a *wire* is usually an encoded proof, *admission* is the bulk check, and the *list test* is the projected-quotient test. A *pin* is a program's digest where programs are checked, and a sample in `three-trees/certify.out`, as in the Lean development. The separator is a *lane*, as is a 64-bit word of Keccak's state.

## Building and testing

The prototypes need AVX-512 with GFNI and VPCLMULQDQ. They use `../../shared/flat-proof` and `../../shared/binary-kernels`, and the batch prover also uses `../../shared/proof-node` and `../../shared/keccak-batch`. Below, NAME is `one-tree`, `dials`, `three-trees` or `multiplier`.

`build.sh NAME` writes these programs to `bin/NAME`.

- `prover` makes proofs.
- `verifier` is the reference check of a record. It also writes the verifier out as a program.
- `check` decodes an encoded proof and runs that program on it.
- `shape_search` lists short shapes for a circuit, by a model of proving time with assumed unit costs.
- `lanes` tests a verifier program as a batch proof reads it, where the prover chooses the inputs of all hash calls and all hints. Every bit that the record does not supply must be fixed by a row of the program.
- `prover_test` and `verifier_test` add the cheating provers and the rank test.

`test.sh NAME` runs honest proofs, the layout checker, byte flips, cheating provers and `lanes` on small sample circuits. Its output is in `NAME/test.out`, and names the checks that refuse each cheat. No cheat is refused by the check `range` alone, since a position out of range also fails `top`. The sample circuits are not those of a payment, so their proofs are shorter than the sizes on the page.

The loader, which turns a circuit file into a layout, is `load` in `NAME/layout.h`. Every program above runs it.

The bulk check `bulk` decodes eight proofs at a time, runs the verifier's program on them and writes out the records that pass. The test of it and of the batch prover is `build.sh batch NAME work/NAME/prog` after `test.sh NAME`, followed by `batch/test.sh NAME` (`batch/test-NAME.out`). It includes cheating proofs, alone and among honest ones, cheating batch provers and byte flips. Two of the batch provers break a single row, and pass once the program lacks it. The test also compares the verdicts with those of `check`.

`extract.sh` runs the extractor of Corollary 3 on the columns that a one-tree prover hashed (`extract.out`). Its provers fill most columns with junk or add poles to rows, and the test programs the hash calls that let them pass. The extractor finds the fraction, reads the slots, and `one-tree/read_witness.py` rebuilds a witness for the circuit file as in Lemma 6. The script also runs the simulator of Corollary 16(b), whose proof passes with one programmed call and fails without it.

`rank.sh` tests the masks of Theorem 8. It fixes the challenges, makes many proofs, and computes the rank of the verifier's views over GF(2^32). `rank_all.sh` runs it on the circuits of `test.sh` (`rank_all.out`). Control 0 is the honest prover, whose rank is full, less four symbols under the merged residue of Theorem 11. Controls 1 to 4 remove masks that are needed, and the rank falls. Controls 5 and 6 remove only part of a mask, to see whether it has room to spare, and the rank stays full.

Four more scripts are in `three-trees/`. `product.py` sets two circuit files side by side, and `joined.py` adds a call that hashes their statements into one. `replay.py` tests repeated randomness, program digests and separators (`replay.out`). `wipe_check.py` searches a running prover's memory for secret words, and needs root.

The scripts steer the programs through environment variables.

| Variable | Effect |
| --- | --- |
| `CHEAT`, `STEP`, `X` | Which cheat a test prover runs, at which step, and which later messages it adjusts to cover it. `test.sh` names each cheat |
| `SELF`, `FAIL` | Send a cheat through the prover's own check; force failed attempts |
| `RANK`, `RKF` | Run the rank test |
| `TOY` | Let a test program use a shape that misses the error target |
| `XDUMP`, `DEFS` | Write out the loader's layout with its format digest, and the hints |
| `LOG`, `ORACLE`, `VIEW`, `KEEP`, `POLES`, `SIM` | Log the columns, program the hash, and run the provers of `extract.sh` |

The comment at the top of each program lists its other variables.

`layout_check.py` checks such a layout against its circuit file, as in Appendix B, and `one-tree/layout_check.py` does so for the first prototype. Both skip the fixed gate tables, and the first compares constraints at 64-bit points, so they are quick tests of the loader.

`lean_check.sh` runs [the checkers written in Lean](../../../lean/short-proofs/flat-wallet-proof), which cover the gate tables and the format digest too. It tries them on the layouts of the page's shapes for [the tower's two circuit files](../../systems/tower-specification), their product, the joined file and the test circuit, and on layouts with a fault planted by `alter_layout.py` (`lean_check.out`). The fault `extra-term` only adds a constraint, so the test for the converse of Lemma 6 refuses it and the others do not. To compile the checkers, with MATHLIB a Lake project in which Mathlib is built:

    python3 ../../systems/proof-tower-machine-checks/build.py MATHLIB OUT --unit short-proofs/flat-wallet-proof \
        ../../../lean/short-proofs/flat-wallet-proof/LayoutCheckers/RunCheckers.lean
    sh ../../systems/tower-specification/circuits/make.sh FILES
    bash lean_check.sh OUT/bin/runcheckers FILES

## Sizes and times

`timing.py` measures section 2. It proves payments with [the tower's two circuit files](../../systems/tower-specification), their product, the joined file and four sample circuits, one of which is the test circuit. Base proofs come from `../../shared/wallet-proof`, whose batch prover does the batching in every row, and block proofs from `../short-tower-block`. `timing.sh DIR` runs its steps in order, in about an hour on eight cores, and `timing.out` has the results. The shapes `calls178` are sized for 178 calls at the numbers of rows listed. `figure.py` draws Figure 1 from `timing.out`.

A block proof over flat proofs keeps the code lengths and grinding of the tower's format, with the numbers of queries solved again for the larger program. The base proof's prover does not reach the joined file, so that size is computed, by `shapes.py` in its folder.

`figures.py` computes the page's other figures: the size of the test circuit, bytes by part, summed errors, the bounds of section 5, the extractor's products and the hiding distances (`figures.out`).

## The multiplier test on the same table

`multiplier/` keeps the table and steps 0 to 3 of section 4.1, and opens the table by [the polynomial-multiplier test](../../../notes/short-proofs/reed-solomon-polynomial-multipliers.md), as the base proof does. After the roots, the prover sends a response over GF(2^64), with rows 0 and 1 as its offset. After h it sends the second polynomial of Theorem 3 there. Slots are read modulo M, as in Section 5.3 there, so a denominator must not share a factor with M. For that, the prover also sends one padded sum of the symbols with random tensor weights, and its weight in the claim is drawn in layer 0, after the last message that sets weights. A pole at a root of M then survives in h, except for the errors of those rounds.

A shape is `J,q,tx,d,r,a,gq,id,mb,a4,l`, where r is the degree of the multipliers. `multiplier/certify.py` computes the errors of the seeds and the positions. There is no encoder, and the size that the prover prints as `wire` is what an encoding like that of `one-tree` would send.

## Shapes and their errors

Each line of `NAME/shapes.txt` gives a name, a shape and the number of rows. The name is a statement and the bytes sent for it, as in `test-28132`. `certify_single.py` and `three-trees/certify.py` compute the errors of Theorem 1 and of the positions for these shapes, rounding upward (`NAME/certify.out`, in bits). They also write `certified.h`, and the release programs of `dials` and `three-trees` refuse any shape that it does not list. `three-trees/tune.py` finds the fewest samples that pass. `lean_shapes.py` finds, for every line of `one-tree/shapes.txt`, the Lean theorem whose numerical hypotheses it satisfies, and fails if there is none (`lean_shapes.out`).

A one-tree shape is `J,q,tx,d,p,a,gq,id,mb,gg,pm,a4,l`. With options it continues `ar,gl`, and may end in `:net,branch,chain,lane`. With three trees it continues `ar,gl,J',m',q',tx',d',pA,pB,a',gq',mg,nx:net,branch,chain,lane`, where primes mark the second table.

| Field | Meaning |
| --- | --- |
| `J`, `mb` | A row has 2^mb components of J symbols |
| `q`, `d`, `tx` | q columns are opened, in trees of depth d. If tx < 32 there are q strata, tx of them one level deeper. tx = m + 32 D means uniform positions under m trees, with at most D siblings |
| `p`; `pA`, `pB` | Numbers of samples |
| `pm` | 1 for independent samples, which the certifying scripts require; 0 for samples in classes (one tree only) |
| `a` | Agreement |
| `gq`, `gg` | Bits of grinding before the positions, and before the test's challenge |
| `id` | The circuit file's identifier |
| `a4` | Tree levels of arity 4 |
| `l` | Elements in a salt |
| `ar`, `gl` | 1 for the lean rounds of section 4.2, which send more bytes in fewer rounds; the number of gate levels, plus 4 to allow bits |
| `mg`, `nx` | 1 for the merged residue; the number of public words |
| `net`, `branch`, `chain`, `lane` | Domain separators, hashed into the format digest so that a proof is bound to them. A branch is a rule set |

## Limits

No program is constant-time. Given a file of witnesses, a prover uses a fixed seed, which suits tests and timing only. The resident provers read a seed from a file and fresh bytes from the system.

With one tree, anyone can alter a record by running its helper rounds again with other nonces. The encoded proof leaves those rounds out.

The `one-tree` prover does not check its own proof, retry, wipe its memory or bind the network. The `dials` prover reads a non-boolean flag as its bit.

Eight public words are for product files only, which carry the identifier 11, and the programs refuse them on any other file. The resident three-tree prover and `check` trust the shape in the verifier program, once it matches its digest.
