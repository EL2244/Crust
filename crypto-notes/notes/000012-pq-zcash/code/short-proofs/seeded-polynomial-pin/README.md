# Code for the seeded pin

These programs compute the figures of [the seeded pin](../../../notes/short-proofs/seeded-polynomial-pin.md), and run its protocol as a toy and as a recursive prototype.

## Scripts

Run each from this folder with `python3 NAME.py`. Its output is stored in `NAME.out`. The environment variable `JOBS` sets the number of processes for `params.py` and `recursion_model.py`.

- `params.py` checks the commitment parameters of Section G in exact integers, and computes the bytes and verifier calls of the non-recursive argument. `range_grind` is the grinding that range checks give, at the fewest bits per position and at one more, and `ratio` is a query's worth over the Johnson figure.
- `uniform.py` compares seeded with uniform multipliers, and computes how many polynomials lie close to a random word on average (Remark 6). It also gives the prototype's bits per query (Section H), and the first-moment bound and the cost of a zero word (Section I).
- `recursion_model.py` estimates the hash calls of the recursive verifier of Section H, by iterating a cost model. It covers BLAKE3 with two or three children per tree node, SHAKE128 and BLAKE2b, at 128, 153 and 256 bits per round. For comparison, it also models a fully committed trace, and a one-tree test at the Johnson radius. Each line ends with the calls per input that the last iteration assumed, and whether the iteration converged. All converge but one, for SHAKE128, which stops at 572 calls against 574 assumed.
- `toy.py` runs the pin and the masked opening interactively, over fields of 6, 12 and 24 bits. It tries honest claims and the false claim of Remark 5, checks the identities of step 5 of Section E, and computes the leakage at fixed challenges as an exact rank.

## The prototype

`prover/` is the recursive prototype of Section H, in Rust, with BLAKE3 and up to three children per tree node. It has no soundness proof, its randomness is seeded, and it is not constant-time. It needs AVX-512 and carry-less multiplication. In that folder, `bash run.sh` builds it and writes the outputs of four programs, in about ten minutes on four cores. `python3 time.py` times the six configurations on one core, beside the merge of [the padded-message prototype](../../zero-knowledge/statistical-unlinkability/), and `time.out` has its output.

- `count SHAPE INPUTS APP REPS [m]` prints the size of the circuit that verifies `INPUTS` proofs and makes `APP` application calls. With `REPS` above 0 it also proves and prints times; set `RAYON_NUM_THREADS=1` for one core. With `m`, the two-input circuit has no selector bit and always merges.
- `merge SHAPE REPS [t]` merges and re-proves in a two-input system, and prints times on standard error. With `t` it also tries wrong statements and cheating inputs, and counts the 8-byte strings that proofs share. Any two proofs of the shape in `run.sh` may share a few, because its trees are filled out with empty subtrees, whose digests are constants and turn up in Merkle paths.
- `tamper SHAPE INPUTS` tries flipped bits, proofs of another length and cheating provers. In its output, a *forced wrap* runs the recursive prover on a bad input anyway, and `Rerand` is the honest recursive prover, which should refuse one.
- `rank SHAPE INPUTS SEED` tests witness indistinguishability at one sequence of challenges, by an exact rank computation.

A `SHAPE` such as `236,22,36,15,177,1475,OO,19` lists $w$, $\mu$, $H-1$, $t$ and $\rho$, then the hash calls that the circuit has room for, the upper levels of a stratum's tree, and the zero bits that the query round requires. `shapes.py` searches for shapes large enough to hold their own verifier, and `shapes.out` has its output.

## Reading the rank tests

Both rank tests have controls, which weaken the hiding on purpose to see whether the test notices. The toy notices five of its six, and finds no leak from a shorter $f_0$. The prototype's test notices eight of its twelve, and finds no leak in the other four: no filler, one tail column fewer, $p$ zero outside the pads and tail, and one extra opening.

The reason shows in `rank.out`. The prototype sends the messages that pass from bits to cells without pads, and hides their 1,024 bits with a larger block `Y` of random bits in the witness. Without `Y`, even the unweakened proof leaks. In each of the four controls the `Y-rank` rises from 1,024 to 1,152, as the block's surplus covers the 128 bits that the weakening exposes. So the test's passing is no evidence that those four parts are right.
