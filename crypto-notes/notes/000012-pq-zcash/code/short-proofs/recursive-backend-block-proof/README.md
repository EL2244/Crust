# Code for the terminal block proof

This is the prototype of [a short hash-based block proof that proves its openings](../../../notes/short-proofs/recursive-backend-block-proof.md), with the scripts that compute its round errors. Nothing in it is constant-time.

Names in the code are shorter than the terms on the page. The program layer is called `node`, a constraint `row`, the circuit files `image`, the first of two levels `johnson`, a challenge `coin` and the continuation of Section 5 `star`.

## What to run

    bash bounds/run.sh
    bash bounds/staggered.sh
    python3 bounds/figures.py
    python3 bounds/ratios.py
    bash build.sh
    bash toy.sh

`bounds/run.sh` goes through every shape in `shapes/`. It writes the layers' parameters to `shape_table.out`, the errors of the projected-quotient test to `list_test_bits.out`, and each shape's worst round to `round_errors.out`. The errors are for uniform challenges, and those of the projected-quotient test are Theorem 1, rounded toward larger errors. The others are computed in floating point. It takes a quarter of an hour of processor time.

For staggered layers, that script uses the form of the test's bound in the prototype's loader of circuit files. `bounds/staggered.sh` evaluates the bound as the page cites it, for the 52 distinct staggered layers of the shapes, and writes `staggered.out`. It takes about twelve minutes of processor time. It also lists the layers that pass in `terminal/staggered_table.h`. The loader asks for both forms of the bound, and evaluates the page's form itself for a layer that is not listed, which can take two minutes.

`bounds/figures.py` computes the page's other figures: the sums of losses, the calls that each layer proves, how often a nonce meets the cap on paths, and how often a mask drops rank. It runs for three minutes, and its output is `figures.out`. `bounds/ratios.py` reads the saved times and the shapes. It prints, as `ratios.out`, a terminal's time and work over those of the proof that it replaces, and what the unsent bits of the nonces save and cost.

`build.sh` compiles the programs into `bin/`. It needs GCC and a processor with AVX-512, GFNI and VPCLMULQDQ (the two AVX2 builds only check proofs), and it uses `terminal-layers`, `terminal-common` and `proof-node` from `../../shared`.

`toy.sh` proves and checks a program of four hash calls, with small shapes that give no security. It then runs cheating provers, and computes the rank of the masked views with the whole mask and with parts of it switched off. Its output is in `toy.out`. There, "accepted 0 of 3 false, 1 of 1 untouched" means that a cheat took effect in three runs, all rejected, and changed nothing that matters in a fourth, which was accepted. Cheats that took effect in no run are left out. Under the three "controls", each cheat runs with the check that stops it and then without it. The masked runs draw system randomness, so their counts can vary.

`lean-input.sh` prepares inputs for the test drivers of [the verifier in Lean](../../../lean/short-proofs/recursive-backend-block-proof), starting from either the toy program or the files of a block. The drivers' output is in `lean-input.out`, which `run.sh lean` prints. `run.sh programs` compiles the programs of the tower, the cycle and the recursive design, runs that folder's checkers on them, and prints `lean-programs.out`. `bounds/lean_rows.py tower-fast-512 merged-two-layers cycle-three-layers` generates the certificates for program layers that belong in that Lean folder.

## Blocks

`blocks.sh DIR part..` builds the programs and circuit files for a back end, proves blocks and verifies them. Its parts are listed at the top of the file. With [`refit.py`](../../shared/terminal-common/refit.py) it fits each shape to the counts of its program. On the inputs below, this leaves the files in `shapes/` as they are.

The tower and the ranked merges both begin with [the tower's programs](../../systems/tower-specification/proofs), which produce 6,144 payments with their wallet proofs, and six batches. After that:

    bash ../../shared/terminal-common/gather.sh FILES PAYMENTS BATCHES DIR
    bash build.sh terminal terminal-hooks terminal-avx2 terminal-avx2-gfni compile-batch compile-batch-hooks compile-top compile-top-hooks compile-ranked-hooks check-program
    bash ../short-tower-block/build.sh block-proof
    bash ranked/make.sh DIR 3
    bash blocks.sh DIR top fast middle slow first-slots slow-top inner-top merged avx2
    RECORDS=records bash blocks.sh DIR compare cheats controls children {inner,merged}-{cheats,controls}

A block takes its payments at random from as many batches as its format allows, and blocks of more than six batches use them again. `ranked/make.sh` proves eight batches up to the wrap, and leaves the input of the merged form. For the cycle, `DIR` holds the circuits, the key and the seal's assignments that [the recursive module](../../recursion/tower-recursive-module) writes, and the parts are `cycle`, `cycle-avx2`, `cycle-cheats` and `cycle-controls`. They need the further targets `compile-seal`, `compile-seal-hooks`, `check-seal-import` and `check-seal-key`.

`bash run.sh build ranked tests times lean programs` does all of this in `work/`, and prints the five saved outputs in turn. It also needs Rust, and Lean with Mathlib built in the notes' `lean/` folder (`lake exe cache get`) or in the Lake project `MATHLIB`.

`bash run.sh image` packs the same formats into the circuit file read by Lean's tests `imageU` and `Im.hide`, then runs both as compiled code, with the ledger's parameters of the tower's test (`ranked/image.out`). These tests are the hypotheses of `short_ranked` and `ranked_hides` in [the Lean for the joins](../../../lean/recursion/terminal-proof-joins). After that the script omits checks one at a time (ten on what a merge lists, one in the verifier of a batch) and constrains a pad in two ways. Each time a part of the tests fails, with the advice that the program finds. The same parts pass if nothing is changed, and those on hiding also pass when the constrained word is not a pad.

`blocks-times.out` and `ranked/make.out` record sizes and times, measured on twelve cores of a Xeon Platinum 8375C except where a heading says one. Verification runs on one core. Lines beginning `MEAN` give the average of five proofs made after an initial run. The line that follows verifies one proof cold (the first two times together), then twenty times warm.

For the recursive design, [`recursive-design/`](recursive-design) makes the inputs and proves real blocks.

The tests are in `blocks-tests.out`. `compare` tests the tower's program against the top's, and the merged form's against the last merge's. `children` offers false batches, which pass only if a check of the batch verifier is deleted, or if the batch's own format lacks constraints. The parts named `controls` delete one check of a program at a time, and show the forgery that then passes.

## Contents

| Path | What it holds |
|-|-|
| `terminal/` | The prover and verifier of all the layers, the loader, a resident server and the cheating tests. Usage is at the head of `terminal.cpp` |
| `tower/` | `check-program`, which compares the terminal's program with the top's on random words. That program comes from `bin/compile-batch`, which compiles the batch verifier and the look-ups into the table of anchors. `slow_top.py` picks levels for a top that is given more time, and `false_child.py` prepares false batches |
| `ranked/` | `compile-ranked`, for the ranked merges' programs and the merged form, and the merged form's witness and table values. `make.sh` compiles and proves the merges, with the levels in `levels.txt` |
| `cycle/` | `compile-seal`, which imports the seal's circuit and adds the suffix. `check-seal-import` tests the import, and `check-seal-key` the key and the table values. The terminal loads only the seal programs that come with tables |
| `inner-top/` | The variant with an unmasked top under BLAKE3: its prover, its compiler `compile-top`, and `top_shapes.py g`, a search for its levels. `top_shapes.out` has g = 0 to 6, and `top-levels.txt` has one line per format |
| `lengths/` | A model of a terminal's length and times, and a search for short shapes. It has [its own README](lengths/README.md) |
| `hashes/` | `bin/print-hashes \| python3 hashes/check_hashes.py` checks that the hidden layers hash with SHAKE128 at 24 rounds and with TurboSHAKE128 at 12, in one-block calls and in the framed sponge. It needs `build.sh print-hashes`, and its output is `check_hashes.out` |
| `shapes/` | The layers' parameters, by back end, speed and capacity. The page's tower figures are for `tower-fast-*` |
| `bounds/` | The round errors, the other figures, and `grid.py`, which picks the digits of a program's grid |

## Randomness

A prover keys its masks and salts with 32 bytes from the system, the file that `SECRET` names and a digest of its inputs. The toy runs use a fixed test secret, and `SEED` fixes only the choices of the cheating provers. The test blocks are drawn with fixed seeds.

## Test switches

The cheating provers share their code with the honest one, and are selected by `Cheat::mode`. The switches `FIXC`, `MOFF` and `JDEL` exist only in `terminal-toy` and `terminal-toy-hooks`. The binary `terminal-nochild` loads a program without opening its child's digest. `TDEL` and `DEL` delete a check, as a control, only in the binaries whose names end in `-hooks`. `terminal/base.h` describes the terminal's switches. The environment variables `CHK`, `VERB` and `COUNT` print diagnostics, and `MORE` adds the cheats on the last layer's cap and on the sponge's frame.
