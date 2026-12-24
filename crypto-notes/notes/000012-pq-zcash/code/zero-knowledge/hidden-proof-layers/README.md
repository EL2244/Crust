# Code for hidden proof layers

This folder goes with [Hidden proof layers that add no random-oracle heuristic](../../../notes/zero-knowledge/hidden-proof-layers.md). It holds the prototype of the tagged block proof, the scripts behind the page's bounds, and some small simulations.

## The prototype

`bash build.sh` compiles the programs into `bin/`. It needs GCC and AVX-512 with GFNI and VPCLMULQDQ (the two AVX2 builds only check proofs), and uses `terminal-layers`, `terminal-common` and `proof-node` from `../../shared`.

- `terminal/` has the prover, the verifier and the loader of circuit files. Matched tags are in `tags.h`. `tag_reader.h` has the reader, the collision-finding reduction and Get, the procedure of Lemma 7 that reads a rectangle of a hidden table from many reruns. The mechanical check of hypothesis (G) and the cheating provers are in `cheats.h`. `hash_vectors.py` compares the hidden layers' hash with SHAKE256.
- `bin/compile-batch` writes layer 0's program, with the forms that make up the tagged vector.
- `shapes/` has the parameters of the layers and tags. `first-slots-1024` is the page's plain parameter set, for a block that uses a batch's slots in their order, and the twelve-round file is for the variant on TurboSHAKE256.

`blocks.sh DIR part..` runs on blocks of wallet proofs. `DIR` is the folder that [the untagged terminal's README](../../short-proofs/recursive-backend-block-proof/README.md#blocks) describes, and the head of the script lists the parts. Sizes and times are in `blocks-times.out`, from twelve cores of a Xeon Platinum 8375C, with checks on one core. The check of (G), the reader, the cheating provers, the controls, the weakened parameter files of `terminal/hostile_files.py` and the reduction are in `blocks-tests.out`.

`toy.sh` runs on a toy program of four hash calls with insecure parameters. It tests the reader on thinned logs, the cheating provers with all checks in place and with single checks deleted, the ranks of the masks, the reduction and Get. Deletion 29 swaps the weights of two clients, so it refuses the honest proof and accepts swapped images. The toy can shorten its digests to 8 or 16 bits, so that the reduction has a collision to find. Masked runs use system randomness, so the reason for a refusal ("no nonce" or "positions differ") can differ from the stored `toy.out`.

In `toy.out`, a tampered run counts as "false" if the change falsified something, and as "untouched" if it had no effect or left a valid witness. A line with "0 of 0 false" therefore tests nothing on this toy.

The reader interpolates the last layer's table without correcting errors. Nothing is constant-time, and secrets are not wiped.

## Bounds

`bounds/run.sh` reads `shapes/` and writes the `.out` files beside it: the table of layers, the errors of the projected-quotient test, the tag levels (Lemmas 3 and 4, and the constant in Lemma 7), the worst round of each parameter set, the reruns that Theorems 6 and 8 charge (`reruns.out`), and the bits of Section 6 with the page's constants. It also evaluates the pooling bound of Appendix B, on three samples and on the parameters in `../../short-proofs/recursive-backend-block-proof`. For the staggered last layers, `round_errors.py` uses a quicker bound. `staggered.out` confirms their 132 bits by Theorem 5 of the staggered test, with the program in `../../short-proofs/projected-quotient-staggered`. The layers that pass go to `terminal/staggered_table.h`, and the loader refuses any other.

## Simulations

Each file in `toys/` has its output beside it.

- `matched_tags.py` simulates the counting in Lemma 3, and shows what a cheater gains if the digests are not absorbed.
- `rare_tags_and_races.py` does the same for a simpler scheme that asks for rare tags, and then simulates the references of Theorem 6.
- `rounds_and_lines.py` counts the bad challenges of a merged sumcheck round, and runs Get against five cheaters. The mean numbers of draws are sampled, so one that sits at its bound can come out slightly above it.
- `linked_tags.py` tries a variant with linked levels, which the prototype does not use. Its mask test passes when the two ranks in a pair are equal. The run with a block of 32 pads is a control: it has too few pads, and fails.
- `tag_shapes.py words mask budget` searches for tag levels with few bytes, under chosen relative costs. `tag_shapes.out` shows the arguments of each run.
- `tag_reference.cpp`, built as `bin/tag-reference`, is a tag encoder and reader that needs only PCLMUL.

## Names in the code

| In the code | On the page |
| --- | --- |
| terminal; node layer | the layered block proof; layer 0 |
| Johnson level, deep level | the two levels of layer 0 |
| image | the circuit files, or in layer 0 the tagged vector $f_1$ |
| shape, format | parameters, parameter set |
| client | a batch |
| strings | targets |
| hidden word; unit | long message; opening (in `units.h`, a group of hash calls) |
| finder; draw | the reduction; a rerun, or a challenge |
| census | the mechanical check of (G) |

Environment variables drive the tests. `MOFF` turns off one mask or deletes one check, as listed in `base.h` and `cheats.h`. `CHK` makes the prover check and print its intermediate claims. `SECRET` names the 32-byte key file for the masks, and `SEED` seeds the cheating provers.
