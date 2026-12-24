# Code for "What two masked proofs hide: completeness, late queries and inverse queries"

These programs go with [the page](../../../notes/zero-knowledge/masked-proof-hiding-completeness.md). They need Python with numpy. Run them in this folder. A file `NAME.out` holds the output of `NAME.py`.

| Program | What it does |
|-|-|
| `top_steps.py` | Runs a toy block proof, from step 1 to the word e₀ of step 8. It checks completeness, and counts the words that move when one mask is flipped |
| `mask_classes.py` | Redraws whole classes of masks in the same toy, and checks that the words of steps 1 to 4 use each pad once |
| `format_sizes.py` | Counts segments and pads in the seven formats of Part 4, and the codimension in the proof of Proposition 9(b) of the main page. The shape of the clients' program and each format's k, n and t are its inputs |
| `backward_rule.py` | Tests the simulator's rule for inverse queries, from Part 3. On tiny tables, it computes the best classical advantage exactly, and compares it with the sum of the rule's two errors |

The toy works over GF(2^16), with four layers, two clients and eight wallet proofs. In runs with an odd seed, the completeness test and `mask_classes.py` set about a quarter of the challenges to 0 or 1.

Moved words are counted by step. The label `s1` covers steps 1 and 2, and `s3` to `s8` are the padded words of the later steps. The labels `ab`, `S` and `e0` are the words sent without pads. The variant `nocut` lets step 6 read masks at an unused index, which Part 1 forbids: flips at pad and ring places then move words of step 6. Runs marked `zero 1` use the zero table, which is not a valid input, so they are expected to fail the completeness check.

In the code, as in the Lean, the *top* is the block proof and *coins* are challenges.
