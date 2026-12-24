# The cap

A prover and verifier for the cap of [the page on the masked merge tree](../../../../notes/zero-knowledge/masked-merge-tree.md): sixteen rounds, the relation R1–R6, and the batches of four-slot nodes that it wires together. It runs on real group, approval, merge and block proofs from [the logged design's chain](../../../systems/logged-design), at the capacity $K=256$. The groups hide their anchors, as on [the anchor-lifting page](../../../../notes/sets/anchor-lifting.md).

`run.sh` builds everything, makes 910 payments and their trees, and writes the first seven outputs. Then `lift/run.sh`, `item/run.sh` and `formal/run.sh` print the last three. They need g++, AVX-512 with GFNI, VBMI and VPCLMULQDQ, and Python 3 with numpy and pycryptodome.

| Output | What it holds |
|-|-|
| `blocks.out` | The test blocks. Each tree passes R1 and R2 in the clear, as an open cover |
| `test.out` | The checks on tables, 43 false witnesses with the equations that each breaks, changed bodies, stubs and statements, and proofs that break one test or rule of the verifier alone |
| `items.out` | The cap, heads, full items and both nodes as items of block proofs: calls and depths, honest runs, changed bodies and records, false witnesses of groups, and forced proofs |
| `sizes.out` | Rows, body and hash calls of Check, for each block and shape. `../cap_size.py` gives them in closed form |
| `times.out` | Median times in ms on one core of a Xeon 8488C, by stage. `times_8375c.out` is the same on a Xeon 8375C |
| `block.out`, `block_times.out` | Length of the block proof over a cap and its heads, and median times in ms on one core of a Xeon 8488C |
| `lift/run.out`, `item/run.out`, `formal/run.out` | The mechanical checks, below |

| File | What it holds |
|-|-|
| `batch.h`, `world.h`, `world.cpp`, `stored.h` | Batches, headers, records and folds (Section 3), open covers, and the maker of test blocks |
| `layout.h` | Shapes, the rows of cards, contents and octets, and the witness |
| `equations.h`, `late.h` | The static and late equations (Section 5) |
| `folds.h` | The six vectors of a fold, and gradients computed from the validator's fold alone, as a reference |
| `terms.h`, `content_terms.h`, `node_terms.h`, `columns.h`, `gradients.h` | The prover's gradients for the switch rounds. They write a slot's equations as terms and add the children of a batch before contracting |
| `algebra.h`, `sumcheck.h`, `table.h`, `table/` | Grids and polynomials, the masked sumcheck on the node's gates, and the group proof's commitment at 44 columns |
| `cap.h`, `prover.h` | Queries, key points, side rounds, prover and verifier |
| `leaf_tables.cpp` | The chain's library for groups, with one more call that gives the weights of a record's opened columns |
| `tests.h`, `main.cpp` | Tests and timing |
| `lift/patch.py` | The edits that give the chain's group proof, slots and items the port $ca$, the 62-byte digest $d_1$ and the anchor check. They are made on copies in `build/` |
| `item.h`, `item/cap_item.h`, `item/items.cpp`, `items.cpp` | The values that the validator computes for a cap, the cap as an item, and block proofs over lists of items |
| `formal/`, `lift/tables.py`, `item/programs.py`, `item/wires.py` | The programs for the mechanical checks |

## Layout

Cards and contents come in blocks of 64, one to a row of each group. A card takes 13 hash calls and two rows of bits. A content takes two calls and one row, or two rows in shapes with more than 255 cards. Bit vectors for batches have 320 entries, the limit of V10′. The encrypted wiring has 20 bytes for a card and 2 for a content.

## The mechanical checks

`formal/formal.h` replaces field elements by polynomials. The sources that build the equations then run with indeterminates for all challenges, labels, roots and bits of a record, and print their tables. The Python programs compare the tables with the relations of the page, which they state apart from the C++ code. So a comparison that passes holds for all statements, records and challenges of its shape. Each program also runs on planted faults, and must refuse them.

| Check | Checked for all inputs | Tested on samples |
|-|-|-|
| (ML) | `formal/slots.py`: the three conditions of the lemma on folds, for void slots, contents and nodes | `formal/ties.cpp`: the tables equal the node prover's entry by entry, and the lemma's sum equals the validator's fast fold |
| (Rw) | `formal/rw.py`, for six shapes: weights, pads, masks, positions and sizes; the wiring of all hash calls; the logic on bits, by decision diagrams; the late equations; and that the top's slot is a node's slot | `test.out`: honest proofs and false witnesses |
| (Fo) | `formal/slots.py`: a node's equations are the calls and tests of its Check. A content's have as many free symbols as its bodies, and differ from the logged design's only in the call that ends in $d_1$. `item/programs.py`: the block proof's gates are the list in S2, and the rows of both nodes as tops | `formal/ties.cpp`: a node's equations against its Check on random bodies, and the table $U$. `items.out`: both nodes as tops |
| (Lf) | `lift/tables.py`, for $K=128,256,512$: the group's tables differ from the logged design's only in the call for $ca$ and in where $rt$ and $l$ are read, and pass the checks of Lemma S2.1. `item/programs.py`: the 18 types of head, and the rows in which full items differ | `items.out`: octets, false witnesses, heads, full items and the anchor check |
| (It) | `item/programs.py`, for the shape (910, 401): the item's rows are the tests of the cap's Check. Step 0 hashes the whole record from which the item takes its public values | `items.out`: the rows give the verifier's verdict test by test |

The checks trust the compiler, Python, and the routines that `formal.h` replaces: field arithmetic, Lagrange weights and the drawing of challenges. Where a table is compared with the logged design's, they rest on [that design's tests](../../../systems/logged-ledger-theorems-soundness).

## Limits

- All contents of the test blocks prove one payment, each with its own randomness, salt and anchor, and with seven digests of its own. The window holds that payment's root at each anchor in use, and random values elsewhere.
- There is one type of four-slot node and no step in $K$. Statements are given, so no program builds one from a bundle.
- The verifier tests V7′ and V8′ on batches and the shape. It leaves out the rules that need a chain, such as the order of the list and the window's entries.
- Keys and randomness are fixed, and the prover's seed omits the prover's build, which the page's rule for seeds hashes in. The code is not constant-time, and must not be given secrets.
