# Code for merging and cutting proofs

These programs accompany [Merging and cutting proofs at any depth with no random oracle in any circuit](../../../notes/recursion/merging-cutting-proofs.md). They need Python with numpy, and g++. Run each in this folder. The file `NAME.out` holds the output of `NAME`. The prototype of Section 6 is in [`oracle-free-merging`](../oracle-free-merging).

## The numbers

Four scripts evaluate the bound of Theorem 1, for classical attackers and ideal oracles. In their output, "seal" is the final proof.

- `bit_table.py` computes the sizes and round errors of the merge proofs (Appendix A), and the bits of the bound for each length of digest (Section 6). It searches over the extractor's parameters.
- `bit_table_direct.py` recomputes seven settings at 56, 60 and 62 bytes, from rounded errors and fixed parameters, and agrees to within 0.1 bit. It also computes the log's bytes per payment after cuts (Section 5).
- `simple_form.py` computes the bits and the extractor's time for the simplest case of the theorem (Section 1), and two further settings.
- `limits.py` computes the extractor's time in five settings, and the terms that stop the bound short of 128 bits (Section 5).

All but the second import [`shared/merge-bound`](../../shared/merge-bound).

## Small models

Four programs try the steps of the proofs on random samples.

- `read_vote.cpp` runs Read against seven ways of lying, and compares its misses and draws with Lemma 4. Its compile line is at the top.
- `six_rounds.py` runs the six-round merge proof of Section 4 on small fields, with honest and cheating provers.
- `closing_step.py` tests the last step of Theorem 2, the form on bits of Theorem 3 and the decoding of leaves, on small fields. It tests the layout of Keccak in rows, and the running sponge, at full size.
- `extractor_toy.cpp` runs the rewinding extractor on idealized proofs, whose words are single elements of a prime field. `extractor_toy.sh` makes 40,000 runs and three controls, and is slow.

## Reading the extractor's output

The toy's challenges, apart from the point of evaluation, take at most eight values, and most of its settings plant collisions. This makes the rare events of the proof common, so extraction often fails. The test is whether every failure has one of the causes that the proof pays for.

| Column | Meaning |
| --- | --- |
| `fail` | Runs in which the extractor returns no explanation |
| `union` | Runs with a cause that Theorem 1 pays for: a caught or missed item, a failed Fill, or two sets of ports under one digest |
| `viol` | Violations of a step of the proof, such as a failure with no such cause. There are none outside the controls |
| `cap` | Runs in which a tape reaches its limit of 160 probes. These 479 runs are tested only in part |

The later columns count the events and divide measured errors and costs by their bounds. Some of the bounds on costs are tight, so sampling puts a few ratios just above 1. An item is caught for one of three reasons, which the page calls Dev (another message behind a digest), Col (another column) and Bad (a bad challenge). Each control leaves one of them out of the causes, and shows violations as it should.
