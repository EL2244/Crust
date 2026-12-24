# Hiding the merge tree behind one masked proof

A prover and verifier, calculations and toys for [the page of that name](../../../notes/zero-knowledge/masked-merge-tree.md). They need Python 3 with numpy, and g++ for the extractor and the grinding rate. Run each program in its own folder with `PYTHONHASHSEED=0`. The file `NAME.out` holds the output of `NAME`.

## The cap

[`cap/`](cap) proves and verifies caps over real group, approval and merge proofs, closes block proofs over them, and runs the five mechanical checks of Section 11. It has its own README.

## Security bounds

`cap_bits.py` evaluates the bound of Theorem M+ for the settings of Section 7, at success 1/2 and 2^-20, with collisions capped at 2^240 and at full widths. It is slow, and takes the names of settings as optional arguments.

`cap_bits_knapsack.py` and `cap_bits_sampled.py` each evaluate some of the settings with a different search over slot sizes and slightly different minor terms. One setting is only in `cap_bits_knapsack.py`: trials at two units, without Lemma T. Where the three overlap, they agree within 0.4 bit.

`eight_sums_draws.py` compares the draws that Read makes with one sum and with eight (Section 9).

## Bytes and work

- `cap_size.py` gives the rows, body and hash calls of a cap in closed form, and compares them with the proofs in `cap/sizes.out`.
- `cap_rows.py` gives the cap's rows, size and hash calls, and the on-chain bytes per payment with and without a cap.
- `cap_tree_bytes.py` gives on-chain bytes by the number of batches, the grinding, and the times of `cap/times.out` by part, beside those of [the design's prototype](../../systems/logged-design/chain/run_times.out).
- `small_form_bytes.py` gives the bytes added by the variants of Section 9 and by 48 columns, and tests which trees fit the four shapes.
- `cap_slot_fit.py` counts the hash calls that a one-slot node needs to check a cap.
- `grind_rate.sh` measures how many nonces a node tries per second. It needs AVX-512.

The size of a block proof comes from [a fit to measured lengths](../../shared/logged-design). The small forms are models: the constants in `small_form_bytes.py` and `cap_slot_fit.py` are assumed inputs, and the first script shifts its hash calls to meet those of `cap_size.py`.

## Toys

The toys use small fields, ideal proofs and ideal oracles. A *control* switches off one rule, to show that the toy notices its absence.

- `switch_rounds.py SEED RUNS` runs the side rounds of Section 5 over GF(2^16), with honest and cheating provers, controls for some of the cheats, and a test of hiding. `switch_small_forms.py SEED RUNS` does the same for the variants of Section 9. The stored outputs are for the arguments `1 60`. In these programs a *tuple* is a batch, and a *row* or *lane* is a node.
- `checks/side_rounds.py` is a shorter model of the side rounds. Its control gives two children the same weight.
- `checks/weight_sum.py` and `checks/need_by_label.py` test the inequality in step 7 of Theorem M+, each on 200,000 random lists of views. The second also shows why step 2 starts from labels.
- `checks/cover_rules.py` tests single rules: time, coverage of groups, reused randomness, a new validator's window test, naming bits and the key points.
- `checks/replay_time.py` checks the inequality of Lemma T, and the votes used for eight sums.

`extractor/run.sh TRIALS` runs a toy extractor against 24 attacker programs, in two variants for the cap and one for a node above it. The stored output is for 50 trials. In this toy, nodes have two slots over bare contents, and caps prove R1–R4 and R6.

Its counters F1 to F9 count violated steps of the argument, and all are 0 when every rule is on. The script then runs sixteen controls, each of which raises a counter. A last control draws the key points before the second challenge, which lifts the rate of escapes from the key reader above its bound. The script keeps only the counters. Run directly, the program also prints counts of events and their ratios to the bounds.
