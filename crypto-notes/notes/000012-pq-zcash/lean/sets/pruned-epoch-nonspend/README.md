# Non-spend over pruned epochs

Lean for [Proving non-spend over pruned epochs without a proving service](../../../notes/sets/pruned-epoch-nonspend.md). The three subfolders build separately. In the sources a *file* is the set of words behind an epoch tree (in `two-sizes`, a circuit file).

Part (a) of the page's main theorem and the capacity in part (b) are in the shared trees: `history_extract` and `imageBase_endK` are in [shared/tower-history](../../shared/tower-history/), and `cap_table` is in [shared/recursive-ledger](../../shared/recursive-ledger/).

## filing-rules

Sections 2 and 3, in core Lean. A validator is a state machine that accepts actions and closes sets. Trees and records are those of section 3, hashed on 167 bytes by TurboSHAKE128 as [note 000014](../../../../000014-standards/) defines it. Everything here is proved outright, and the kernel also evaluates the examples.

| Claim | Theorems |
| --- | --- |
| The machine is the page's rule | `oneWord_step`, `twoWord_step`, `oneWord_file`, `twoWord_file` |
| Both rules meet `Rule.OK`, and every run keeps `Inv` | `oneWordOn_ok`, `oneWord_ok`, `twoWord_ok`, `inv_run` |
| Theorem 1(i) | `oneWord_double_spend`, `twoWord_double_spend` |
| Lemma 3 | `run_sound`, `oneWord_owed`, `twoWord_owed`, `read_complete` |
| Theorem 1(ii) | `accept`, `file_shown` |
| Theorem 1(iii) | `read_complete`, `first_spend`, `runOf_size`, `level_le` |
| Theorem 1(iv) | `tracks_sound`, `tracks_decides`, `oneWord_window` |
| Theorem 1(v) | `oneWord_life`, `twoWord_life`, `oneWord_lag`, `twoWord_lag` |
| A change of lag | `lagChange_ok`, `lagChange_agree`, `upgrade`, `oneWord_second_spend` |
| Theorem 2(1) to (3), in the lookup model with deterministic public schedules | `heal_ge`, `long_life_lag_zero`, `two_words`, `reads_ge`, `reads_year` |
| Both rules fit the lookup model | `oneWord_look`, `twoWord_look`, `oneWord_far`, `twoWord_far` |

The double-spend theorems hold for up to $2^{24}$ records. They name an input among the second spend's reads that hashes to 0, or collides with a different input among the validators' calls.

`turbo_rfc` checks the hash against test vectors of RFC 9861, and `record_vectors` checks records against [the code's](../../../code/sets/pruned-epoch-nonspend/files/record_vectors.out). `old_note` spends a note of any age below $2^{24}$ epochs, on a chain of empty blocks, if none of its nullifiers is 0 or all ones. `oneWord_sample` and `twoWord_sample` run chains at $E=4096$ and $L=512$, on which fresh notes pass and spent ones do not. In `oneWord_mutants` and `twoWord_mutants`, a rule that forgets earlier, lets versions live longer or owes fewer reads lets a note be spent twice. In `record_mutants`, so does a record that leaves $f$ or $\mathrm{lo}$ out of its hash. `PageParameters` shows, at $E=4096$, that the hypotheses of `first_spend`, `tracks_sound`, `upgrade` and the lower bounds can all be met.

## instances

`full_table` applies `cap_table` with the real hashes, and proves each of its hypotheses on the way: four notes from epoch 0, 1,023 epochs at lag 512, and 4,096 rows. The chain is accepted, and the table carries the history's root, passes the tests of $V$ for all four notes and meets the constraints that `end_bytes` assumes. The kernel computes the 4,092 nullifiers, in about five minutes.

The shared ledger hashes its trees with the permutation of FIPS 202, and its theorem `p12_eq` shows that this is TurboSHAKE128 on padded blocks. `hash_vectors` checks it and BLAKE3 against published vectors, and `ledger_records` checks its records against the code's.

`ToyChainReceipts` is a compiled program. It runs the shared ledger's session model, that of `ReadSession.safeK` and `ReadSession.scanK`, on a toy chain with epochs of four blocks, against true servers, a liar and a reorganization.

## two-sizes

The child at 4,096 rows beside the one at 16,384 rows (section 4). One ideal cipher answers the reserved calls of both.

- `child_extract`, `run_one`, `got_one`: a witness for the smaller child has one accepted transcript, with one erasure decoding, except with probability at most $T2^{-140}+T^2/2^{257}$ after $T$ classical queries, up to a factor $1+2^{-256}$.
- `mca_hcShort`: mutual correlated agreement at the three levels, with agreements 217,727, 35,734 and 5,800. Given that, `list30` says that at most 30 tables are near the first commitment.
- `epoch_know`: each value proof may use either size. After $T$ classical queries, extraction fails with probability at most $T(2^{-140}+2^{-160})+T^2/2^{256}$, up to a factor $1+2^{-256}$. Otherwise, given witnesses for an accepted chain on which no transparent input or mint recurs, values balance and no note is spent twice, or a finder returns a collision or a preimage of 0 of TurboSHAKE128 or BLAKE3 among listed calls.

The bound says something up to about $2^{128}$ queries. The rule is the one-word rule, the epoch length, the lag and the chain id are fixed, and the decoder is a relation with no program or cost. `child_extract` and `epoch_know` take Boolean tests of the circuit files as hypotheses, and we trust compiled code to run them. [These tests pass](../../../code/sets/pruned-epoch-nonspend/value/checks.out) on files for both sizes.
