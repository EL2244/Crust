# attacks-pingo

The attacks in this folder target [Pingo](../../../ideas/test-hidden/pingo.md), [its forms with helpers](../../../ideas/test-hidden/pingo-wider-check.md) and [Ogive](../../../ideas/test-hidden/ogive.md). They are run on the crates that implement these designs ([shared](../../glaze/shared), [helped](../../glaze/helped), [ogive](../../ogive)), at the sizes of ML-DSA-65.

Each attack either:

- drops one rule of a specification, or
- leaves the model a proof is stated in: a process is copied, bytes repeat, a step faults, or more than $`f`$ stores are read.

For each attack there is a control in which the same move fails.

## Assumptions

The coordinator is corrupt and reads the messages and the stores of corrupt parties. Honest state can be read only by a judge.

A copy is a new process that starts from the old bytes and the recorded requests.

A forgery is an unapproved message, signed from $`\mathbf{s}_1`$ and the public key, that the stock verifiers accept.

Keys are dealt in all attacks but those on key generation and a few on helpers. The real engine draws the coins in any attack that names no dealer.

## Running the attacks

From `code`:

    cargo test -p attacks-pingo                              # the short attacks, about five minutes on eight cores
    bash experiments/attacks-pingo/plays.sh [NAME]           # the long ones too, against outputs/NAME.out
    python3 tools/variants.py experiments/attacks-pingo      # the dropped rules, against variants/NAME.out

A variant edits a few lines of a crate inside a copy of the workspace and runs one attack twice: on the crate as built, and on the edited one. Each file of long regressions needs 17 to 64 core-minutes.

`tests/ogive.rs` compiles the source of Ogive the same way its unit tests do, in order to reach the switches that drop Ogive's rules.

The six scripts `attacks-pingo-*.py` in [calc/security](../../calc/security) have three jobs:

- extending the counts to a forgery in models;
- running the coverings;
- working out what searches by lists cost.

## Pingo: dropped rules

For the tables below, the control column states the setting in which the same move fails.

| Rule dropped | Outcome | Control | File |
|-|-|-|-|
| the test of $`e_0`$; (R10) | a radius of 55.7 is proved; sent scores move; 9 of 9 and 6 of 6 false calls sign | all rules; (R1) dropped | [false_scores](tests/false_scores.rs) |
| exact lengths; two streams for key and blind; one leaf | 12 of 12 and 6 of 6 false scores sign; 118 of 119 calls on a second leaf sign, and high scores come twice as often | as built, none | [false_scores](tests/false_scores.rs), [long-words](variants/long-words.toml), [one-label](variants/one-label.toml), [second-leaf](variants/second-leaf.toml) |
| the own score before the window; one encoding; $`f + 1`$ coefficients | calls under the window sign; 8 values of tr pass; the best total of two cheaters rises to 120 units in 1,024 tosses | as built | [session_rules](tests/session_rules.rs), [window-first](variants/window-first.toml), [two-encodings](variants/two-encodings.toml), [five-coefficients](variants/five-coefficients.toml) |
| the target in the engine's last test; one mask for engine and Score | 8 and 7 of 10 blocks sign outside the window | as built, none | [engine_rules](tests/engine_rules.rs), [other-masks](variants/other-masks.toml) |
| Answer reads the view | a second response opens beside a good signer, and 12 of 12 pairs forge if it is idle | as built, none | [plain_copies](tests/plain_copies.rs), [plain-view](variants/plain-view.toml) |
| the own place in the list | three pools of one signer on one name; its rest within 0.30 after 2,000 releases | as built, no further pool | [regress_own_place](tests/regress_own_place.rs), [own_place](variants/own_place.toml) |
| fresh bytes at Commit, bound forms | a repeat at Name gives the key from two signatures | as built; a new request | [bound_pairs](tests/bound_pairs.rs), [no-bytes-at-commit](variants/no-bytes-at-commit.toml) |
| (G6); (G6) on the own cov, or cov in lst; (G7) at the own place | a planted key; a certified key that signs nothing; all sign, on five records, and no certificate verifies | as built, a party refuses, or for lst no certificate verifies | [keys_rules](tests/keys_rules.rs), [keys-own-entry](variants/keys-own-entry.toml), [keys-own-cov](variants/keys-own-cov.toml), [keys-cov-in-list](variants/keys-cov-in-list.toml), [keys-own-opening](variants/keys-own-opening.toml) |
| kid in the approval; did in the approval; lengths of keys | 7 and 6 signatures on four approvals; the same with no approval for the list; a set signs without a party that it names | as built, refused | [keys_rules](tests/keys_rules.rs), [keys-approval-kid](variants/keys-approval-kid.toml), [keys-approval-did](variants/keys-approval-did.toml), [keys-lengths](variants/keys-lengths.toml) |

## Pingo: copies, repeats and faults

| Attack | Outcome | Control | File |
|-|-|-|-|
| all signers are copied after Commit, each form | two public signatures give the key; so does one message with a moved sum; a pass returns at 0.89 to 0.94 | new bytes; one good signer | [plain_copies](tests/plain_copies.rs), [bound_pairs](tests/bound_pairs.rs) |
| one copy at Toss, Commit, Score or Prove, plain form | a true toss for each list; $`\kappa`$ times the latent within about 7% on 300 contents; products and differences of directions | recorded points; covered seeds; other masks | [plain_copies](tests/plain_copies.rs), [plain-masks-by-score](variants/plain-masks-by-score.toml) |
| Name repeats at one signer, plain form | it stops only as a keeper beside a good idle signer; its rest within 0.24 after 2,000 releases | new bytes | [plain_copies](tests/plain_copies.rs), [regress_one_signer](tests/regress_one_signer.rs) |
| Name repeats at all honest signers, each form | the low 12 bits of all coins; a rest within 0.15 after about 2,050 releases | one good signer | [engine_rules](tests/engine_rules.rs), [regress_plain](tests/regress_plain.rs), [regress_bound](tests/regress_bound.rs), [regress_late](tests/regress_late.rs) |
| the own seed, or the last good signer, is read, bound forms | the draws of all attempts; covers and seals open | another seed; before the read | [bound_reads](tests/bound_reads.rs) |
| one fault at a copy, bound forms | the share (Answer), the line of the rest (Commit), a second score or proof, bits of coins | as built | [bound_faults](tests/bound_faults.rs), [faults-at-a-copy](variants/faults-at-a-copy.toml) |
| a wrong inv, $`\varphi`$ or rest at one signer | all calls pass, and 1 to 400 show the direction of the rest | true values | [regress_faults](tests/regress_faults.rs) |
| key generation repeats or is copied | the same key; a planted key; 18 chosen bits of matrix and salt; verdicts of the key check in 10 of 1,200 replays | one good party; no search | [keys_repeats](tests/keys_repeats.rs), [keys_verdicts](tests/keys_verdicts.rs) |
| strings of unused runs, lasting seeds, restored disks | forgeries; lost shares; a second description | new bytes; strings filed under kid | [keys_strings](tests/keys_strings.rs) |

## Pingo: more than f parties, and limits of the key

| Attack | Outcome | Control | File |
|-|-|-|-|
| $`f + 1`$ stores or cheaters at 5 of 7 | all coins, scores and proofs open; any call signs; each rest within 0.09 after 2,000 releases | $`f`$ stores | [regress_stores](tests/regress_stores.rs) |
| $`T'`$ stores; 12 of 19 and 15 of 25; blind writes with loads; planted seeds | forgeries | one store fewer; no write | [keys_stores](tests/keys_stores.rs) |
| a shifted contribution; a second use of lasting keys; a kept approval | a spoiled key or a veto; forgeries; 23 signatures from 24 blocks | no shift; other keys; a spent approval | [keys_limits](tests/keys_limits.rs) |

## Pingo with helpers

| Attack | Outcome | Control | File |
|-|-|-|-|
| the stores of the $`f + 1`$ keepers, on teams | signatures with no approval at $`T_0 = 24`$ and 8 (six teams among 25), 17 and 11 (nine among 19) | one step above each bound | [helped_online](tests/helped_online.rs) |
| $`f + 1`$ stores and recorded releases | on six teams a forgery after 354 releases; on dealt masks $`\kappa`$, entries and coins, and a forgery after 565 to 850 releases among five | $`f`$ stores read nothing | [helped_online](tests/helped_online.rs), [helped_dealt](tests/helped_dealt.rs) |
| Name repeats at one signer, with gates from approvers only | $`\kappa`$ within 2% after 2,000 replays; a hidden piece and a forgery after about 1,950 releases | all rules; new bytes | [helped_online](tests/helped_online.rs) |
| Name and note repeat at one party, dealt masks | $`\kappa`$ from one more link | a new note; new bytes | [helped_dealt](tests/helped_dealt.rs) |
| Name, Roots and Commit repeat at the one honest signer, helpers ahead | each pair of signatures forges | new bytes at any of the three | [helped_ahead](tests/helped_ahead.rs) |
| a false level with its test dropped | public seeds or masks, signatures with no approval, or the key | as built | [helped_level](tests/helped_level.rs), [helped_dealt](tests/helped_dealt.rs), variants helped-seeds-\*, [helped-ahead-low-level](variants/helped-ahead-low-level.toml), [helped-dealt-low-level](variants/helped-dealt-low-level.toml) |
| one false entry of a matrix at a checker | a coefficient of an honest $`\kappa c`$, in a run that fails | as built | [helped_dealt](tests/helped_dealt.rs), [helped-dealt-false-entry](variants/helped-dealt-false-entry.toml) |

## Ogive

| Attack | Outcome | Control | File |
|-|-|-|-|
| the called place in the list; erasure of skipped kits; marks by attempt | forgeries after 44 and 3,753 lists; 10 spent attempts are listed again, and 2 forge | as built, refused | [ogive-called-place](variants/ogive-called-place.toml), [ogive-counter](variants/ogive-counter.toml), [ogive-marks](variants/ogive-marks.toml) |
| pads on rows; pieces in Claim; veils; one key for a stock | tables and hidden counts; the first pass; differences of counts at one copy; $`c`$ times a fixed vector under noise | as built; a fixed guess | [three](tests/ogive/three.rs), [pairs](tests/ogive/pairs.rs) |
| the link string in pads; the own flag | all flags, and a forgery after 5,349 lists; rejected responses leave | as built | [pairs](tests/ogive/pairs.rs) |
| fresh fill; a fixed number of slots; an exact score | the number of passes shows; releases lean | as built | [ogive-fresh-fill](variants/ogive-fresh-fill.toml), [ogive-slots](variants/ogive-slots.toml), [ogive-score](variants/ogive-score.toml) |
| three signers: all repeat their toss bytes, or one source is stuck | forgeries at once, or after 978 lists | new bytes at one holder | [three](tests/ogive/three.rs) |
| three signers: a stored number in the hedge of a toss | on a stuck source, a forgery after 1,304 lists | a stored count, or a stored number of the process | [three](tests/ogive/three.rs) |
| two pairs: the bytes of a pool serve twice, or a pair repeats | 10 of 10 and 9 of 9 forge | new bytes; one party repeats | [pairs](tests/ogive/pairs.rs) |
| a search of labels among three holders; duties and limits | 21 of 21 labels; as the specification says | four holders; one control each | [three](tests/ogive/three.rs), [duties](tests/ogive/duties.rs) |

## Layout

In `src`:

- `keys` and `plain` run key generation and pools, with a recording.
- The least-squares code is in `fit`.

In `tests`:

- `rogue` is the coordinator along with its corrupt signers.
- Shared steps and judges sit in the folders whose names end in `_support`.
- `ogive/solve.rs` computes the hidden piece.

## Limits

No theorem covers any of this. None of the attacks in this folder works when all rules hold and the run stays inside a model.

The regressions on the crates stop at a rest. The models carry on as far as the key.

The counts of releases and lists are those of a solver by least squares and rounding, so they are upper bounds on what an attack needs.

The tests do not exercise faults in the signatures or in ML-KEM during a copied run.
