# attacks-yedoma

The attacks in this crate target [Yedoma](../../yedoma) and [the seed-based preprocessing](../../seed-engine), and they run against this repository's crates with keys at full size. For an attack on secrecy to succeed, it must either step outside the security model (a cloned process, a repetition of random bytes, a later read of stored state, or a caller that breaks its obligations) or be run against a crate that has had one of its rules taken out. [The analysis of randomness](../../../security/randomness-seeds.md) and [the list of attacks](../../../security/attacks.md) set out these steps and rules.

## Threat model

- A clone, called a copy in the tables, means a fresh process launched on the old bytes and the recorded requests. The coordinator is malicious. Unless a row of the table says otherwise, f key holders are corrupt.
- An attack has access to messages, public values and the state of corrupt parties. A checker tests its output against the true values. A key is treated as recovered only if a signature it makes on a fresh message is accepted by three unaltered verifiers.
- When an attack needs some attempt to end in a particular way, the checker picks the message. This is a shortcut for retrying over further attempts.
- `Share::forge` simulates a second admission of keys, which is not something the crate provides. The models of owners, key recipients, clearances and host files are simple, and they work on real reports, strings and signatures.

## Running the tests

In `code/`, run:

```
cargo test -p attacks-yedoma -- --nocapture
cargo test -p attacks-yedoma -- --ignored --nocapture
python3 tools/variants.py experiments/attacks-yedoma
```

Each attack writes its outcome on one line. With the crates as built, a test fails if the outcome is anything else. On four cores, each of the three ignored tests runs for one to eight minutes. The last command deletes a rule, or a group of rules that a file names together, in a copy of the crates (`variants/NAME.toml`), then checks both runs against `variants/NAME.out`.

## Layout

- `tests/kit`: setups, key generations and batches together with their records; fresh processes on old bytes; the checker.
- `tests/resume`, `tests/keys/again.rs` and `tests/runs`: clones replaying batches, key generation and signing runs.
- `tests/reader` and `tests/strangers`: what stores, seeds and records let one reconstruct.
- `tests/bits` and `tests/keys/algebra.rs`: linear systems.

## Results

A row lists an attack, what it gains, the rule or condition that makes the same attack fail, and the test that runs it.

### Setup and key generation

| Attack | Result | The same attack fails with | Test |
|-|-|-|-|
| All holders repeat all bytes | the same stores and key, also sealed | new bytes | [whole.rs](tests/whole.rs) |
| An old name is replayed at one holder | its messages, share and items come again | new bytes; a new request | [keys/names.rs](tests/keys/names.rs) |
| A false rho on a [panel](../../../security/randomness-seeds.md#model-and-terms) filled by cheaters and a copy | key after 3, 4, 5, 8 and 15 resumptions among 3, 4 (slots), 5, 9 and 17 | seals; a good holder in each panel | [keys/panels.rs](tests/keys/panels.rs) |
| The same with false cubes | key after 1, 3, 6 and 13 among 3, 5, 9 and 17 | seals | [keys/panels.rs](tests/keys/panels.rs) |
| A changed reply to kept squares, all copied | key after one resumption | one good holder, unless pads read no view | [keys/panels.rs](tests/keys/panels.rs), [keys-view](variants/keys-view.out) |
| Packed cubes among four | key from three holders that are corrupt or copied | all seals | [keys/panels.rs](tests/keys/panels.rs), [keys-seals](variants/keys-seals.out) |
| Notes and lists of the link among five, no panel | key after 62 resumptions, or 28 with the last list, on 5 of 15 choices | sealed notes | [keys/link.rs](tests/keys/link.rs), [keys-seals](variants/keys-seals.out) |
| A copy in a set-up | a second value of a seed in 6 of 6, 22 of 30 and 80 of 140 choices | 2f + 2 holders | [keys/stores.rs](tests/keys/stores.rs) |
| Two stores under one salt | key in 36 of 36 choices | the print | [keys/stores.rs](tests/keys/stores.rs), [keys-print](variants/keys-print.out) |
| Two holders on two values of a seed | all pass Join, and no points fit | the echo in Join | [keys/stores.rs](tests/keys/stores.rs), [keys-echo](variants/keys-echo.out) |
| A source restarts under raw salts | a store, then the key | hashed salts | [retired.rs](tests/retired.rs), [raw-salts](variants/raw-salts.out) |
| Supplied bytes at two holders, coins with no secret | key | coins as built | [retired.rs](tests/retired.rs), [coins-without-seed](variants/coins-without-seed.out), [coins-without-secret](variants/coins-without-secret.out) |

### Batches

| Attack | Result | The same attack fails with | Test |
|-|-|-|-|
| A copy of a leader is told empty tops | key from one resumption and one release, among 3, 5 and 7 | f - 1 cheaters; seals beside a good guard | [batches.rs](tests/batches.rs) |
| Cheaters and a copy fill the panel of D' among nine | the same | a good party on the panel; seals | [batches.rs](tests/batches.rs) |
| All copied, none corrupt | key from two resumptions and one release | one good party | [batches.rs](tests/batches.rs) |
| A copy runs ahead and opens the first coin | false masks pass, and 13 of 15 refused responses leave | a good party on the panel; seals | [batches.rs](tests/batches.rs) |
| A copy of a dealer is told a shifted D', no cheater | 1,536 numbers after five resumptions | seals | [link.rs](tests/link.rs) |
| It is told other first coins; other second coins | nine numbers for each resumption; about 500 bits for each | seals | [link.rs](tests/link.rs) |
| Cheaters and a copy that fill no panel among nine | key after 9 releases, or after one on a batch of nine attempts | cheaters alone | [link.rs](tests/link.rs) |
| Open on two views | 250 left factors after one resumption | a good party on the panel; seals | [engine.rs](tests/engine.rs) |
| The first coin opens beside a reply that factors read | 40 false ties of 40 pass, with no cheater | the coin after this reply | [engine.rs](tests/engine.rs), [early-weights](variants/early-weights.out) |
| A name reads no last digest of carried wires | half of 512 claims are false, and all pass | the last digest | [engine.rs](tests/engine.rs) |
| A program reads a lasting wire at an open place, and one reply is shifted | 16 of 16 values of the wire, with no cheater | a loose place | [lasting.rs](tests/lasting.rs) |

### Signing runs and counters

| Attack | Result | The same attack fails with | Test |
|-|-|-|-|
| A second run on a fixed set, all but one copied | nothing; the key if all are copied | one good party, among 3 to 13 | [runs.rs](tests/runs.rs) |
| All start again on old bytes, two signatures | key to anyone, from 47 pairs among 51 and 50 signatures; also sealed and on slots | new bytes | [runs.rs](tests/runs.rs) |
| All copied, replies to Fetch, one approved message | key after 54 resumptions, 20 on all parts, or one on 20 attempts | pads toward one good party | [runs.rs](tests/runs.rs) |
| Top from the approvers, one copied | all of w_1, and then another message signs | no copy; Top from all | [runs.rs](tests/runs.rs) |
| A birthday search on such a Top, with short challenges | a forgery after 6,836 and 114,069 messages at 24 and 32 bits | no copy; Top from all | [counts.rs](tests/counts.rs), [challenges-of-24-bits](variants/challenges-of-24-bits.out), [challenges-of-32-bits](variants/challenges-of-32-bits.out) |
| A tag before the start of a run | all of w_1, and then another message signs | the tag after the start | [counts.rs](tests/counts.rs), [tags-ahead](variants/tags-ahead.out), [top-under-seal](variants/top-under-seal.out) |
| Two free online sets | key at 3 of 4 and 5 of 6 | one copy less | [runs.rs](tests/runs.rs) |
| A gate that is marked at Low | the low part of a refused attempt on 384 and 216 places | a mark at Verdict; the seal on Low | [runs.rs](tests/runs.rs), [gate-at-verdict](variants/gate-at-verdict.out) |
| A packed Fetch, one copy joins two groups | key after 368 attempts among 7 and 180 among 13 | no copy; the seal on Fetch | [packed.rs](tests/packed.rs), [fetch-unsealed](variants/fetch-unsealed.out) |
| Sums of Shift, sealed, three copies and one later read among four | key after 256 resumptions | no read | [packed.rs](tests/packed.rs) |
| A source repeats in one process, plain form | the old batch again, and the key: on two values in turn, or on a constant value with no test of the last salt | a constant value under this test | [counts.rs](tests/counts.rs), [last-salt](variants/last-salt.out) |
| A constant source, sealed, with no count or a load that counts anew | the old batch again, and the key | the count | [counts.rs](tests/counts.rs), [count-of-salts](variants/count-of-salts.out), [load-counts-anew](variants/load-counts-anew.out) |
| A second reading or set-up in one process | key, by a false rho | numbers for both | [counts.rs](tests/counts.rs), [numbers-of-readings](variants/numbers-of-readings.out), [numbers-and-held-names](variants/numbers-and-held-names.out) |
| The coordinator alone, under all rules | attempts, parts and gates are spent unseen; one holder passes key generation | true replies | [runs.rs](tests/runs.rs) |

### Later reads of stored state

| Attack | Result | The same attack fails with | Test |
|-|-|-|-|
| f + 1 old stores and the record | a generated key; an imported one after one signature | f stores | [retired.rs](tests/retired.rs) |
| f stores and two ML-KEM seeds, one of the maker | key | one seed; none of the maker | [retired.rs](tests/retired.rs) |
| f + 1 ML-KEM seeds and known bytes | key; sealed, only with the lasting keys | f seeds; no bytes | [retired.rs](tests/retired.rs) |
| All N ML-KEM seeds, and no store | key | N - 1 seeds | [retired.rs](tests/retired.rs) |
| An ML-KEM seed that was read serves a later set-up, beside f cheaters among five | all seeds | a new key for this holder | [retired.rs](tests/retired.rs) |
| The lasting key of a holder | its private values; with its shares, its own keys | the key of another holder | [retired.rs](tests/retired.rs) |
| A start on a disk from before a deal or a batch | an old string gives the keys; the recorded request passes on repeated bytes | the list of names as it stands; new bytes | [retired.rs](tests/retired.rs) |
| Reads in two epochs | key, if stores, shares, items or ML-KEM keys stay | all replaced and erased | [retired.rs](tests/retired.rs) |
| A second use of the ML-KEM keys | all pair keys and seeds, and the key | keys of its own | [retired.rs](tests/retired.rs) |
| The 64 bytes of a dealer | each key on its set-up | other bytes | [retired.rs](tests/retired.rs) |
| Sealed key generation, copies and a later read of the good guards | key | one copy less; no read | [retired.rs](tests/retired.rs) |

### Second committees, dealers and imported keys

| Attack | Result | The same attack fails with | Test |
|-|-|-|-|
| f + 1 holders in set-ups among strangers | key after three attempts each, with no approval | one admission; the own digest | [strangers.rs](tests/strangers.rs), [holders-digest](variants/holders-digest.out) |
| A second dealer copies a name, or comes first or later | the points of a helper, then the key | the digest; the formed name; a test of the origin | [strangers.rs](tests/strangers.rs), [keys-by-name](variants/keys-by-name.out), [dealt-name-told](variants/dealt-name-told.out), [keys-by-told-name](variants/keys-by-told-name.out) |
| A slip of a dealer or owner, and a retry | key | a new deal or split | [strangers.rs](tests/strangers.rs), [strangers_records.rs](tests/strangers_records.rs) |
| Torn strings of a dealer | key | the digest at the end; the clearance | [strangers.rs](tests/strangers.rs), [dealt-string-digest](variants/dealt-string-digest.out) |
| Blind writes to a store, with loads | 32 bytes in about 4,000 loads, then the key, also under a tag | a stop at a refusal; encrypted bytes | [strangers.rs](tests/strangers.rs) |
| A writer puts false keys and a false share in a store | they load with an equal report, and signing fails | a tag; the true share | [strangers.rs](tests/strangers.rs), [keys-by-name](variants/keys-by-name.out) |
| Reports with fields untested | a key of strangers, cheaters, a dealer or an owner is taken | all fields | [strangers_records.rs](tests/strangers_records.rs) |
| A false string or a second record | signing fails; an approval serves another record | the owner from the link; filing by kid | [strangers_records.rs](tests/strangers_records.rs) |
| Late words to erase, late reports | the key is lost | the kid in the word; no erasure on a dead split | [strangers_records.rs](tests/strangers_records.rs) |
| Another rho under one kid at all hosts | key after 53,673 attempts, or 6,887 with a long t_0 | one holder on the true group | [strangers_rho.rs](tests/strangers_rho.rs) |
| A wire of bits in another slot | all bits, on up to eight lanes | its own slot | [strangers_slot.rs](tests/strangers_slot.rs) |
| A cheater holds the imported string of another number, with no trial | nothing: check 1 refuses its point before Low | | [swapped.rs](tests/swapped.rs) |

## Limits

- An attack that fails shows only that this particular attack fails.
- Counts come from solving linear systems on fixed seeds, and are upper bounds.
- Most attacks run among 3 to 9 holders, and a few among 13, 17 or 25.
