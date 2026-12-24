# attacks-earned

## Overview

This crate collects attacks on [Rime on a ramp](../../../specs/rime-wider.md) and [Rime with earned responses](../../../specs/rime-earned.md). The code they run against is [rime-wider](../../rime-wider) and [rime-earned](../../rime-earned), and for some of them [all-live](../../all-live), which the first is layered on. Each attack makes one departure: it violates a caller obligation, drops a protocol rule or injects a fault. Its control performs the same move with the obligation honoured, the rule present or memory undamaged. Any key an attack recovers is used to sign a message that no party approved, and three standard verifiers check the resulting signature. Recovered shares and seeds are compared with their true values.

## Assumptions

The honest parties execute the steps as the crates implement them, with ML-DSA-65 or ML-DSA-87 parameters and with real ML-KEM-1024 and cSHAKE256. Randomness reaches each crate as an argument, so running a crate a second time on the same bytes and requests is a copy of a process. Messages and the stored state of corrupt parties are readable by the adversary, as is one further value that the attack at hand names. Hosts are small models written into the tests. Attacks on the ramp variant compile the rime-wider source as part of the test, opening its internal calls to corrupt parties and to the judge. The rest of the attacks work through the crates' test features.

## Running the tests

    cargo test -p attacks-earned
    cargo test -p attacks-earned -- --ignored              # long counts, up to fifteen minutes each on four cores
    python3 tools/variants.py experiments/attacks-earned   # from the folder code: dropped rules and faults

The seeds are all fixed. An attack's outcome is printed and compared with an expected line, which is stored in the test, in `results`, or, for attacks that edit a crate, in `variants`. Each variant opens with a header naming the rule it drops or the fault it injects. The files `results/earned-responses-*.txt` record what the ignored tests of copies, masks and pieces print.

## Test index

| Tests | Attacks | Variants |
|-|-|-|
| `ramp_above` | fewer than T stores take the key from the record: 12 at 13 of 19, 15 at 17 of 25, and the sets that lack no piece or one on the family | |
| `ramp_keys` | repeated and copied runs of key generation, a planted key, a rushing cheater, a spoiled key, the veto, stalls and lost shares | ramp-keys-\* |
| `ramp_reads` | recordings with later keys, replayed and copied ciphertexts, a dealer's bytes, false records and a second dealer | ramp-reads-seal |
| `ramp_sessions_copies`, `_bound` | repeated bytes, snapshots and restores in plain and in bound sessions, a later fall, a copy on another build | ramp-sessions-mask-\*, ramp-sessions-commit-bytes, ramp-sessions-offer-name, ramp-sessions-copy-build |
| `ramp_sessions_leaks`, `_duties` | accept bits of one snapshot, reused nonces, unequal builds, known bytes, approvals, names and heads | ramp-sessions-one-\*, ramp-sessions-own-key, ramp-sessions-run-seed |
| `earned_responses_copies`, `_starts` | one copy between Commit and Reveal, and equal bytes, dates and names | earned-responses-date, earned-responses-made, earned-responses-names, earned-responses-wait |
| `earned_responses_masks`, `_pieces` | a leaked pair key, responses with no mask, a false weight and a changed share | earned-responses-weight |
| `earned_responses_approvals`, `_stalls` | what one approval gives, copied credits, T stores, a dealer's seed, stalls and spent credit | earned-responses-accounts, earned-responses-ration |
| `earned_keys_veto`, `_twins`, `_seed` | false points and openings, the trial, twins and replays of runs, a lasting seed with a recording | |
| `earned_keys_deal`, `_marks` | slips and searches of a dealer, old asks, blind writes under repeated starts | earned-keys-\* |
| `earned_faults_sessions` | a skipped nonce, flipped bits in a place, an address, the matrix, a credit or a set, and each guard dropped | earned-faults-\*, except the two below |
| `earned_faults_runs`, `_groups` | zeros in runs and deals, a piece left out, marks passed, faults in a key check | earned-faults-in-runs, earned-faults-on-groups |
| `side_all_live_*` | the all-live signer: deals, seals, approvals, repeats and leaks | side-all-live-\* |
| `side_counts_poor_file` | a file that passes Rate on nearly all seeds and wastes 5 to 22% of attempts and 10 to 20% of responses in nine runs, with standard errors of 3 to 7 points | |

`src/algebra.rs` performs division in the ring, solves linear systems and signs using the first part of a key. `tests/algebra.rs` exercises it on standard keys. The drivers and the judge are in `tests/common`.

## Verification

This crate comes with no theorem. A successful attack makes plain what its rule or caller obligation protects against. A failed control makes plain that the same move gets nowhere when the obligation is honoured, the rule present or memory undamaged.

## Limitations

Most attacks are run at 7 of 10 or 3 of 5, using the parameter rows for tests with short key checks. Counts of releases or sessions are what these solvers need; none is a lower bound. Where a count exceeds about ten thousand sessions, it is obtained from a rule satisfied by two shorter runs, and its result line says so. Stored result lines are matched exactly, so editing a hash label in a crate changes them.
