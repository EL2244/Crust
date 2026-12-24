# attacks-gyre-helped

This crate collects attacks on [helped Gyre](../../../specs/gyre-helped.md), each run through the calls of [gyre-helped](../../gyre-helped). Each attack drops one protocol rule, violates one duty of a host, or brings in one event that the model excludes. Its control makes the same move while all rules hold, or in the absence of the event. When an attack recovers a key, it signs an unapproved message under that key, and unmodified verifiers check the signature.

To drop a rule implemented inside gyre-helped, a file in `variants` makes a change of a few lines. [tools/variants.py](../../tools/variants.py) takes a copy of the source, runs the same test on it once as built and once with the change applied, and compares the two outcomes with those recorded.

## Assumptions

The adversary controls the coordinator. Each file opens with a header that states the corrupt parties, the adversary's move and which parts are ideal. An attack sees messages and the keys of corrupt parties. The only users of values held by honest parties are the setup and the judge. Sizes match ML-DSA-65 everywhere but in `group_counts`. Key generation, hand-off and signing use the crate's code. The crate makes the batches too, except for attacks that need a hundred or more attempts and leave the batches untouched. For those, a dealer prepares them.

## Running the tests

    cargo test -p attacks-gyre-helped
    python3 tools/variants.py experiments/attacks-gyre-helped   # from the folder code

Seeds are fixed. Each test records how its attacks turn out as built, and each `variants/NAME.out` records both outcomes, or only one where the variant file makes no change (the three such files are keygen-copy, keygen-records and keygen-seeds). The variants `fresh-lock-seed-long` and `pin-no-t-long` take 10 and 17 core-minutes or so, and the rest about 35 in total. Six tests are ignored by default. The variants run four of them, and the ones in `group_counts` and `void_lanes` take about twelve and seven minutes.

## Tests and rules

| Tests | Rule, duty or event | Outcome without the rule, or with the event | Variants |
|-|-|-|-|
| `false_bits` | own points in the last opening; the last echo; roots computed by each helper | the key from one attempt, to the coordinator alone | own-points-last, last-echo, named-roots |
| | own points in the opening of a coin | the check still refuses | own-points-coins |
| `split_coins` | the echo before the last opening; with it, the echoes before coins; these alone | up to 256 equations on $`\mathbf{s}_1`$; the key at 82 helpers; refused | echo-before-last-opening, echoes-before-openings, echoes-before-coins |
| `late_dealer` | the echo after the check's dealings | 6 of the 16 values of a coin are chosen, and no false show passes | echo-after-dealings |
| `named_signs` | signs computed by each helper | each pass shows sides of $`c\mathbf{s}_2`$ | named-signs |
| `void_lanes` | the mark of a void lane in the label | one bit for each such lane, and the key from 5,180 | void-mark-in-label |
| `group_counts` | the number of groups in the name, under reuse of nonces | $`\mathbf{s}_1`$, in rings of degree 1 to 8 | |
| `hand_off` | a majority of senders, marks, MACs, lists with no repeats, struck nonces, senders among the helpers | the key from one or two attempts | senders-\*, group-spent, take-mac, groups-distinct, nonce-struck |
| `level` | the level in a request, with the sizes that read it; its lower bound; its upper bound | the key in 117 attempts; the same; no hand-off passes | level-\* |
| `range` | values below $`q`$ | the mask opens on a false $`\mathbf{w}_1`$ | value-range |
| `other_key` | a batch serves its own key | the key from 12 passes | sender-kid |
| `keygen_two_keys` | three parts of the test of form | the key in 117 attempts | keygen-level-equals-share, keygen-own-combination, keygen-combination-in-digest |
| `keygen_planted_kid` | a holder forms kid; with it, the test of the shape | a lost record; the share in one attempt | keygen-holder-forms-kid\* |
| `keygen_fresh_keys` | the MAC of the links; its part on keys or on the ciphertext alone | the key with no message; refused | keygen-link-mac\* |
| `keygen_reversed_list` | the list of parties in the name of a run; with it, places in the hashes | refused; the key in 117 attempts | keygen-list-\* |
| `keygen_few_helpers` | $`2h + 1`$ helpers or more | a key of the adversary's choice | keygen-helper-bound |
| `keygen_records` | what a user compares, and how a host files | a key that the adversary holds is taken; a record is lost | keygen-records |
| `keygen_seeds`, `helpers_beyond_bound` | seeds or key files that are read later; hosts with two roles | pair keys, and from $`h + 1`$ helpers the key | keygen-seeds |
| `keygen_copy`, `helper_copy`, `helper_repeats` | a helper is copied, or starts again on an old task and seed | the key | keygen-copy |
| `signer_repeats` | a count of nonces that lags, rolls back or is copied; the count in the nonce; replies and message in the chain | the key; the key; a share | nonce-without-count, pads-\* |
| `lock_seed` | the lock seed hashes the private seed | masks open, lock keys show, and 147,456 attempts give the key | fresh-lock-seed\*, lock-seed-from-caller |
| `stored_key` | nobody else writes the store; a load tests the MAC; the guard keys it | 96 bytes in 10,666 loads, and the key; the key in 1 to 117 attempts; a string that the writer seals loads | store-\* |
| `false_shape`, `false_t` | a key refuses other public data | the key in one attempt; in 262,144 | pin-\* |
| `no_signature` | shifted shares, moved lock keys, a lost helper, a spoiled attempt | keys that all report and that do not sign | |
| `builds` | a load tests the image of the key, and so refuses a build with another $`\mathbf{A}`$ or another order of slots | a share or the key in 117 attempts | load-image |
| | the last MACs of key generation to a holder cover the image, and a user runs test signatures | the key in 117 attempts | keygen-image |
| | a build that reads stored lists otherwise takes another version byte | the key in 117 attempts | load-image |
| | a build that reads handed lists otherwise takes other labels, and a user runs test signatures | the key in 117 attempts | keygen-image |
| `one_helper_matrix` | the same test of a load, at one helper | the key from 12 passes | load-image-one-helper |

`src` has the judge, the setup of keys and batches, code to read a lock, and linear algebra. The crate includes three files from the tests of gyre-helped as modules: [its dealer](../../gyre-helped/tests/common/mod.rs), [its whole run](../../gyre-helped/tests/support/run.rs) and [the images of other builds](../../gyre-helped/tests/support/builds.rs).

## Scope of the results

No claim here is proved. A successful attack shows that its rule is needed, or, if it drops several rules, that one of them is. A failing control says only that this particular move fails.

## Limitations

Most attacks run at 2 of 3 with anywhere from three to seven helpers. Some work only with two rules dropped together, as their files say. A count of attempts is what these solvers need on these seeds and is no lower bound. The count of 117, for one, is what plain elimination in 1,280 unknowns needs. `builds` and `one_helper_matrix` use stand-ins for a second build (the crate gyre-helped has only one). In their loads and last MACs the two images trade sides, apart from the play in [`builds`](tests/builds.rs) in which the crate loads keys that a build with its slots in bit-reversed order has stored. In key generation the party running the other build is a holder, and no run uses other labels. The code claims nothing about timing and does not wipe anything.
