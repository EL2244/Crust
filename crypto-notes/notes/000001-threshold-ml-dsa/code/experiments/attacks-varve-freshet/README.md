# attacks-varve-freshet

The attacks in this folder target [Freshet](../../freshet), [Varve](../../varve), [Varve keys](../../varve-keys), the [own-key timelock](../../own-key-timelock) and the [quorum lock](../../quorum-lock). Each one goes through the calls of the crate under attack. An attack that hinges on an event outside the security model, like reading a disk or copying a process, is paired with a control run in which the event does not happen. Attacks on a protocol rule get two runs, one against the crate as built and one against a copy with the rule taken out. The variants varve-echo-with-response and varve-failed-capsule are run once only, against a modified copy. Analysis to go with these attacks is in [Attack patterns](../../../security/attacks.md) and in the limits of [Freshet](../../../ideas/chain/freshet.md#limitations), [Varve](../../../ideas/seeds/varve.md#limitations), [Varve keys](../../../ideas/seeds/varve-keys.md#limits), [the own-key timelock](../../../ideas/seeds/timelocks.md#limits) and [the quorum lock](../../quorum-lock/README.md#limitations).

## Setting

N is the committee size, f the corruption bound, and T = N - f. The adversary controls the network. Each file's header says what else the adversary holds and which components are idealized. A forgery is a signature that the unchanged ML-DSA-65 verifier accepts, on a message no honest party voted for. A seed or message is considered read if it equals the one later opened by honest votes.

## Running the attacks

Run these from the `code` directory:

    cargo test -p attacks-varve-freshet                              # the crates as built, against outcomes/
    python3 tools/variants.py experiments/attacks-varve-freshet      # each change of the folder variants

The first command tests the crates as built and checks the results against `outcomes/`. The second runs the modified copy for each of the folder's variants.

## Results

The second column of each table records what happens under the protocol rules or in the control run, and the third records what happens once the rule is removed or the event occurs. The last column shows the test and any variants that apply.

### Freshet: records, storage and lists

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| N - 2f stolen vote keys, with no state | the second notarization is refused at one key fewer | two salts, and a forgery after one to three views | freshet_vote_keys |
| N - 3f restarts with the record of votes lost, beside f corrupt parties | no second finalization, also at one restart fewer | two finalizations, a forgery | stores_records |
| copies that take two tables after round 8: N - 3f beside f corrupt parties, or N - 2f beside a corrupt coordinator alone | no second finalization at one copy fewer, or, beside f corrupt parties, under one recorded table | two views sign on one nonce, a forgery | stores_tables |
| views that run again | no second finalization | an outsider forges | stores_records |
| N - 2f whole states and a lead | one block final at one state fewer | two blocks final, a forgery | stores_records |
| a nullify vote beside a finalize vote | final or nullified | a fork | stores_records |
| early sight at N - 2f honest votes | nothing at one vote fewer | salt and signature | stores_records |
| numbers of nonces that do not rise | the table is refused | a forgery | stores_records, freshet-numbers-rise |
| a record torn to zeros | the load is refused | the share shows, and 2 to 5 torn stores give a forgery | stores_disk, freshet-stored-check |
| the holding of another party, under the host's place | the load is refused | two salts, a forgery from N = 7 | stores_disk, freshet-stored-place |
| a writer of the store beside f corrupt parties | the second salt is refused with no write, beside f - 1 corrupt parties, and at N = 3f + 2 | at N = 3f + 1 two salts and a forgery, at N = 4 only if the true file is moved back | stores_disk |
| blind writes with loads | nothing, if the host stops | the share | stores_disk |
| a change of build on kept holdings | nothing, if holdings are erased | an outsider forges | stores_disk, freshet-other-build |
| f + 1 vote keys vouch | refused at f keys | a card for any key | stores_lists |
| a vouch from another list under an equal frame | refused | a card, a forgery | stores_lists, freshet-vouch-names-list |
| a retirement from another list | refused under its own frame | the session is retired | stores_lists |
| a notarization under another list | no finalize vote | a share at one host, a forgery at 3 or 5 hosts | stores_lists |
| the parameters of a smaller N | refused, also with the test of the list alone dropped | a share at one host, a forgery at 3 or 5 hosts; a card for any key | stores_lists, freshet-setting-of-list, freshet-setting-of-list-and-table, freshet-setting-of-card |
| a double key beside an empty one | the list is refused | an honest vote lost, or one place more | stores_lists |
| a frame of another length | nothing is signed | a join reads as a vouch | stores_lists |
| an interface that takes mu | refused | a card for any key | stores_lists |

### Freshet: reads of state

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| one read of an honest party's columns or holding, beside f cheaters (N = 4 to 128) | N - 2f honest finalize votes sign, no fork | 2, 3, 4 votes (columns) or 1, 2, 3 (holding) sign at 2, 3, 5 slots; a fork from f = 3, or at each N | reads_disks |
| read holdings, no view | f and f + 1: no key | f + 2 give the key up to N = 12, f + 3 from N = 13 | reads_disks |
| f corrupt makers and read holdings, no view | 0 or 1 read: no key | 2 reads give the key at each N | reads_disks |
| read holdings and public signatures | f + 1: no key | f + 2 give the key after 512 signatures (N = 13) and 960 (N = 25) | reads_signatures |
| f corrupt dealers, one read holding and public signatures (N = 12) | no read: no key | the key after 640 signatures | reads_signatures |
| one slot for each polynomial | f + 1 holdings: no key | f + 1 holdings give the key | reads_disks, freshet-one-slot |
| one read of a heap in the preparation | no read, or after round 8: f dealings open | after rounds 1 to 7: key and nonces | reads_memory |
| a party that is left out | state dropped: no key | state kept: the key | reads_memory |
| rows of a party that is left out | both locks open at N - 2f honest votes | one vote earlier, and a fork at N = 10, 13, 16 | reads_memory, freshet-rows-kept |
| a kept fresh seed | seed or lasting secret alone: no key | both: the key | reads_memory |
| processes that run twice in the preparation | N - 3f - 1: one deal | N - 3f: two deals and the key | reads_memory |

### Freshet: preparation

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| false points from a dealer of the base | refused | no own check before an echo, or no test at degree f: the key in one or two views | dealing_holds, freshet-echo-of-a-bad-dealer, freshet-test-at-degree-f |
| another deal for one party | refused | no hold of the deal: the key; tags of unheard dealers count: the key at N = 3f + 1 | dealing_holds, freshet-hold-of-the-deal, freshet-tags-of-unheard-dealers |
| a showing under another deal | refused | no hold before a showing: the key from N = 7 | dealing_holds, freshet-showing-without-the-hold |
| another plan for one party | refused | no hold of the plan: a card on a chosen key | dealing_holds, freshet-hold-of-the-plan |
| one KEM key for all dealers | refused | no place in the join: the whole key | dealing_holds, freshet-place-of-a-kem-key |
| fewer than T dealers | refused | a signature on fewer than N - 2f honest votes | dealing_holds, freshet-count-of-dealers |
| moved slots with false sums | the dealer fails | no showings, or not the last results: it passes and spoils its views | dealing_blame, freshet-count-of-fitting-sums |
| slips of a host on replies, fronts and seeds | nobody honest is named | honest parties are named | dealing_blame |
| false or missing columns | refused, or true rows | no tags, fewer senders, no own column: false rows, or none | dealing_blame, freshet-stamps-on-columns, freshet-senders-of-columns, freshet-own-column |
| false bodies, masters and tables | spoiled views at random places | no shuffle of kept lots: at chosen places | dealing_lots, freshet-order-of-kept-lots |
| one slot of a lot is moved | as a spare it names its dealer | no showings for a dealer that few sums fit: it fails with nobody named | dealing_lots, freshet-showings-on-few-sums |
| the best of 2^13 seeds for each lot (minutes, ignored by default) | no view spoiled | no rotations: 12 of 48 views spoiled at N = 128 | dealing_lots, freshet-rotations |

### Varve

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| memories in the session | f open nothing, and nothing opens after the erasure | f + 1 open all views; also later, if points are kept | exposure_reads, varve-points-kept |
| lasting secrets after the erasure | T - 1 open nothing | T open all views | exposure_reads |
| f + 1 hosts after the erasure, with their sources | a source that forgets: nothing | a stuck source or a counter: all seeds | exposure_reads |
| f + 1 helpers after the erasure, f parties late | nothing | keys of files kept: all seeds | exposure_reads, varve-helper-keys-kept |
| disks read once | f disks, or f + 1 with no hold on the network: nothing | f + 1 join in their owners' names: all seeds of later sessions | exposure_chain |
| keys read later, beside f parties that lag | nothing at one key fewer | N - 2f keys: another seed for a view, or none | exposure_chain |
| a corrupt leader | nothing seen at one vote fewer | N - 2f honest votes show the seed, and the leader keeps the views that it likes | exposure_chain |
| a spare row opens | a plain row shows its own view | the seeds of its window | exposure_chain |
| views run again, or start again from a snapshot | new tag, domain and bytes: nothing | seeds repeat, and an old finalization passes | exposure_chain |
| votes on two branches | T - 1 votes: nothing | T votes with no certificate open the view | exposure_chain |
| corrupt voters of the epoch before | honest voters refuse the root | two seeds for each view, the second at N - 3f honest votes | exposure_chain |
| two groups under two sets of dealers | one coin at most | echo on 2f + 1: two coins show all rows from N = 3f + 2; the table is certified only beside copies | rules_echo, varve-echo-on-2f-plus-1 |
| a helper changes its file late | one seed for each view | echo on 2f: 4 seeds at N = 4, 14 at N = 7 | rules_echo, varve-echo-on-2f |
| N - 2f parties start again in one attempt | no seed of the first table | run named without keys: all seeds | rules_echo, varve-run-without-keys |
| parties that fell after erasure post to those who lag | not read | posts under long-term keys: all seeds | rules_echo, varve-posts-under-lasting-keys |
| a dealer copies a dealing | the copy does not count | no dealer in streams and weights: f votes in place of f + 1, from N = 7 | rules_dealers, varve-streams-without-dealer |
| a step under another identity | refused | no test: one vote fewer for each slip | rules_dealers, varve-any-identity |
| a second build | same build or new labels: nothing | changed step or map: seeds ahead, a sealed message one view early | rules_dealers |
| other committees name the run | no field | no test of the join list: all seeds | rules_tables, varve-field-without-list |
| two chains | two tags: root refused | one tag: all seeds | rules_tables |
| stray signatures on a false root | refused | any context, an outside mu or M': a seed for each quorum, one at N - 3f votes | rules_tables, varve-sign-any-context |
| places that copy keys | the session ends, and no copied join counts | refusal of copies: no session; posts that name no place: copied joins count; place found by key: no certificate, honest senders blamed | rules_tables, varve-refuse-copied-keys, varve-posts-without-sender |
| a judge of answers, written out in the play | names false answers alone | unsigned joins or a given run: an honest dealer is named | rules_tables |
| a party read after its erasure complains to f held dealers | no answer | posts under long-term keys: 2f + 1 points of each row, so all seeds and the sealed message at N = 3f + 1 | adaptive_session, varve-late-complaints |
| f + 1 keys show each held member a coin of its own | no further coin | posts under long-term keys: all seeds at each N, and the message at N = 35 | adaptive_session, varve-late-complaints |
| one flipped bit at a member in the check of the dealings | no complaint leaves | no guard on complaints: all seeds beside f exposed parties; one vote fewer for a fault on one dealer | plays/check_faults.rs, varve-check-faults |
| one party sees another join list | no complaint | no guard on complaints in either run; posts without the list, and keys made under any list: all seeds and the message; no name with the list: all seeds from N = 10, by other members | adaptive_session, varve-posts-without-list, varve-run-without-list |
| N - 3f parties join again with their marks lost | another run, no pad | run named without keys: their pads on plain rows, f votes in place of N - 2f | adaptive_session, varve-rejoin |
| two responses under one header | one coin, also if the echo alone names the response | statements and echo without the response: all seeds from one corrupt dealer | adaptive_session, varve-statements-without-response, varve-echo-with-response |
| f + 1 reads in the phase of the keys | no seed | one seed for both phases: all seeds | adaptive_session, varve-one-seed |
| a dealer searches for a failing ciphertext (scaled stand-in) | no failure: no complaint | an honest complaint with an answer that passes; no table beside f silent parties | adaptive_session, varve-failed-capsule |
| one read of a held member | deadline: the point of its disk alone | no deadline: all seeds and the message | adaptive_stall |

### Varve keys

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| f exposed parties | no relation on the signs | one output more, or one zero more: the sealed message, up to 31 parties | keys_signs, keys-one-output-more, keys-one-zero-more |
| one read of a heap after the erasure | no key is left | a list of keys that grows: each keyed view, from 5 parties on | keys_signs, keys-list-of-keys-grows |
| a known source at one dealer | no part opens | raw coins: the sealed message | keys_signs, keys-raw-coins |
| a root and names of another epoch | the sender refuses | it seals to an open key, if both came with the leaf | keys_senders, keys-seal-under-any-epoch |
| corrupt voters of the epoch before | T - 1: the sender refuses | T: it seals to their key | keys_senders |
| known or repeated coins, a stale sender | hashed coins, a sender on time: nothing | the message | keys_senders |
| voids, or points of the matrix seed, in the name of parties read after their erasure | no seed shown, no second matrix | posts under long-term keys: the message, from N - 3f reads by voids and from one by points | adaptive_keys, keys-posts-under-lasting-keys |
| one party sees a failure | no seed shown | seed without T voids: the message | adaptive_keys, keys-seed-without-quorum |
| f members hold points of a second dealing | no key | tails kept: the stock reader fails, and the dealer opens the message | adaptive_keys |

### Own-key timelock

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| copies of N - 2f parties beside f corrupt ones, with no live vote | no view opens at one copy fewer | all planned views open | locks_timelock |
| copies of N - 3f parties | one final block, and none made after an opening | two final blocks and two verdicts, or a final block made after the opening | locks_timelock |
| a known or repeated source, a stolen lasting secret, a disk set back | nothing with a secret or hedged source, or on erased disks | one release early; a message among guesses; equal messages show; erased roots open a view | locks_timelock |
| spoiled slots, missed posts, a sender held back, a leader of two views, leaders in a row | a verdict, or no early opening | no verdict; a refusal; an opening at once or after one vote; a block kept or dropped after the opening | locks_timelock_limits |
| a lost root, an epoch that runs twice, writes to a store, unchecked items | votes, a slot, no opening | no vote, no slot; old releases and certificates serve; a root is read; an opening at once | locks_timelock_limits |
| a search for two views with one context | none at 64 bytes | at 3 bytes the first view opens the second | locks_timelock_limits, locks-timelock-context |
| one flipped bit in a filled board | two boards: nothing leaves; a key out of range gives a slot that nobody opens | one board: an early opening by the threshold or the list of views, an early release by the rule or the list; with a zero key in such a slot, the message opens beside f slots | plays/board_faults.rs, locks-timelock-faults |

### Quorum lock

| Attack | With the rule, or in the control | Without the rule, or with the event | Test; variants |
|-|-|-|-|
| copies of e parties beside f corrupt ones | one message opens at f + e = N - 2f - 1 | two messages open at f + e = N - 2f | locks_quorum |
| a disk set back; six locks of one party | no second lock; five locks give no row | two messages open; all rows, and another message opens one vote early | locks_quorum |
| a known or repeated source | nothing | all shares; a payload among guesses; votes of two dealings add up | locks_quorum |
| shares of responses on one nonce | one response, no forgery | two responses, a forgery | locks_quorum |

## Code layout

In src/key.rs two responses are divided by the difference of their challenges, and signing then uses s1 alone. The drivers are under tests/shared, where memory.rs gives every party a heap the adversary can read and signs.rs solves for the signs of a Varve keys key.

## Verification

This code has no link to the Lean proofs.

## Limitations

Consensus is modelled. Votes are signatures, and every attack determines the order they come in. Attacks on the chain itself live in [commonware/attacks](../../../commonware/attacks). The heap in memory.rs relocates any block that grows and holds on to freed blocks. No attack reads stacks or registers. A search that finds no attack is no proof of security.
