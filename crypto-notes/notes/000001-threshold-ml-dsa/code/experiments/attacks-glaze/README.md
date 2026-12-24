# attacks-glaze

This crate contains attacks on [Glaze](../../glaze/core), on [its key generation](../../glaze/keygen), on Glaze [with a lasting engine key](../../glaze/lasting) and [with samples](../../glaze/lasting-levers), and on the [joined](../../glaze/joined), [grouped](../../glaze/groups) and [centred](../../glaze/centred) forms. Every attack is run against the matching crate and does one of the following:

- removes one rule;
- clones a process;
- repeats a randomness source;
- injects a fault;
- exercises a limit stated in the specification.

Every attack comes with a control test; forgeries are all checked with an unmodified verifier.

Where a leak reveals the key only after many releases, key recovery is carried out by the scripts `attacks-glaze-*.py` and `randomness-glaze-*.py` in [calc/security](../../calc/security).

## Threat model

The coordinator, the network and the parties named in each file's header are corrupt.

A cloned party is a new process started from three things:

- the stored key;
- the random bytes that the first process took;
- the recorded requests.

Many tests take dealt coins: the test deals the coins of a pool in place of the engine. Some also move these coins into the window, so that each attempt passes the joint test. Each file's header states which of these apply.

Rules that the crates leave to the host are implemented in the tests as short models.

## Running

In `code`, run:

```
cargo test -p attacks-glaze
```

Pass `-- --ignored` to run the longer tests.

Attacks that remove a rule enforced by the code run on a modified copy of the source, which is generated with:

```
python3 tools/variants.py experiments/attacks-glaze --only NAME
```

## Attacks

| Attack | Result | Tests; variants |
|-|-|-|
| A copy meets a second toss, or tries the check again | all shares of E and all scores; false links pass | copies_pool; copies-second-toss |
| Two uses of one nonce | share and forgery beside T − 1 cheaters; the key to anyone if all signers are copied; nothing beside a good signer | copies_uses |
| Further proofs or leaves of one block | κ, direction, radius and share of E from four proofs, or from two by lattice reduction | copies_proofs; prove-takes-bytes, copies-second-leaf |
| A copy at Answer, and bytes that repeat at a later call | the same bytes, and no value repeats | copies_same; copies-streams-unnamed |
| False names, approvals, commits with no approval, a second deal | an honest party is named; signatures under another key or on the empty message | copies_names, second_deal; second-deal |
| Replays against a sealed layer | two values under one node and a second leaf, once a rule is dropped | replays, requests; replays-wipe-drops-digest |
| A count that is added, a clock, a stuck source, a second start of the engine | coins, MAC keys and shares of E, then the key | sources_repeat, sources_engine |
| A known source beside a known own key | one proof shows the latent, and 12 releases give the key | sources_known, sources_own_key |
| A dealer whose seed repeats or shows, and slips in seals and handings | forgeries | sources_dealer |
| A share, scale, pair key, κ or rest that loads changed | forgeries from one to three releases, or lines of the rest | loads_shares, loads_keys, loads_engine; loads-\* |
| Groups made by hand, coins of another row, flipped bits in kept values | they sign, and releases lean along the rest | loads_groups; loads-coins |
| Blind writes to a store under repeated loads | the store is read, under a tag too | loads_store; loads-tag\* |
| One fault in signing, on glaze and glaze-lasting-levers, with and without a test | share and forgery beside T − 1 cheaters from one release; refused under the test, except for a nonce wiped before its digest | answer-faults (code in plays) |
| The joint test switched off: no check, an early toss, a second list, no proof, no rotation, late entries, wide digits, two grids | an answer that the honest test refuses | test_off, test_off_lists, test_off_proofs; test-off-\* |
| Rules of key generation dropped one by one | planted keys, shown pieces, ended keys | keygen, keygen_record, keygen_hosts; keygen-\* |
| Vetoes, copied runs, a lasting seed, faults and aimed faults in key generation | as the limits state | keygen_limits, keygen_veto, keygen_faults |
| Lasting key: a repeat or copy in a pool or a set-up, masks that serve again | the engine key | lasting_pool, lasting_rows, lasting_masks |
| Lasting key: marks that roll back | the digits of a pair, then a release under the window | lasting_marks, lasting_coin |
| Lasting key: faults, two builds, vetoes, stops, false programs | marks on honest parties, spoiled keys, false coins; 16 faults give the engine key | lasting-\* (code in plays) |
| Samples: a repeat in a set-up, further proofs of a block, a veto, faults, another build | own secret, share and engine key; κ and direction from six proofs | lasting_samples; lasting-samples\* |
| Centred row: unlike records, another row, a build that misses a variance, files that part two builds or come late | honest parties are named; lines of the rest; forgeries on cut challenges | centred; centred-\* (code in plays) |
| Joined form: slips of a dealer, copies, two proofs, changed shares | forgeries, or shell, radius and direction | joined_deal, joined_proofs, joined_copies; joined-\* |
| Pools on squares, with rules dropped | false scores pass, coins show | squares-\* (code in variants/laid) |
| Small groups: leaked seeds and pair keys, wrong weights, slips in stores | forgeries | groups_\*; groups-\* |

`src/plain.rs` runs plain Glaze one request at a time. The remaining files in `src` contain the adversaries for each group of attacks.

## Verification

No part of this crate is verified in Lean. The tests assert their outcomes, and the printed output of each variant is stored in a file next to it.

## Scope

Each attack is one strategy at one or a few sizes. A failing control test shows only that this particular attack fails, and nothing beyond that.

Faults are changes made to a copy of the source or of a value; none is injected on hardware.
