# attacks-range-keys

The attacks in this folder go after [range keys](../../range-keys) by calling the public interface of their crate. Most run twice, once on the crate as built and once on a copy stripped of one rule, or of the rules that the table lists. Write-ups of the attacks are in [the list of attacks](../../../security/attacks.md), [the specification](../../../specs/range-keys.md), [the proof](../../../proofs/range-keys.md) and the page on randomness for [local nonces](../../../security/randomness-local.md#range-keys).

## Adversary model

Each attack lists its corrupt parties at the top, and the coordinator is corrupt by default. A rerun on the same seeds gives a corrupt party a second state or, where the attack allows it, models an honest party that returns. A forgery here means a signature that three unmodified verifiers accept, under the group key or under the key of a [card](../../../specs/range-keys.md#5-verification) that passes, on a message that no party approved.

## Running

Run from `code`:

    cargo test -p attacks-range-keys                                # the crate as built
    python3 tools/variants.py experiments/attacks-range-keys        # each change of the folder variants

## Results

Each change is a file NAME.toml in [variants](variants), and NAME.out records both runs.

| Change | As built | With the change |
|-|-|-|
| range-one-tag-fewer, range-own-tag | at most one of two messages at one index is held | both are held and give a forgery at 4, 5, 7 and 8 parties; one is held, with no forgery, at 6 and 9 |
| range-other-build | one build, no forgery | a forgery from one index, with no party corrupt; no key is made if the second build takes a new revision (range-other-build-revised) |
| range-uncharged-share | false openings are refused twice | with steps 1 to 3 marked as run at the first try, the bare share leaves at the second request and gives a forgery; refused if step 4 tests the charge (range-uncharged-share-tested) |
| range-erased-share | a late round 3 gives the response | it gives the share of c s1, and a forgery |
| range-leaf-without-key | a complaint shows the seed of another key, and the judge of complaints convicts nobody | it convicts three honest dealers, with no party corrupt; in both runs the true seeds convict a false dealer alone |
| range-judge-without-join | a false dealing in the name of a party, sealed under a new one-time key, convicts nobody | it convicts three honest parties if the complaint lists the digest of this key as their life, with no party corrupt; nobody on the true lives |
| range-draw-without-secret | known seeds of Deal give no forgery | a forgery, with no message signed |

The tests `reads_at_join_in_two_sessions` and `false_headers` in [tests/range_keys.rs](tests/range_keys.rs) are two more attacks, which break a requirement on hosts and work against the crate as built. `reads_at_join_in_two_sessions` reads a long-term secret next to a seed of Join at two parties in two sessions, and uses what it reads to fill a card on a planted key. `false_headers` reads one next to the seed of Hello and recovers the one-time key. Then a false dealing under that key convicts the key's owner, given the owner's join.

## Verification

Lean checks nothing in this folder.

## Limitations

One build that branches on the party's index does the work of two. Keys come with 6 nonces and dealers with 2 spare nonce lots, and the defaults are higher for both. No part of the code runs in constant time.
