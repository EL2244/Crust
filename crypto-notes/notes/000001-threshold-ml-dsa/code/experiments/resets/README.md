# resets

Through their public calls, this crate attacks the implementations in this workspace with randomness sources that repeat and with copied processes. Unmodified FIPS 204 verifiers check each forgery it reports. The events are described in the [page on state](../../../ideas/across/state.md); the steps under attack are given in each design's specification; every design is covered by [the analysis](../../../security/randomness.md). Further attacks are modelled by the scripts randomness-*.py in [calc/security](../../calc/security).

## Threat model

The implementations require fresh seeds and uncopied state. The exception is the sealed layer of majority and helped Moulin, which tolerates repeated seeds and copied state alongside one good signer. All other events here break that requirement on purpose. A signer counts as *good* in a session when it is honest, runs once, and draws a value used by no other run, whether earlier or later. The coordinator is corrupt. Because corrupt signers can repeat their draws at will, "no good signer" covers two cases: T - 1 corrupt signers with one affected party, and a group in which every party is affected.

## Running

    cargo run --release -p resets --example demo
    cargo test -p resets
    cargo test -p resets -- --ignored --nocapture    # the longer sweeps and attacks, about 25 minutes on twelve CPU cores

## Attacks

For each attack, a row gives its result without a good signer and with one.

| Design and attack | No good signer | One good signer |
|-|-|-|
| Rime, plain sessions, repeated draws | two signatures suffice to forge | the nonces repeat, and this attack gives no forgery |
| Rime, plain sessions, a copy after Commit | the copy signs further messages on the same nonces | the copy shows accept bits and masked responses. On repeated nonces, differences of two or four of them give its share, but only once the mask that it shares with the good signer is taken off |
| Rime, bound sessions, repeated draws | two signatures suffice to forge | the nonces are new |
| Rime, bound sessions, a copy after Commit | the copy signs further messages on the same nonces | the copy refuses |
| Rime, key generation at 3 of 4, two corrupt, the dealer copied after round 3 | | the corrupt parties plant a key of their own, and both honest parties certify it |
| Rime, the same key generation with bound sessions | the key is planted if the other honest party is copied too | the copy's images stay closed, and this attack gives no forgery |
| Nilas, a copy after Commit | an eavesdropper on the links forges | only the coordinator reads the copied party's share |
| Nilas, a restart on old draws with a new key | | the share serves in both keys, and the nonces are new |
| Graupel at 3 of 5, a dealt key on the engine in the clear of its tests, a prepared batch copied | two signatures suffice to forge | the copy answers, but no signature combines from its answers and the good signer's old replies. The copy's shares of v, of the lock and of z leave under pads that it shares with the good signer. They are new on a second message, and on the same message in another list of attempts |
| Gyre, T = 3, f = 1, a batch of three, copies after the lock | two signatures suffice to forge | the good member echoes on a view that the copies do not share, so the second message finds no quorum |
| Gyre, T = 3, f = 1, a batch of four, one corrupt and one copied | | two signatures suffice to forge, because the two good members sit in different quorums |
| Range keys, four parties, one corrupt and one copied | | two signatures suffice to forge, because the two good parties each see one message |
| Range keys, 4 to 9 parties, N - 2f of them in two branches | | forgery at each of the three decisions; with one party fewer, the second branch holds nothing |
| Range keys, f corrupt, a dealer deals again and again on the same bytes | | the rows are new, and this attack gives no forgery; with a draw that leaves the request out, a forgery |
| Range keys, 4 to 7 parties, N - 2f of them in two branches on one request of round 5, where one of these parties deals on two draws | | forgery, because the request names no header; with one party fewer, nothing |
| Varve and Varve keys, 4 to 9 parties, N - 2f of them in two branches of the log | | all seeds, or a sealed message, before any vote; with one party fewer, nothing |
| Unaided Moulin at 3 of 3, a whole batch repeated | two signatures suffice to forge | the nonces are new |
| the same, a copy after one request | one approved message suffices to forge, by a false w and the old reply to the masked check | this attack gives no forgery |
| the same, the source repeats after a batch | with two corrupt signers, a forgery with no message: a false sum shows the party's ring-LWE secret, which opens the masks on its share | the key step stays under a pad |
| the same, copies in key generation store different versions of one share | with two corrupt signers, 47 restarts on 46 chosen versions show the weighted share modulo q | they show it only under the pad that it shares with the good signer |
| Majority Moulin at 3 of 3, copies of a ready batch | two signatures suffice to forge | the copy stops at each single lie and sends no new value |
| Majority Moulin at T = 3, 4 and 5, sealed, T - f copies before the commit point and f stores read later | forgery | nothing opens with one copy or one read fewer |
| Helped Moulin at 3 of 5, f = 2, copies of a ready batch | two signatures suffice to forge, and so does one approved message | with the good signer's replayed messages, the copies withhold their responses, and neither attack gives a forgery, though both helpers are corrupt. Two signatures give no forgery if only the good signer draws anew for the second batch |

In Nilas, the coordinator can instead replay the old key generation after the restart, with the same effect as a copy.

Here the multiplication mechanism of unaided Moulin runs in two forms, one with ring-LWE and one in the clear. The ring-LWE form carries the attack with no message; the other three are run on the form in the clear and use nothing that it reveals.

## Replays within a batch of majority Moulin

The four routes tabulated below replay one party inside a batch. They come from [the analysis of majority Moulin](../../../security/randomness-moulin-majority.md), where the sealed layer is described. The table writes "key" for a forgery with f corrupt parties. Without the sealed layer, f + 1 repeats lead to a forgery too, with no corrupt party needed.

| Route, and where it runs | No sealed layer, all others good | Sealed, one good signer | Sealed, nobody good |
|-|-|-|-|
| A, a disclosure: T = 3 and 5, packed at 3 of 5, helped | key | closed | key |
| B, a shifted sum: T = 3, helped | key | closed | key |
| E, a shifted private entry: T = 5, helped | key | closed | key |
| G, an early coin: T = 3 | false values pass the check, and rejected responses leave | the check fails | as without the layer |

## Sweeps

A *sweep* replays one party on the recorded replies with one lie told, in a setting where one party is corrupt and all the others are good. The party's later messages are compared with the recorded ones, and in a sealed batch only its next message is.

A *twin* is a party that the adversary builds out of public values, with its own share and coins. A change is labelled public if a twin changes by the same amount. Under ring-LWE multiplication the twin ends at the final check, and the rounds that follow it are matched on the form in the clear.

The output of all three sweeps is in [runs/sweeps.txt](runs/sweeps.txt).

| Sweep | Lies | With one good signer | Control |
|-|-|-|-|
| Unaided Moulin, batch and online rounds, with each form of multiplication and at two places | 82 and 90 | No old value returns under a new pad. A value moves in the clear or under an old pad only after a lie on the summed key step or on the products handed to the party, and then by a public amount | with no good signer, old values return and the changes reveal secrets |
| Majority and helped Moulin, sealed batches of three and five | 98 to 115 | nothing new opens from round 3 on. Round 2 is not sealed: a lie on another party's nonce renews each of its fields, and a lie on the list of hashes renews the hashes of dither seeds alone | without the sealed layer, new values appear after a quarter of the lies or more |
| Helped Moulin, four rounds | 25 | no old value returns. A request for fewer attempts (an attempt is one nonce meeting one challenge) also gets another pad, and the six-round form needs a new tag from each holder | with no good signer, old values return |

## Code layout

| Attack | Function |
|-|-|
| two responses give s1, and s1 signs | `algebra::from_signatures`, `forge` |
| Rime's sessions | `rime_sessions::World::two_sessions`, `copy_after_commit`, and `tests/rime_masks.rs` for the masks |
| the planted key | `rime_keys::planted_key` |
| Nilas | `nilas_sessions::World::one_copied`, `all_copied`, `restart_on_old_draws` |
| Graupel, Gyre, range keys, Varve | `graupel.rs`, `gyre.rs`, `range_keys.rs`, `range_keys_copies.rs` and `varve.rs` in `tests` |
| unaided Moulin | `plays.rs` and `sweep.rs` in `tests/moulin_unaided`, on the forms, pads and tags of `wire.rs` |
| majority and helped Moulin | `routes.rs` and `online.rs` in `tests/moulin_majority`, and [`moulin_late_read.rs`](tests/moulin_late_read.rs) in `tests` |

## Verification

There is no refinement proof linking this code to the Lean models.

## Limitations

When an attack fails, all it tells us is that this attack fails. A sweep injects its lies one after another, at a handful of positions in each reply or field. In ring-LWE multiplication the sweep probes one position in each summed field, and out of a run of like fields it picks just the first, the last and every twelfth field of the round in between. In a sealed batch the sweep hits a signer and never a helper, and no lie goes into the final reply. The sweeps skip key generation, resharing and the three-round form of majority Moulin. [attacks-moulin-majority](../attacks-moulin-majority) runs Routes C, D, F and H. Slow leaks, those through accept bits among them, are not attempted. We do not play faults or unequal builds here. Crates in attacks-moulin-majority and [attacks-general](../attacks-general) play some of them.
