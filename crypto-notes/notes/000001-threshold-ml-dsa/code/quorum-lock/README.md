# quorum-lock

## Overview

Code for the quorum lock of the [specification](../../specs/quorum-lock.md) lives in this crate. The argument for its security is given in the [proofs](../../proofs/quorum-lock.md).

Each of the N parties casts one vote, and a payload is attached to it. A payload opens only when T = N - f parties have voted for the same message. When 17 of 25 votes are needed (f = 8), seventeen honest votes for one message suffice to open the payloads of these votes. Honest and corrupt parties alike count toward this quorum, as the limitations below explain. The dealer hands out rows and columns of six bivariate polynomials. A hash of the message picks a combination of them, each vote reveals its party's row of this combination, and any T true rows for one message give all keys.

## Assumptions

The proofs work with classical random oracles and a trusted dealer. They assume at most f = floor((N - 1) / 3) corrupt parties, whose set is fixed before the dealing. The caller's obligations:

- draw the dealer's seed uniformly and in secret, never deal an instance twice, erase this seed after calling `deal`, and deliver each share over a link that is both private and authenticated;
- once a string returned by `deal` has been sent or stored, drop it. The drop wipes that string, but copies the caller made survive it, and lengthening the string, reserving room in it, shrinking it to fit, replacing it or moving it out of its wrapper can leave such a copy;
- load a stored share only once, erase it before the vote goes out, and send nothing if the erasure fails. `load` accepts a stored share any number of times, which lets a disk restored to an earlier state lock again, and if N = 3f + 1, two messages open ([run](../experiments/attacks-varve-freshet/tests/locks_quorum.rs); [outcome](../experiments/attacks-varve-freshet/outcomes/locks-quorum-disks.txt));
- keep each share secret until it is erased, whether or not it was used, and place stored shares in authenticated storage. Unless the hash happens to match, `load` rejects a share that was torn, erased or dealt for a different instance or party. The check is unkeyed and protects against faults only: the vote on a share of zeros under a fitting check opens to anyone with no quorum (`tests/stored.rs`). So the store may be written by the party and by no one else, and a party whose share is refused neither votes in this instance nor loads this share again;
- accept one share per instance, and only from the one dealer it recognises for that use; make the instance identify the committee, in fixed-width fields; encode the use injectively, never by a digest; and let a forwarded vote carry its sender's signature on the instance, the message and the whole string;
- build without the `lab` feature, which is meant for tests. With the `parts` feature, `field` and `search` become public so that other locks (Freshet's, for example) can use them. Their functions do not check lengths or wipe the stack, and those of `field` give plain vectors, which a drop does not wipe;
- if a party's seed on disk is erased, do it by deleting the record or by leaving zeros. The only seed that `vote` and `lock` reject is an all-zero one;
- pass to `lock` only a message that the party approves, since the call is the approval;
- draw each party's seed uniformly and keep it secret for as long as its payloads. A party that is corrupt in one instance counts among the f in every instance that its seed serves, earlier ones included. With the seed and salt, a guess of a payload can be tested ([one of 1,024 payloads is found](../experiments/attacks-varve-freshet/tests/locks_quorum.rs); [outcome](../experiments/attacks-varve-freshet/outcomes/locks-quorum-sources.txt));
- supply to `open` at position i only what party i sent over an authenticated link for this instance.

## Building and running

Run from code/:

    cargo run --release -p quorum-lock --example demo
    cargo test -p quorum-lock
    python3 quorum-lock/reference/lock.py

The payloads in the demo are signatures that follow FIPS 204 to the letter, and they are revealed at a quorum and not before. The Python program forms the test vectors again and compares them.

## Specification steps and code

| Step | Function |
|-|-|
| Deal | `deal` and `load` in `stored`, on `share::deal`, `Share::store` and `Share::load` |
| Lock | `Share::lock`, which is `Share::vote` and `Vote::encode` |
| Open | `open`, with `Vote::decode`, `Vote::rejects` and `Vote::decrypt` |
| Test | `open::test`, `Vote::passes`, `field::weight` |
| Trim, Finish, steps 2 to 4 of Open | `search::plan`, which lists the sets before any is tested |

The best linear attack on split votes is run in `tests/hiding.rs`, together with controls at 0 and 1 multipliers and with f + 1 stolen shares.

## Verification

Every Rust item in the table below is proved to refine a Lean model. The [statements](../../lean/ties/Refine/QuorumLock/Statement.lean) about calls hold for arbitrary functions in place of the hashes. Where a statement depends on one of the two sampling hashes, it assumes that this hash outputs reduced values.

| Rust item | Lean theorem | What it refines |
|-|-|-|
| `Params` | [params_refine](../../lean/ties/Refine/QuorumLock/Main.lean#L9 "Refine.QuorumLock.params_refine"), [parts_refine](../../lean/ties/Refine/QuorumLock/Main.lean#L24 "Refine.QuorumLock.parts_refine") | the bounds on a setting, and its sizes |
| `share::deal`, `Share::store`, `Share::load` | [deal_refines](../../lean/ties/Refine/QuorumLock/Main.lean#L10 "Refine.QuorumLock.deal_refines"), [store_refines](../../lean/ties/Refine/QuorumLock/Main.lean#L11 "Refine.QuorumLock.store_refines") | rows and columns of the drawn polynomials, and their bytes |
| `deal` and `load` in `stored` | [stored_refines](../../lean/ties/Refine/QuorumLock/Main.lean#L12 "Refine.QuorumLock.stored_refines"), [check_guards](../../lean/ties/Refine/QuorumLock/Main.lean#L13 "Refine.QuorumLock.check_guards") | with cSHAKE256 as the check, which has no key, `load` takes exactly the stored forms of shares of its instance, party and N, also in a setting with other lengths of payloads and tags. `deal` refuses a zero seed and otherwise gives these forms of the shares of `share::deal`. If a string keeps its check, a changed body or name needs a collision, and an erased string is refused unless the hash gives its ending; no theorem bounds either event |
| `Share::vote`, `lock` | [lock_refines](../../lean/ties/Refine/QuorumLock/Main.lean#L14 "Refine.QuorumLock.lock_refines"), [share_mixes](../../lean/ties/Refine/QuorumLock/Main.lean#L15 "Refine.QuorumLock.share_mixes"), [lock_is_step](../../lean/ties/Refine/QuorumLock/Main.lean#L16 "Refine.QuorumLock.lock_is_step"), [locks_stand](../../lean/ties/Refine/QuorumLock/Rows/Main.lean#L7 "Refine.QuorumLock.Rows.locks_stand") | Lock on any share that loads, with the refusal of a payload of another length and of a seed of zeros; a first lock on a dealt share is one step of the real hiding game, when the hashes read its tables; on dealt shares, locks on one message send true rows and fit each other's tags |
| `share::deal`, then `lock`; `deal`, one `load`, then `lock` | [code_hides](../../lean/ties/Refine/QuorumLock/Main.lean#L18 "Refine.QuorumLock.code_hides"), [public_hides](../../lean/ties/Refine/QuorumLock/Main.lean#L19 "Refine.QuorumLock.public_hides") | the bound on hiding, in the [game](../../lean/ties/Refine/QuorumLock/Statement/Game.lean) described below, and in the same game on the public calls, which reads the dealer's seed only in the test for zeros |
| `open` | [open_refines](../../lean/ties/Refine/QuorumLock/Main.lean#L25 "Refine.QuorumLock.open_refines"), [search_is_run](../../lean/ties/Refine/QuorumLock/Main.lean#L21 "Refine.QuorumLock.search_is_run") | Open on any strings, and on T or more votes as a run of the model's search |
| `lock`, then `open` | [open_is_safe](../../lean/ties/Refine/QuorumLock/Main.lean#L26 "Refine.QuorumLock.open_is_safe"), [quorum_opens](../../lean/ties/Refine/QuorumLock/Main.lean#L27 "Refine.QuorumLock.quorum_opens") | no false key or payload at any number of honest votes, under a premise on checks; success at T honest votes, under a premise on tags too |
| `Vote` | [vote_refines](../../lean/ties/Refine/QuorumLock/Main.lean#L22 "Refine.QuorumLock.vote_refines"), [parts_refine](../../lean/ties/Refine/QuorumLock/Main.lean#L24 "Refine.QuorumLock.parts_refine") | the format of a vote, its two tests, and late votes |
| `hash` | [hashes_refine](../../lean/ties/Refine/QuorumLock/Main.lean#L28 "Refine.QuorumLock.hashes_refine"), [samplers_refine](../../lean/ties/Refine/QuorumLock/Main.lean#L29 "Refine.QuorumLock.samplers_refine") | cSHAKE256 under the labels, on reduced elements; a sampler returns if its stream holds enough values; lengths of output have caps, which the crate's own calls stay below |

The samplers' refinement takes as a premise that the stream holds enough values for the input of that call ([premise](../../lean/BOUNDS.md#s42)).

In the game on the code, the adversary is classical and corrupts at most f parties from the start, the hashes are uniform tables, the dealer's coefficients are sampled ideally, and each share is used once. It counts votes by digest. Messages chosen adaptively during the run are covered for a single instance; across many instances, coverage is limited to messages fixed in advance with distinct digests. The [specification](../../specs/quorum-lock.md#margins-and-costs) gives the terms for digests and for the dealer's seed; Lean proves neither of them. No bound on opening is transferred to the code. The modules `field` and `search` are covered only to the extent that the calls above use them. The statements on `open` enumerate the tested sets with loops capped at N steps; by `search_is_run`, that cap ends none of the loops early on T or more votes. In none of the games can the adversary read or write an honest party's stored string. The proofs do not cover the compiler, the translators, our models of the standard library, timing and wiping.

In [mutants.tsv](mutants.tsv), every mutation marked kill breaks a proof, while the ones marked pass break none.

## Limitations

- Corrupt parties are counted in every quorum. After N - 2f honest votes, f corrupt parties can privately open the payloads.
- Without any vote, every key of an instance follows from the shares of f + 1 parties. Six field elements from each share are all that is needed.
- A party that locks two messages in one instance is counted among the corrupt. If e parties do so, two messages open from f + e = N - 2f onward ([run](../experiments/attacks-varve-freshet/tests/locks_quorum.rs); [outcome](../experiments/attacks-varve-freshet/outcomes/locks-quorum-copies.txt)).
- The check binds the key and not the ciphertext, with the result that the payload of a corrupt party can be an arbitrary string.
- `passes` and `decrypt` accept a polynomial of any length, so give them only the f + 1 coefficients that an opening found.
- A passing vote is no evidence of who sent it. After an opening, anyone can construct one.
- Each receiver can be forced into N^2 tag hashes by one corrupt voter, with no party identified.
- The hashes are computed over a digest of the instance and the message. In consequence, two messages sharing a digest count as one.
- A forged store can be loaded. Blind writes combined with loads leak the share, and a tag does not prevent this ([run](../experiments/attacks-general/tests/stores_crates.rs); [outcome](../experiments/attacks-general/variants/stores-built-crates.out)).
- The dealer samples by rejection, so its running time shows which candidates were skipped.
- Wiping is best effort. On the heap it clears the dealer's polynomials, the strings that `deal` returns, loaded shares and the key of a voter. `deal`, `load`, `vote` and `lock` overwrite 16 KiB of the stack below them (`tests/wipe.rs`, `tests/stack.rs`). Nothing clears the registers, which a signal copies onto the stack. `open` and the calls on a `Vote` leave untouched the keys and payloads they find on the heap and the stack, as any holder of the votes can form them again.
