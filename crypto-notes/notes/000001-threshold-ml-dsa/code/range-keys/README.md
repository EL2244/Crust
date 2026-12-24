# range-keys

This crate implements [range-keys](../../specs/range-keys.md). $`N`$ parties, fewer than a third of them corrupt, collectively deal a short-lived ML-DSA-65 key and all of its nonces as Shamir shares. With the dealing done, they sign with that key. A signing attempt completes in three rounds, or within five while corrupt parties send false messages. Either a card of $`f + 1`$ identity signatures or a root key certifies the key for a range of heights.

The construction is described in [the page](../../ideas/chain/range-keys.md) and its security argument in [the proof](../../proofs/range-keys.md). The Lean game is [RangeKeys/Statement/Game](../../lean/RangeKeys/Statement/Game.lean), and the first claims on it are in [Claims](../../lean/RangeKeys/Statement/Claims.lean).

## Security model

The setting is the random-oracle model, with up to $`f = \lfloor (N-1)/3 \rfloor`$ corrupt parties and an untrusted coordinator. Security is conditional on:

- the MLWE, SelfTargetMSIS and MSIS problems that ML-DSA-65 already assumes hard;
- the identity signatures;
- ML-KEM-1024 for the pairwise channels;
- ML-DSA-87 in the one-time seals.

Without an honest coordinator and honest parties that reply in time, there is no liveness.

## Build and test

```
cargo run -p range-keys --example demo
cargo test -p range-keys
cargo run --release -p range-keys --example memory -- 10 25 37
```

The last command prints the memory that a party's state takes after each round of key generation ([report](runs/memory.txt)).

## Layout

| Step of the specification | Function |
|-|-|
| Lot, spares, layout of nonces | lot::form, lot::sort, lot::Layout |
| Shares, scores, items, the test of a dealing | share, deal |
| Echo and hold | echo::Links |
| Key generation, rounds 1 to 9 | keygen::hello, Greeted::join, Joined::deal, Dealt::check, Checked::echo, DealEchoed::spares, Spared::echo, PlanEchoed::open, KeyOpened::vouch |
| Rounds 2 and 9, with the identity key outside the process | Greeted::join_unsigned, Joined::to_sign, KeyOpened::vouch_unsigned |
| Signing, rounds 1 to 3 | signer::Signer::echo, open, answer |
| Coordinator, complaints, decoding | coordinator, decode |
| The judge that did not relay a complaint | judge::Complaint::convicts |
| Verification with the list | card::check, Carded::verify |
| Approve under a root | root::Approver, in the formats of [nilas-root](../nilas-root) |

## Obligations of the caller

Every point in this section is binding on the caller.

### Seeds and state

- Provide a fresh seed to each step that consumes one, and give that seed to no other step. Use only uniform, secret seeds, from a source that stores its state outside process memory, never repeats a seed, and has no state that gives an earlier seed again. Erase each seed when its step ends.
- Generate the long-term secret in one uniform draw that is independent of the identity key.
- Use a domain that comes from one draw not made by the adversary.
- Store each state within the memory of one process, and do not run any image of that memory more than once.
- Drop the `Signer` at the end of its terms.
- Drop key-generation state after a time limit has elapsed. Agree this limit with the coordinators, and set it long enough for nine rounds at their longest waits (plus every ask and fetch, where parcels are direct).
- Do not call `Signer::forget` before an attempt is over.

### Agreement among parties

- Run the same build, bit for bit, at every party, because the key is revealed when one nonce receives two challenges. Of the build, the session name tests only `Group::rule`, which holds a revision, the numbers of the parameter set and three constants.
- Approve no shape whose number of spare key lots differs from the one number set for the deployment.
- Approve a message only for one index and only within the key's terms, following a rule that every party holds in common and that maps each index to one pair of context and message.
- Approve a replay the same way the original message was approved.

### Messages and requests

- Store each `Signer` and each approval under `Signer::name` and the party's number, and never under the public key.
- Accept replies only over authenticated links, including the links between parties that exchange shares directly. Bind each reply to its process, round and index. Otherwise a forged complaint, or a late reply for another index, names an honest party.
- Answer Hellos only from known requesters, with a rate limit per requester.
- Before each Hello, check that the list holds the identity key at the party's position.
- Start a new process whenever a name is new for this requester, party, list and domain.
- Accept rounds 2 to 9 only from the requester that sent the Hello.
- Answer a repeated request from a cache kept per requester and process.
- When parcels are sent directly, test at each party's host the dealer's number, and then each length against `deal::parcel_len`, before joining the parcels.

### Identity keys, roots and verifiers

- Sign nothing but the party's own joins and vouches under the contexts `range-keys/join` and `range-keys/vouch`. `Identity::sign` refuses these contexts. Keep every other signer of the identity key, for instance Nilas's `Identity` on the same seed, from signing under them.
- An external signer may sign nothing but the strings that `Joined::to_sign` and `vouch_unsigned` return, using the key that was passed to the unsigned call. If that signature fails, drop the state.
- As `now`, give verifiers the height named in the message. For a list with dates in seconds, give them the time on the verifier's clock.
- Give verifiers and `root::Approver::new` the list and the domain from local configuration, never from a request. `card::check` tests a key against any group passed to it.
- Under a root, fulfil the obligations of [nilas-root's caller](../nilas-root/README.md).
- Use `Approver::x509` only with lists whose dates are in seconds. The call does not check this itself.

### As coordinator

- Draw every request of round 4 from one `Checking`, and judge verdicts against that `Checking` only.
- Pass `lives` and `relay` the group of the current session. Neither call checks it.
- Do the same for `Checking::supply`. Given any other group, it answers as it would for a false parcel.
- Draw the round-5 salt secretly, after the dealings have arrived.
- Bar a dealer only if it was caught on the same list or convicted. Where a reader did not relay the complaint, the conviction is checked by `judge::Complaint::convicts`.

## Verification

[RangeKeys/Main](../../lean/RangeKeys/Main.lean) proves the protocol unforgeable under static corruption over ideal channels, within the limits given in section 7 of the proof. [A refinement proof](../../lean/TIES.md#range-keys) lifts [the bound for one list, domain and shape](../../lean/ties/Refine/RangeKeys/Main.lean#L28 "Refine.RangeKeys.Main.secure") to calls into the crate, in a game in which identity keys, one-time keys and ML-KEM make no calls to $`H`$, up to a chance of failed links that none of the claims bounds. That chance includes collisions and zero digests of cSHAKE256 as a fixed function, on inputs chosen entirely by the adversary; hence it can be treated as small only for programs that neither hold nor find [two lists sharing a digest](../../lean/ties/Refine/RangeKeys/TwoLists.lean#L5 "Refine.RangeKeys.Main.twoLists") or a one-time key whose digest is zero. The game plays the signed forms of rounds 2 and 9 and takes streams and a dealer's coins as ideal until their seed or secret is guessed, and the model's bound under a root is not carried to `root::Approver`. The refinement has as premises that the crate's cSHAKE256 streams never run out of values ([bounds](../../lean/BOUNDS.md#s18)), that ML-KEM returns whenever it is called ([bounds](../../lean/BOUNDS.md#s43)), and, in its claims that a run outputs a card and a signature, that no seed gives a blank ML-KEM key and that ExpandA, SampleInBall, key generation and signing end within 336 triples for a matrix entry, 256 bytes, and 481 bytes with 1,000 passes ([bounds](../../lean/BOUNDS.md#s29), [bounds](../../lean/BOUNDS.md#s81)). Its game does not model request messages or forged cards that reach $`2^{61}`$ bytes ([bounds](../../lean/BOUNDS.md#s80)). The model's witnesses of whole runs and its claim on progress assume that the identity signer succeeds within 1,000 passes. ML-DSA-65 does not always manage this, and the premise appears in no bound on forgery ([bounds](../../lean/BOUNDS.md#s66)). The compiler, the translators and their models of the standard library, the code of ML-KEM, timing and wiping lie outside the proofs, and so do the caller's use of `Signer::name`, the long-term secret as a hedge against weak seeds, quantum calls of $`G`$ on seeds and secrets, progress beside false messages, that a complaint never names an honest dealer, the rate at which the noise is small enough for a run to sign, and the replay of an index after `Signer::forget`. `mutants.tsv` lists changes that the proofs reject, and `tests/mutants.tsv` does the same for the tests.

## Limitations

### Key exposure

- The memories of $`f + 1`$ parties reveal the key.
- A fault that changes the challenge at one party can show its share, which gives the key beside $`f`$ corrupt parties. The crate computes the challenge once.
- `Greeted::join` and `KeyOpened::vouch` take the identity key in the caller's memory. An attacker who has read $`f + 1`$ identity keys, at any times, can fill a card for any key.
- In the unsigned forms, the identity key is entrusted to an external signer. A read that gives the reader use of this signer is equivalent to reading the key.
- A vouch names no session. If an attacker reads $`f + 1`$ parties between rounds 2 and 8, or reads the seed of round 2 together with the long-term secret, each in a separate session on one list with equal terms, it can fill a card for a false key from these reads.
- After a restart a party has lost its shares, and it counts as silent until the next key.

### Cheating and blame

- A dealer can cheat on a kept lot and slip past the test on spares. The cheating dealer spoils one attempt, or the key, and is identified only if the opening fails.
- Only a complaint that convicts identifies a cheater to everyone. Any other finding convinces the coordinator but no one else.
- The sender of a false share is identified only where $`2f + 1`$ shares agree. In round 3 of signing, the sender is identified only if the first $`f + 1`$ senders fail and a subsequent decoding yields a signature.
- The dealer of a false opening stands in `Fault::BadLot`, and among the named parties of `Stopped` only if it also sent a false share. Each call names a party once, and several calls can name the same one. Turning `Stopped` into `Fault` drops the names.
- The judge takes the matrix seed from its own group. Accordingly, the sessions it judges are those of its domain. Its work grows with the shape, and a corrupt dealer can pick the shape anywhere within its range.

### Liveness and indexes

- The coordinator cannot tell whether all honest replies have arrived. A complaint that goes missing can sink the session with no one identified.
- An index that is skipped, split or has a false opening ties up [2,402 units](../../specs/range-keys.md#4-signing-three-rounds) of the budget for good. False openings by all $`f`$ cheaters leave about 800 of 1,024 signatures at 25 parties, 670 at 37 and 75 of 423 at 100 ([rates](../../proofs/range-keys.md#2-theorems)).
- A key's `Key` is held only by the coordinator that created the key, so a later leader cannot replay an index through this crate.
- The caller supplies the rule that assigns indexes to blocks and the transport between machines.
- For any number of parties, a rule that sets indexes aside for retries skips the ones left unused, unless the caller runs those with no share.

### Timing

A party's running time depends on:

- public values;
- the verdicts of tests on tags and points;
- the candidates skipped by a draw of values mod $`q`$;
- the attempts refused within each ML-DSA signature, as [mldsa](../common/mldsa/README.md) lists.

On x86-64, running `bash ct.sh range-keys` from code/ on [examples/ct.rs](examples/ct.rs) covers the demo, complaints, a missing dealing, the unsigned calls and a modified request in each round but the first. It finds no branch, address or division on any party's secret beyond the ones listed, the exceptions being places inside the ML-KEM library that sample the public matrix ([common/kem](../common/kem/README.md) accounts for these reports). The demo marks the seeds and salt of the coordinator as public, so this run does not check them. The coordinator branches, indexes and divides on values it draws from its seeds, and does not wipe them.

### Wiping

Wiping is best effort: registers, copies the caller makes, and replies are out of its reach.

- In rounds 4, 6 and 8 of key generation, and rounds 2 and 3 of signing, no seed or share of the reply is left in a freed block, so a caller can wipe a reply it does not send.
- The other replies leave parts of themselves in freed blocks, even for a reply that is never sent. The leftovers include digests and padded images of lots, padded points, scores and tags.

`tests/wipe.rs` and `tests/live.rs` scan the heap for a few seeds and keys. `tests/freed.rs` looks through the blocks that a call frees for parts of the seeds and shares of the call's reply. In `tests/stack.rs`, the stack below each step of a party is found overwritten to its full depth and free of the seeds, keys and points that the test searches for. Seeds passed in by the caller are left in the caller's frames.
