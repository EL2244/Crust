# moulin-lines

This crate builds the Moulin nonce for an attempt out of 16,000 to 24,000 secret signs instead of 62,000. The signs occupy the points of a finite space. Each nonce entry is the product of two signed sums taken along one line. Afterwards a Paley matrix mixes all entries in a block of about 240 attempts.

The crate implements the linear maps that each party applies to its own shares, and on top of them a batch of majority Moulin. For the specification, see [signs-on-lines.md](../../../specs/signs-on-lines.md). The construction is explained in [the page](../../../ideas/test-hidden/signs-on-lines.md), and [the proof file](../../../proofs/signs-on-lines.md) spells out what is proved.

## Running

The commands should be run from the code/ folder, and the times are for 8 cores. The sealed layer is switched on in the demo.

    cargo run --release -p moulin-lines --example demo     # a key, a batch of each profile, signatures: 1 min, 1.5 GB
    cargo run --release -p moulin-lines --example clear    # signs with all values in the clear; with -- rates 10 4: 5 min
    cargo run --release -p moulin-lines --example memory   # the heap of parties, coordinator and replay: 2 min, 1.8 GB
    cargo test -p moulin-lines                             # 5 min, 3 GB
    bash ct.sh moulin-lines                                # branches and indexes on secrets
    cd moulin/lines && python3 vectors/make.py | diff - vectors/lines.txt

The reports of `clear` and `memory` are in [runs/](runs).

## Code layout

A few objects go by different names in the code:

- *kind* means the class of a line, and *place* an index into a list.
- A *plane* is the set of points on one level. Lines that are left out are *dropped*, and the direction containing them is *mixed*.
- A *factor* is either $`\mathsf{short}`$ or $`\mathsf{long}`$.
- Signs placed on lines are *own* signs, and those on coordinates are *outer* signs.
- A *suite* pairs a profile with its signing constants.
- In the code, the point $`(k, y, z)`$ appears as $`(m, i, j)`$ and the line $`(a; b, c)`$ as $`(a; i_0, j_0)`$.

Other names match those in moulin-majority.

| Section of the specification | Code |
|-|-|
| 2, the profiles of 18 and of 35 directions | `profile::D18`, `profile::D35` |
| 3, points, lines, classes, weights; 8, the order of signs | `layout` |
| 4, the coin (each dealer's piece, bound by a hash in round 2 and opened in round 4) and the public signs from it | `hash::piece`, `hash::bind`, `signs::expand`, `hash::signs` |
| 5, step 1, the two sums of each line | `sums::factors` |
| 5, step 2, the mixer | `paley::Paley::apply`, on `transform` |
| 7, window, thresholds of the noise and dithers | `suite::SUITE_18`, `suite::SUITE_35` |
| 8, the task, Admit, and rounds 2 to 16 at a party | `batch::task`, `admit`, `start_unsealed`, `Lines` |
| 4 and 9, the coordinator of both forms, with the replay | `coordinator::Preparing` |
| 8, the sealed layer, through which a caller runs both forms | `host` at a party, on `sealed::start` and `start_packed`; `sealed::Preparing` |
| 8, the batch of four | `host::start_four` at a party, on `sealed::start_four` and `four::admit`; `four::start_unsealed`; the coordinator of moulin-majority |
| 10, the packed batch, with its online calls. Tasks of the packed form hold the name moulin-m-lines-packed-1. | `packed` |
| 5 and one attempt, in the clear (feature `testing`) | `clear` |

## Obligations of the caller

The batch uses the keys, sealed layer and online phase of [moulin-majority](../majority/README.md). The caller is bound by all the obligations of that crate, and by those below.

**Committee configuration.** The caller supplies the suite (`Of18` or `Of35`), the largest set and, for packed batches, the maximum number of slots the party accepts. Unless the feature `testing` is enabled, the trait `Accepted` admits no suite besides these two. The code refuses any slot count above 16. These three settings must be the same at all parties of a committee and at its coordinator, and the calls leave this unchecked.

**Counting blocks.** The caller counts each block the party starts, whether it is used or not. If packed batches are admitted, a packed batch counts as 16 blocks. The theorem limits the blocks of all keys combined to $`2^{52}`$ at $`2^{60}`$ attempts. Added up over all parties, the counts bound that total.

**Dropping a batch.** After a failed online phase, a restart or a change of set, the caller drops the rest of the batch in all slots. `host::Ready` performs the drop internally when a test fails in a round of a phase on its batch. It also erases each phase of this batch that ends, fails or runs into the dropped batch.

**The batch of four.** When a set fails, the caller opens a sealed batch on moulin-majority's own nonce, as section 8 of the specification says.

- On the coordinator, this batch goes through `Preparing` from moulin-majority. That call is also open to packed tasks and up to 32 attempts. Its caller accordingly skips `Selector::widen` and passes four attempts explicitly. `Pick::attempts` does not return four except after a failure, after a pick that could not reach a party, or from a `Selector` constructed for four.
- A party starts the batch through `host::start_four`, which rejects it unless it is unpacked, has four attempts and has no option or online variant. That call keeps no count, which leaves the party's caller to count the batch as one block.
- On a key that serves blocks, the party's caller does not start any batch through the calls of moulin-majority. Those calls take the same keys and anywhere from 4 to 32 attempts, in packed or unpacked form.

**The `host` module.** The host of each party runs its batches through `host`. The module starts a batch on a stored moulin-majority share, on the host's `Keys` bound to this committee and on a `Source` with their hedge, and it tests the party's ML-KEM key as moulin-majority's `host` does. The module frames context and message internally, and signs for no sharing other than the one the approval names. For a plain batch or the batch of four, it signs a key file only under the share's mark, the one that moulin-majority's `host` issues. The calls beneath `host` stay public and do none of these things. Their caller takes a share only from its session or store, records the sharing at the outset, and checks approvals against that record.

**The caller of the coordinator** hands the set of its task to `packed::ask`, which refuses a party's batch and also a set lacking a holder. A coordinator that has to use a set larger than the size the parties accept for a block does not shrink the set. Instead it proceeds with batches of four.

**Direct use of the maps.** A caller that uses only the maps provides shares of secret signs that are uniform and independent. It does not open the coin before all of them are fixed. It lets signs and coin serve one block, once. It keeps normal noise of the nonce's variance over `Profile::noise` in the honest dithers. The maps panic on vectors of a wrong length, so the caller tests the lengths of what arrives from other parties.

## Verification

Charon and Aeneas translate all files except the sealed layer with `host`, the start of the batch of four, the parties' side of the packed batch with its task and online calls, and the test build. One refinement proof builds on the translation. `Refine.MoulinLines.refines` ([statement](../../../lean/ties/Refine/MoulinLines/Statement.lean)) specifies the return values of the hash calls, fixes the constants of the suites, and relates the maps to the nonce of [the rejection theorem](../../../lean/MoulinTracked/Statement/Rejection.lean), for 64-bit words, both profiles, vectors of the stated lengths and values below $`P`$.

| Rust | Field of the claim | What it says |
|-|-|-|
| `profile`, `layout`, the sizes in `signs` | layout | the model's points, lines, classes and weights, the theorem's variance and noise ratio, and distinct places for all signs |
| `hash`, `signs::expand`, `signs::bit` | expand, Hashes | the labels, parts and lengths of section 4, with distinct inputs for distinct sessions, coins or directions |
| `sums::factors` | factors | both factors of each line on any values, and no result on public bytes of another length or on too few signs |
| `transform`, `paley` | Transforms, Mixer, mixes | the transform and its inverse times the length, the character, and the product with Paley's matrix |
| these calls in turn | nonce | on any weighted sharing, with the outer signs in it or apart, and given shares of the products, the result times the outer sign is the theorem's nonce |
| their inputs | played, carried | on uniform public bytes and secret signs the calls give one distribution, for which each bound of the theorem holds |

**Mutation tests.** Every mutant in mutants.tsv breaks the proof, and its harmless rows pass (one leaves the translation unchanged).

**Outside the proof** are the batches, their coordinator, the sealed layer, timing and wiping. No bound on forgery is carried to the code. The bounds that are carried are those of the rejection game, which has one distribution for all blocks. A key that also serves the batch of four is therefore outside them, although the obligations above require this batch after a failed set, which a cheater can force. The compiler, the translators and their models of Rust's library are trusted.

**Tests against the model.** Tests also check the maps against sampled values of the model, which [a short program](../../../lean/run/Lines.lean) prints to `vectors/lean.txt`.

## Limitations

This crate shares every limitation of moulin-majority and adds the ones given next.

**Repeated seeds and copied processes.** Following any of the three `start_unsealed` calls, just one repeated seed or copied process at one honest party can put the key in the hands of the coordinator and $`f`$ corrupt parties. A party therefore serves blocks and the batch of four only under the sealed layer, and refuses every task without it, since a party that takes batches both with and without the layer lets the coordinator choose the weaker. The sealed layer counts on a sound signer, by which is meant an honest signer whose seed is not repeated and whose process is not copied. Even a sound helper of a packed batch does not qualify. No theorem covers the layer around a block. `tests/repeat.rs` shows one attack on a repeated seed, which gives the key without the layer and fails with it while one signer is sound. The block count does not survive into a copy.

**Start rate.** Time is no guarantee that the cap on starts stays out of reach, for plain batches or packed ones. The host of each party caps its live blocks for each committee, which no call counts, and should rate-limit starts. It applies the limit coordinator by coordinator and committee by committee. It accepts starts only from coordinators that it admits, over authenticated channels, because otherwise a new name would receive a separate limit. The coordinator's caller stays below the limit even after failed sets.

**Memory and duplicated work.** A plain batch amounts to one complete block. At sets of 3 to 67 a party uses between 0.35 and 0.55 GB, and a dealer uses 2.2 GB at 3 of 128 on all parties. With 16 slots in a packed batch, the figure is 2.2 or 3.0 GB for a helper and 2.6 or 3.4 GB for a signer ([runs/memory.txt](runs/memory.txt)). The batch, the coordinator, the packed batch and `host` contain copies of code from moulin-majority. Besides, the coordinator blames the sender of a false piece without delay. Its replays go one party at a time. For a plain block, replaying consumes 0.37 to 0.54 GB (3 to 17 parties) on top of the replies it keeps, which can come to 35 MB per party at 35 directions and 45 MB at 18. With a packed batch of two slots at 7 of 10, it needs 0.62 and 0.81 GB over and above 0.44 and 0.51 GB, and with 16 slots on 97 parties the replies total 7.6 and 8.1 GB. In an honest plain block at 17 of 25, the coordinator's own peak is 1.8 and 2.4 GB. For a plain batch, moulin-majority's coordinator returns the same replies, and like this one it replays one party at a time.

**Constant time.** In its builds for x86-64 and x86-64-v3, `ct.sh` reports no secret-dependent branch, index or division in this crate. It exercises the maps of both profiles at full size. It also runs the module `host` on a small test suite, on the batch of four and on plain and packed blocks of four attempts. Its runs include signing key files on the unpacked forms, plain batches that end in disclosures and in handed tags, and a failed phase of the packed batch.

**Wiping** is a best effort. Running on a painted stack, tests/stale.rs finds no run of more than 8 old bytes, save for the cases listed next. The test covers sealed plain and packed batches of a small suite, plus the batch of four, at the parties and at the coordinator. It also goes through the results of the rounds of `host` in a passing batch, including where a plain batch ends in disclosures or handed tags. Its detection is limited to bytes not overwritten by any earlier call, in states and in freed blocks of up to 64 KiB. The exceptions are:

- Refused `host` calls go unsearched. In the unused portion of such a call's result, stale bytes from the caller's stack are left behind, 23 at most after a round and a larger number after a start or a request.
- In a batch, every result of the coordinator's rounds other than the one producing the batch contains hundreds or thousands of such bytes.
- A result of the coordinator's rounds in a phase retains up to 119.
- If a sealed round fails, 16 such bytes can survive in the last place of the coordinator's list of messages.

**The packed batch.** Tests are all that cover the packed batch, and no theorem ties it to its model. `vectors/runs.txt` and `vectors/packed.txt` capture runs of this code on a small suite, and no second program recomputes them. Listing and consumption of a packed batch happen through `packed::left`, `packed::sign` and `packed::ask`; `Batch::left` repeats numbers on such a batch. In moulin-majority, the calls that start an online phase, key-file calls among them, specify no block. They reject any batch with more than 256 attempts, and the packed batches of both suites all exceed that number. A packed batch signs no key file, so the file for a key must come from a plain batch or from the batch of four. With no such file the committee cannot pass its key on, and the shares stay with older committees.
