# glaze-lasting-levers

## Overview

This crate implements [the specification](../../../specs/glaze-lasting-levers.md) of Glaze on a lasting engine key with six levers, which are six optimisations of the preprocessing session. All $`N`$ parties generate one store jointly, without a dealer. Any listed set of $`T`$ or more parties can then sign for a stock (unmodified FIPS 204) ML-DSA-65 or ML-DSA-87 verifier. Signing uses a small pool that is generated when the message arrives. Up to $`T - 1`$ parties may be corrupt, the coordinator is untrusted and no helper is used.

Samples, set-up, store and the proof of a score are those of [glaze-lasting-samples](../lasting-samples). The session is section 6 of [the specification on samples](../../../specs/glaze-lasting-samples.md) with six changes:

- only the top bits of a product are transmitted;
- products of two samples are computed;
- constants are set by the size of the session, and sums of samples are returned short;
- later blocks open on a word;
- hashed weights replace a toss;
- in the classes that select it, the projections come from a hash too.

For the idea, see [the page](../../../ideas/test-hidden/glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session). For the security argument, see [the proof](../../../proofs/glaze-lasting-levers.md).

## Assumptions

The assumptions are those of glaze-lasting-samples. The caller is bound by the duties of [glaze-lasting](../lasting), by those of section 9 of the specification on samples and by section 6 of the specification of this crate:

- Restrict a key of the plain form to this crate, with its set-up and its load of the store, at all parties and under every record of a description, and keep the restriction in force after a drop or a lost name. To any test, such a key is indistinguishable from a plain key for glaze-joined or glaze-lasting. The rule bars set-ups of glaze-lasting, keys whose entry names a form other than that of their deal, and keys from [version 4 of key generation](../../../specs/glaze-joined-forms.md#5-key-generation-version-4), and it restricts trials to the store.
- Hold one load of the store at a time. All pools on it share one list of records (the marks of the specification, which `Loaded::marked` returns) and one count of starts.
- Keep the store secret while recordings matter. A drop does not end this duty.
- Never copy a process, roll marks back or repeat bytes and a count. One repeat in a set-up is all a corrupt partner needs to learn the party's own secret ([demonstrated](../../experiments/attacks-glaze/tests/lasting_samples.rs)).
- Run only builds that pass the vectors, because two builds that differ in a formed value mark honest provers ([demonstrated](../../experiments/attacks-glaze/variants/lasting-samples-other-build.toml)). [lasting-without-lab](../../experiments/lasting-without-lab) runs part of the vectors on a build that lacks `lab`, within the limits it states.
- The caller chooses the class, the tree and whether the pool runs one block ahead. It passes each reply of a session to the library exactly once, in order. All parties' callers fix beforehand the kinds of pool that they approve; no test enforces this, and the bound is set by the worst kind. The caller lets its party start no more than $`2^{54}`$ pools and set-ups over a dealt key or all keys of a description (section 6 of [the specification](../../../specs/glaze-lasting-levers.md#6-duties-limits-costs-and-test-vectors)).

`support/host.rs` holds a sample host, the machine or program that runs a party on its disk. It meets the duties concerning disk, counts and order, except for the secrecy of the store and all that depends on how the disk is operated. Both the file of counts and the file recording the number of openings carry a digest. A count below one already seen in the same opening is refused. A damaged file blocks the opening until the operator deletes the folder and supplies the kept counts, and doing so loses the store. Every host needs to behave the same way, since with a stuck or chosen source a count that falls within an opening repeats a start. Store names are not compared by the sample, nor does it run a trial pool or keep stops. It records a word for the form. Because an empty folder accepts this word regardless of what the key has been used for, the caller must additionally keep the word and the counts somewhere off the disk. On taking the key, the caller sets the word and checks it at every opening, including openings by a host of a different form. Before a start of a set-up or of a pool, it lifts the kept count of such starts above the sample's, and at every opening it hands both kept counts to `Disk::folder`. `tests/common/run.rs` contains a sample honest coordinator.

The aborts are those of glaze-lasting, and two of them have a meaning of their own here. `Abort::Column` reports a failed test on digits of any kind, or a long key too large for its bits. `Abort::Proof` reports a malformed part of a proof, or one that exceeds the bound on z or is not on its node.

## Running

```
cargo run --release -p glaze-lasting-levers --example demo          # 7 of 10: keys, set-up, two sets sign, a record (3 min on 8 cores)
cargo run --release -p glaze-lasting-levers --example after-setup -- rows=142 setup=1   # the first session on a new store against later ones
cargo test -p glaze-lasting-levers
cargo test --release -p glaze-lasting-levers --test caps -- --ignored --nocapture   # all classes at their caps (30 core-minutes, 6 GB)
cargo bench -p glaze-lasting-levers --bench rows -- quick
cargo bench -p glaze-lasting-levers --bench rows -- rows=142 setup=1   # 17 of 25 on groups of four; hashed=1 saves a round
cargo bench -p glaze-lasting-levers --bench rows -- rows=147 blocks=6 groups=1   # 13 of 19; rows=211 is 7 of 10 on ML-DSA-65
python3 tools/test-mutants.py glaze/lasting-levers --skip the_copies_differ
```

The set-up is measured apart (`setup=1`) and does not enter the figures for a first signature.

## Code layout

| Step | Code |
|-|-|
| Classes, vectors and products of two samples, the matrix of the early test | `class`, `ring`, `matrix` |
| Slots and products, the program of a block, the claims of a call | `layout`, `program`, `claims` |
| Upload, Project, the early test, Multiply; sums and carries; Check | `Session::upload` to `multiplied`; `Sums`, `Carries`; `check` |
| A pool and its chain | `pool::Request`, `chain`, `Signer::start`, `round`, `resume`, `coordinator::Pool` |
| Commit to Answer | `Signer::commit`, `reveal`, `score`, `prove`, `weigh`, `answer`; `coordinator::Block` |
| Member, set-up, store, samples, the proof of a score and all arithmetic below | files of four other crates |

## Verification

The proofs are in Lean, in the module Refine.GlazeLevers.Main. They are refinement proofs for the translated default build, with 64-bit words. The theorems establish that the code computes a byte-level text of the specification, and this text makes no statement about games or probabilities. No call panics on any input listed in its theorem. Every call terminates, except possibly where a rejection-sampling draw fails to. Like the code, the model of FIPS 204's challenge sampler reads no more than 256 bytes of its stream. Beyond those bytes, the code and the text continue with a lighter challenge, and the Verify statement in `coordinated` is silent; it further requires that each entry of ExpandA end within 336 candidates ([bounds](../../../lean/BOUNDS.md#s4)). Lengths are further premises of the theorems `signed` and `histories`. Tasks, requests and the approved message must be shorter than $`2^{32}`$ bytes, and each reply of a session shorter than $`2^{31}`$ bytes. These two theorems do not cover a call on a longer string, nor the signer and load after such a call ([bounds](../../../lean/BOUNDS.md#s93)). The theorems for `Member::of`, the set-up, the store and the proofs are found in [glaze-lasting-samples](../lasting-samples).

| Theorem | What it states |
|-|-|
| ringed, projected | classes, transforms, vectors, products on pairs of samples, top bits, the slots of carries, the matrix, its products and K2 compute the text; a matrix that passes K2 has the bound of its class |
| laid, chained, coined, completed, weighed | layout, chain, program and lanes compute the text; in the text each value has its own slot and no product stands twice; on true squares of sources that are not zero and of masks, true crosses and true openings, the last opening of a coin is $`E - u`$; on true differences the gap of a lane weighs the errors of openings, squares and spare sum, under weights that may be zero |
| planned, stepped, checked, guarded, summed, pooled | plans, each step of a session on replies that passed the channel's test of form, each call of Check and each due round of a pool compute the text, on the party's own store; in the text accept and Multiply show no verdict while a write is owed on this value of the load, records are made just on failed digit tests, members read the quotients and carries that the coordinator packs, its sums pass their tests, and on shares that add up to $`T + Qc`$ the carry is $`c`$ just if $`T`$ and the rounding of the top bits add up to a value in its room, from $`-Q/2`$ to under $`Q/2`$ |
| signed, ruled, histories | on a built group in the plain form and a tested key (keyed in glaze-lasting), each call of a signer computes the text, on the party's own store, requests in the ranges of `Request::new` (with the attempts of the row if they bear the group's steering name), strings under $`2^{32}`$ bytes, and each reply of a session under $`2^{31}`$ bytes ([bounds](../../../lean/BOUNDS.md#s93)); between starts each step of a block passes at most once and in order, a group serves one call, Prove takes a ready block, a response has its gates, Check and the proofs before it, and masks cancel on equal pair keys |
| coordinated, met | each call of the coordinator computes the text; in the texts its requests from Prove to Answer, on replies of the right lengths and frames, have the form that signers read; if the group holds the matrix of its key, Verify of FIPS 204 with the empty context rejects no signature that is combined on a pick of steering for its message |

The proofs leave out the compiler, the translators and their models (among them [this crate's model of `i128::abs`](../../../lean/ties/Rust/GlazeLevers/Models.lean)), and the hashes of the engine's channel, of tosses, of chains and under the matrix (calls to moulin-core with no stated law). The same goes for the supplied maps of moulin-mpc, the allocator, debug assertions, timing, the wiping of the stack and of dropped values, the feature `lab` and the sample host.

The translation is run on an edited copy (`translate/shared.py`), in which files included by path become modules of their own crates. Since the script is a pattern matcher over the text, it protects only against mistakes, and a path in a form that its patterns do not recognise can get through. Under the flag of the translation `error::Wiped` is `Box` and `error::WipedVec` is `Vec`, which puts their calls outside the proofs as well. Any other wiping container is mapped to the value it holds. A load is named by a number supplied by an external call. In the theorems all loads consequently share one name, while in the code each load has a distinct name. Hence a call running on the party's own store is taken as a premise.

The theorems say nothing about secrecy, nor about whether names and fresh bytes are new. They do not show that a draw by rejection sampling terminates, that a drawn matrix passes K2, that the products of a session are correct or leave a carry its room, that honest members pass a digit test, K3, K4 or K9, or that an honest pool finishes. In the text, the tables for samplers, for shells and for the signed test are extracted from the code. On chosen keys, witnesses go only as far as the start of a pool.

## Tests

[A second program](reference), written from the specification, replays the test vectors with the marked lines as inputs (`bash check.sh reference levers-ring levers-coins levers-session levers-signing`). That program's page lists what it takes from the code. Files included by path are tested in the crates they belong to, and here where only a session, a call or the stack shows a change. `mutants.tsv` lists changes to this source that each broke a proof, along with harmless changes that broke none.

| Claim | Test |
|-|-|
| Classes match the script of the proof, products of two samples match their definition, and coins are correct for all chains and both combs | `ring`, `coins` |
| Squares and crosses are correct in all six classes, and also on the full form at the caps on slots, products and groups, in one session each with 5, 17 and 32 signers (ignored by default). In those sessions the spread of carries was within 2% of the figure in the script of the proof, with its phase term halved for crosses, and no carry used more than 0.82 of its room of $`Q/2`$, rounding included | `session`, `caps` |
| Attacks (plays) against five of the seven rules that the proof says must not be dropped fail, and succeed once the driver drops the rule or hands over the pad that it adds | `plays` |
| Tested rows of the input tables are refused alongside a twin that passes, and formed values are recomputed from the specification or pinned | `coins`, `session`, `signing`, `vectors` |
| A block is proved only after its own last openings and on its own digest, and a handed value or proof under a valid tag that fails the digit test of a session or a call is recorded against its prover; no step runs while a write is owed or on another load, and records and counts outlast a restart; the sample host syncs in order and sends nothing after a failed sync | `session`, `signing`, `host`, `synced`, `vectors` |
| Stock verifiers accept the signatures: at small sizes in all classes, and on the full form at 7 of 10, 13 of 19 and 17 of 25 in both formats, and at these three sizes also on stores produced by a set-up | `signing`; demo and benchmark |
| Builds without test features, also under the flags of the translation, give the same set-up and signatures in each class at 5 of 5, and the same few refusals | [a separate crate](../../experiments/lasting-without-lab) |
| Altered messages cause no panic, no record and no false signature in [all 33,924 cases of two runs](runs/hostile.txt) (`HOSTILE_SECONDS=0`, about 6 processor-hours); a default run samples 20 seconds of each | `hostile` |
| The strings of a start, the early key of the coins, the key of draws, the phase, shares of products, exact directions, latents, shells and exact radii are erased in time | `erased` |
| The boxes, and the lists with empty places, that hold a signer's state are overwritten when freed; no freed block of up to 1 MB holds more than 8 consecutive bytes of a stack that is painted up to the first wipe of a call, and neither does the box of a new signer or of a new host on in-memory files | `boxes` |
| Each call of member, store, set-up and signer leaves under 1 kB in its dead frames, with no 24 consecutive bytes of a key, digest or stream and no residue modulo Q, in all six classes, and uses under 1 MB of stack | `stack` |
| The code of the sample host differs from that of glaze-lasting only in the named places, and that of the other copies only in the pinned places; the list below runs without these tests | `shared` |
| Each listed change fails a test | `tests/mutants.tsv` |

## Limitations

The limits of [glaze-lasting](../lasting) on the sample host and those of [glaze-lasting-samples](../lasting-samples) hold here. When $`N = T`$, the probability of a false record by a missed key in a session is below $`2^{-40.8}`$ at the caps (747 values, 32 signers) and below $`2^{-41}`$ with 30 signers or fewer. When $`N \gt T`$, with a dealt key or after one run of key generation, this term is below $`2^{-47.5}`$ at these caps, beside the other terms of [the theorem](../../../proofs/glaze-lasting-samples-state.md#5-false-marks-and-progress). Further limitations are listed below.

- Carries, crosses, sums and hashed weights cannot be switched off, and there is no class W in the code. The cap on slots depends on the class (4,096, 16,384 or 65,536). The crate offers no refresh, refill or move of a store.
- The coordinator accepts a handed part of a proof at any length up to 65,535 bytes.
- A false carry ends the pool, and no blame is assigned. For an honest session with five or more signers, the probability of one is below 0.3%, [estimated](../../calc/variants/lasting_samples_levers.py) on the assumption that the values are normally distributed. In 3,000 sessions on the small form, with slots, products and signers at the caps of class A, which leave carries the least room, four saw a false carry and one ended at K3 (`CAPS_RUNS` in `tests/caps.rs`, [report](runs/false-carries.txt)). At the cap of its class an honest matrix fails K2 with probability under 0.4%, by the estimate in section 2 of the specification. Run alone, K2 refused none of 21,504 matrices at the caps of the six classes ([report](runs/long-matrices.txt)).
- The features `lab` and `insecure-engine` open what they open in glaze-lasting-samples, and the tests, examples and benchmarks here switch both on.
- The shares of slots stay in memory until the pool ends. With one block ahead, the shares of products of all blocks stay until the last block is ready or the pool ends. The store and the pair keys rebuild the shares of slots and of products from the messages of the session, during the pool and after it.
- `pool_freed` exercises class A on two blocks. `pool_freed_hashed` exercises class C′ on three blocks, of which one opens on a word. Only class A is run by `pool_wipe`, `erased` and `boxes`, while `hostile` runs classes A and A′.
- The plays are run at a small form on sessions, programs and lanes only, without going through the pool and signer. In some of them the test forms the digest itself, and `signing` confirms that the pool puts z, the sums, the listed samples of y and the openings into it. The play on a block's digest moves later openings only; the proof also moves squares. No play is written for $`L`$ (the code does not hold it) or for the range of quotients (their encoding has no room for a long one).
- The timing check `bash ct.sh glaze-lasting-levers` finds no branch, index or division on a secret in a load, in a pool of two signers with a block on a word and one call in each class, or in a failed digit test. It runs on x86-64 and x86-64-v3, for the small form and, when `CT_FORM=full` is set, for the full one. The list of marks counts as secret until its write is reported, as in glaze-lasting.
- In the response step, a signer reads the nonce, its share, the scale, the pair keys and the label a single time, without checking them for faults. With $`T - 1`$ cheaters alongside, one fault at that point can expose the share and produce a forgery ([the attack](../../experiments/attacks-glaze/variants/answer-faults.out), run on glaze and on this crate). The test described in [the page on faults](../../../proofs/glaze-faults.md) is not performed by this crate.
- This crate includes files of glaze-lasting-samples, glaze-lasting, glaze-joined and moulin-core by path, and changing those files changes the crate. The files in this crate proper are adapted copies of glaze-lasting's, with the exception of `class` and `chain`. A code change made only in one of their sources, `lib.rs` excepted, makes the copy tests here fail, within the limits stated in [glaze-lasting](../lasting).

## See also

[Measured rows](../../../benchmarks/designs/glaze-lasting-levers.md).
