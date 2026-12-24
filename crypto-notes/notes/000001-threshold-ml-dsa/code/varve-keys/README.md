# varve-keys

In this crate, a timelock on [Varve](../varve/) gives each keyed view one ML-KEM-1024 key. The committee generates the secret key as Shamir shares, drawing its random signs from opened squares, and publishes that secret behind a one-time pad that is revealed by the votes on the view. Senders run ML-KEM with no modifications. For the design, see the [page](../../ideas/seeds/varve-keys.md) and the [specification](../../specs/varve-keys.md).

## Assumptions

Of the $`N`$ parties, $`f \lt N/3`$ are corrupt. The security argument assumes that ML-KEM-1024 and ML-DSA are secure and models cSHAKE256 as a random oracle. No trust is placed in the coordinator that carries the log. There is no progress without a timely log, and a plan that treats the log as timely makes safety depend on it too. The caller's obligations follow [below](#duties-of-the-caller).

## Building and testing

```
cargo run --release -p varve-keys --example demo
cargo test -p varve-keys
```

`cargo bench -p varve-keys --bench rows` prints the costs for each key at five sizes, and [benches/rows.out](benches/rows.out) holds its bytes and rounds. The rows of `mutants.tsv` are small changes to the source. `cargo test` fails under any row marked kill. The row marked pass is a control.

## Correspondence with the specification

| Step of the specification | Function |
|-|-|
| Join, deal, check | `batch::Member::{round, deal, state}`, on `varve::{deal, count}` |
| Extraction, squares | `batch::{extract, squares}`, `Member::{spread, gather}` |
| Go or void, replay | `Member::{decide, follow}`, `blame::replay` |
| Matrix seed, secret | `secret::{matrix_seed, secret}` |
| Key, certify | `batch::{keyed, add_key}`, `Member::show`, `ring`, `secret::pack`, `key::Keys` |
| Sealing | `key::from_path`, `Key::{seal, seal_with}` |
| Opening | `Key::{released, open}`, `Opened::unseal` |

The code's names do not all match the specification's. In the code, `sid` is the specification's sid_0, `run` is sid, and the run of a batch's frame is bid. For a view that is not keyed, the caller gives `from_path` an empty leaf and `Keys::top` as the path, so that the root is tested for that view too.

## Duties of the caller

### Participation

- Begin a batch after a final block has named the table's root. Hand each call a setup built by `Setup::new`, along with the identity that ran the session. `round` does not compare the identity with the listing, and with any other identity the signature on the root does not count.
- The parties that are corrupt or left out of a batch number at most $`f`$ together. A named party is left out in every case, and an absent or silent one only under a plan that treats the log as timely. When this condition is broken, $`f`$ cheaters can shift squares without anyone noticing, and then no bound holds for the key before the view opens, no reader accepts the secret, and the cheaters can decrypt when the view opens ([proof](../../proofs/varve-keys-phase.md#4-one-party-too-many)).

### The log

- The log and the name of the session must fulfil [Varve's duties](../varve/README.md). A timely log excludes an honest reader if it admits a post that is missing any of its parts.
- It falls to the log to cap the size and number of posts from each sender, because the crate verifies every post of a delivery and imposes no cap, and a flood makes honest parties late.

### Calling a member

- After `TooFew`, repeat the call on the member with all of the batch's posts to date. Drop the member at a deadline, and before the epoch's first vote; doing so erases its points. The same rule applies to a carry returned by `Member::new`. A carry cannot be rebuilt from its stored bytes, nor set back to an earlier batch. Keep members and carries in memory only: never resume one from a stored copy of the process, and never restart a party on old fresh bytes, since a cloned or reset process exposes its party ([proof](../../proofs/varve-keys-phase.md#4-one-party-too-many)).
- If the log is timely, `round` returns `TooFew` until the delivery includes the member's own last post or T voids, other than in the step following its decision and on a torn delivery (`Malformed`); for a void batch, `finish` returns `TooFew` until some delivery that is not torn includes the member's own seed. With a timely log, a call made after `TooFew` waits for the next deadline and takes the log as of that position.
- When the log is timely, `round` (up to the results) and `finish` take the full log up to a position common to all.
- If a member's seed misses the replay's deadline, or its delivery at the replay is torn, the member is dropped and does not start another batch.

Since the game on rounds runs the inner calls, its bounds reach `round` and `finish` only when the log is not timely. The bounds on blame and progress speak of a timely log, so for these two calls they rest on [the proof on paper for the waits](../../proofs/varve-padding.md#2-the-theorem).

### Keys and votes

- Before its signature on the keys' root leaves it, a signer stores those keys (`keys`), and it serves them as it serves the table.
- A voter accepts the root of the keys only if it holds that root's leaves and `certified` succeeds on the fixed table's root. With `from_path` checking no signature, $`T`$ corrupt voters of the preceding epoch can set a root of their choosing and read whatever is sealed to it.

### Senders

- The root to use is the one that is final for the view's epoch. To `seal` or `seal_with`, pass the setup of the running or the next epoch and, with it, the highest view of that epoch that may be open. Form this view as [step 2 of sealing](../../specs/varve-keys.md#3-sealing) says, with the views that consensus admits ahead, a lag and a test of the latest block against a clock, since the calls only compare it with the key's view. Give `seal_with` the output of Encaps on the `ek` of the same `Key`.
- Supply secret coins that never repeat: neither call hedges or tests the coins, and an opened view reveals them ([step 3 of sealing](../../specs/varve-keys.md#3-sealing)). To derive them, hash a long-term secret and fresh bytes (each drawn as at least 32 uniform bytes), the key, the run, the view, the label and the message, encoded injectively under your own label, and do not use the secret or the fresh bytes for anything else ([why](../../proofs/varve-keys-many.md#8-limits)).
- Wipe the message, the fresh bytes and the coins, and the shared key that was passed to `seal_with`.

### Readers and the application

- A reader indexes each `Opened` by its epoch and view. `None` from `from_path`, `released` or `open` is no verdict; a view with no key (`Some(None)` from `from_path`) and `None` from `unseal` are refusals ([opening](../../specs/varve-keys.md#4-opening)). The caller must supply the refusal for an epoch whose predecessor ended without a root of keys, as that refusal depends on the chain.
- The application composes labels out of fixed-width fields, the sender's first, authenticates epoch, view, label and bytes jointly as a single object, and tests that the signer is the sender whom the label names. The only messages it counts are those in final blocks that come a margin of views before the target, judged by the view in the block's body, on an engine and blocks that comply with section 5 of the specification. Once the view has opened, it keeps the released secret with the leaf and its path.

## Verification

The source is translated into Lean. Each claim about a call says that, under the premises it sets out about the setup and the inputs, the call returns and its result is fully determined, with these exceptions: the collisions listed in its row; the order of a member's record and of the entries carrying its marks; the order of the named and the silent parties (and therefore also of the parties the next carry leaves out); ten fields of a member whose batch ended void (including its frame, its record and the coins of its signatures); and which kind of abort `round` returns under a differently named carry ([statements on batches](../../lean/ties/Refine/Seed/Statement/Batch.lean#L425 "Refine.Seed.Batch.Recorded")). A hash that outputs values does not return unless enough of them appear in its output. It is a premise of the claims that calls to ML-KEM, and to the hashes that draw values, return. [A witness](../../lean/ties/Refine/Seed/Witness/Bodies.lean#L101 "Refine.Seed.Witness.bodies_meet") shows that the bodies of the hashes meet this premise if each stream holds 2^32 values below 3,329 (256 for SHAKE128) ([bounds in Lean](../../lean/BOUNDS.md#s47)). There is no bound on either loop: the hash keeps drawing values until it has enough, and the sampling loop in the ML-KEM library is left untranslated. Where such a call would not return, the claim has nothing to say ([ML-KEM](../../lean/BOUNDS.md#s69), [Varve's hashes](../../lean/BOUNDS.md#s82)). The claims on batches also ask that no seed give a [blank](../../specs/definitions.md#blank-keys) ML-KEM key. The [statements](../../lean/ties/Refine/Seed/Statement.lean) on calls hold when any functions are substituted for the hashes, ML-KEM and ML-DSA, so long as the substitutes satisfy the premises that each claim names. Some of those premises concern what ML-KEM computes. The bounds of the games model the hashes as random oracles.

| Rust item | Lean theorem | What it refines |
|-|-|-|
| `secret` | [secrets](../../lean/ties/Refine/Seed/Proof/Keys.lean#L749 "Refine.Seed.Proof.secrets"), [packs](../../lean/ties/Refine/Seed/Proof/Keys.lean#L752 "Refine.Seed.Proof.packs") | `Keys.secret`, `rho`, `pack` and `unpack` |
| `ring` | [transforms](../../lean/ties/Refine/Seed/Proof/Ntt.lean#L753 "Refine.Seed.Proof.transforms"), [convolution](../../lean/ties/Refine/Seed/Proof/Conv.lean#L164 "Refine.Seed.Proof.convolution") | FIPS 203's NTT, and the product modulo X^256 + 1 |
| `Key::seal`, `seal_with`, `open`, `Opened::unseal`, `released` | [seals](../../lean/ties/Refine/Seed/Proof/Lock.lean#L858 "Refine.Seed.Proof.seals"), [unseals](../../lean/ties/Refine/Seed/Proof/Lock.lean#L866 "Refine.Seed.Proof.unseals"), [key_opens](../../lean/ties/Refine/Seed/Proof/Lock.lean#L869 "Refine.Seed.Proof.key_opens"), [releases](../../lean/ties/Refine/Seed/Proof/Lock.lean#L872 "Refine.Seed.Proof.releases"), [verdicts](../../lean/ties/Refine/Seed/Proof/Links.lean#L91 "Refine.Seed.Proof.verdicts") | `sealMsg`, `openMsg` and `verdict`; a key of another session seals nothing |
| `Keys`, `leaf`, `from_path` | [key_tree](../../lean/ties/Refine/Seed/Proof/Lock.lean#L874 "Refine.Seed.Proof.key_tree"), [key_new](../../lean/ties/Refine/Seed/Proof/Lock.lean#L878 "Refine.Seed.Proof.key_new") | the keys' tree, on any bytes; a view that is not keyed needs the top |
| `Member::new`, `round`, `finish`, `keys`, `blame` | [claim](../../lean/ties/Refine/Seed/Proof/Batch.lean#L10 "Refine.Seed.Batch.Proof.claim") | the machine `Seed.Phase`, step by step, with its waits and its replay, except for a collision of digests and, on a timely log, a wait for the member's own post or seed; a refused carry comes back unchanged |
| `hash` | [claim](../../lean/ties/Refine/Seed/Proof/Hash.lean#L785 "Refine.Seed.Hash.claim") | cSHAKE256 under the labels, SHA3-256 and SampleNTT |
| `hash`, its inputs | [claim](../../lean/ties/Refine/Seed/Proof/Apart.lean "Refine.Seed.Apart.claim") | each call under a label of this crate absorbs a string that fixes all its arguments and that no call under a label of `varve` absorbs, for batch numbers below 256, views below 2^32 and labels below 2^61 bytes; no game reads its tables from one random function at these strings |
| the game on `Member::step` and `Member::blame` | [bounds](../../lean/ties/Refine/Seed/Proof/BatchTop/Bounds.lean#L16 "Refine.Seed.BatchTop.Proof.bounds"), [on_code](../../lean/ties/Refine/Seed/Proof/BatchTop/OnCode.lean#L10 "Refine.Seed.BatchTop.Proof.on_code") | the bounds of the phase's game with a real KEM and real digests at the raised counts of a wrapper, plus ML-DSA forgery (with coins that the caller gives) and collision terms, for random oracles on objects, a KEM whose coins spread over keys and ciphertexts (two premises) and classical adversaries; the bound on a jammed replay is trivial from about 2^87 calls or, at 128 parties and 2^10 entries in a delivery, 2^67 rounds |
| the layout of keys in a batch | [claim](../../lean/ties/Refine/Seed/Proof/KeyForms.lean#L535 "Refine.Seed.KeyForms.Proof.claim") | the list opened on true values holds the model's keys and offsets, and the values that the simulator gives its challenger open to FIPS 203's keys on uniform bits under the seeds of uniform digits |
| the same layout, indexed by view | [claim](../../lean/ties/Refine/Seed/Proof/KeyEpoch.lean#L302 "Refine.Seed.KeyEpoch.Proof.claim") | the code's forms give the list of step 9 and meet the premises of the model's epoch theorem on the keys phase, whose bounds are not carried to the code's rounds |
| the games on `seal`, `open` and `unseal` | [one_hidden](../../lean/ties/Refine/Seed/Proof/LockTop.lean#L204 "Refine.Seed.LockTop.Proof.one_hidden"), [many_hidden](../../lean/ties/Refine/Seed/Proof/LockTop.lean#L394 "Refine.Seed.LockTop.Proof.many_hidden"), [code_opens](../../lean/ties/Refine/Seed/Proof/LockTop/Tables.lean#L177 "Refine.Seed.LockTop.Proof.code_opens") | the bounds of `Timelock` and `LockMany`, for ideal keys, honest senders with uniform coins, ML-KEM calls that are the model's, random oracles and classical adversaries; `many_hidden` also takes an ideal dealing, ideal capsules and distinct runs fixed ahead under one well-formed setup |
| an honest run, its session on the calls behind varve's `Member::at`, `round` and `Voter::on` | [honest_batch](../../lean/ties/Refine/Seed/Witness/Batch.lean#L78) | a session and its first batch end with certified keys, which the votes' values open, and a sealed message unseals if Decaps gives the key that Encaps gave; all parties are honest, no call of ML-KEM or ML-DSA fails by chance, some view gets a key and no key of the batch is blank |

The [game on rounds](../../lean/ties/Refine/Seed/Statement/BatchTop.lean) lists what is still modelled. Batches and sealed messages have their bounds stated in two separate games, the one for sealed messages under ideal keys; neither game extends to `seal_with` or transfers the epoch's bound to the code. The game on batches takes what the session leaves as given, so no one game joins session, batches and sealed messages. `mutants.tsv` records source changes that the proofs reject, plus one harmless change that leaves every proof intact. The compiler, the translators, their models of the standard library, ML-KEM, timing and wiping fall outside the proofs.

## Limitations

- A cheater that lies and later withholds its seed is counted as silent. If the log is not timely, the phase is left waiting, and one cheater can stall it or waste its batches while going unnamed.
- Void batches are replayed only inside members. The crate has no call through which an outsider could run the replay described in step 7 of the specification. Absent a timely log, members can name different parties, in which case the phase waits.
- On a timely log, each cheater can void one batch, and $`f`$ cheaters can accordingly force up to $`f + 1`$ batches, of which all but the last involve a replay. For each party, a replay means about $`N`$ times its own work.
- The keys are generated without the seed of FIPS 203, which leaves a reader needing a library that can import an expanded key.
- No views have keys except the keyed views of a prepared epoch. A member follows go only on squares that it decodes from posted results, but step 7 of the specification also takes squares from anyone.
- A batch's values all stay in memory until the batch ends, and wiping them is best effort within Varve's limits. When a void batch reveals a seed, that seed counts as a post.

## See also

- [Lean model](../../lean/Seed)
