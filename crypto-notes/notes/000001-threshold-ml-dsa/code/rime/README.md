# Rime

The rime crate implements Rime, a T-of-N threshold signer for groups of at most five parties (at most ten in some variants). An unmodified FIPS 204 ML-DSA verifier accepts its keys and signatures. For suites 1 to 12, the crate implements the definitions in the [specification](../../specs/rime.md) and its [variants](../../specs/rime-variants.md). Suites 13 to 19 exercise three ideas that the note puts forward without proof. These are specified as [one round with no stamp](../../specs/rime-one-round-plain.md), [clear Rime](../../specs/rime-clear.md) and [shaped Rime](../../specs/rime-shaped.md), and the crate computes what those files define. For the design, see [the page](../../ideas/test-split/rime.md). The [proofs](../../proofs/rime.md) give the security argument, the [Lean statement](../../lean/Rime/Statement.lean) writes out the main theorem, and the [measured rows](../../benchmarks/designs/rime.md) report the costs.

The key is a sum of short pieces, which correspond one-to-one to the sets of T - 1 parties. The parties outside a set all hold that set's piece, so among any T parties each piece has a holder. Signers run the rejection test locally, each on its own share.

## Running

```
cargo run --release -p rime --example demo [SUITE T N]
cargo test -p rime
cargo bench -p rime --bench rows [-- quick | T-of-N ...]
bash check.sh reference rime rime-tests rime-narrow rime-shaped rime-clear
```

SUITE is one of the bytes in the suite table below. Add 128 to it for bound sessions. The first three commands draw their shared runs from tests/common, and the last runs the Python reference against the vectors and against literals in the unit tests.

The bench times key generation with the delivery of the recovery data, the acknowledgements and the coordinator's load of the key. It times key generation without identity_key or describe_with, which create the long-term identities and the description.

Before each message, one session is committed and counted under store-pool. For a repeat, the Commit is counted as online, and the first Offer's round has a row to itself. In the open and clear forms, other parties step in for suspects, and accordingly a party's mean time is an average over the T signer places.

## Suites and functions

| Byte | Suite |
|-|-|
| 1, 3 | Masked responses at ML-DSA-65 and -87, with pieces drawn as FIPS 204 draws a secret key (the default) |
| 2, 4 | The same, with accept bits first. On an approved message the notion of signing is weaker: an announced attempt counts as signed |
| 5, 6 | Masked responses, Gaussian pieces |
| 7, 8 | Accept bits first, Gaussian pieces, share estimates and keys from seeds, up to 7 of 10 |
| 9 | The open form, in which an honest coordinator names a signer whose message fails its tests |
| 10 | One round after the message, with a stamp in the context |
| 11, 12 | As 2 and 4, with keys from seeds, so that a lost device can be repaired |
| 13 | [One round after the message with no stamp](../../ideas/test-split/one-round.md#one-round-rime-with-and-without-a-stamp): the coordinator searches a salt, and the signature is an ordinary one |
| 14, 16 | The [clear form](../../ideas/test-split/rime-cheaters.md#clear-rime-masking-the-fractional-part) at ML-DSA-65 and -87: the pieces of suites 1 and 3, responses that the coordinator can test, and disputes, in two rounds (mode 0) or with outcomes first (mode 1) |
| 15, 17 | [Shaped nonces](../../ideas/test-split/rime-shorter.md#further-optimisations) at ML-DSA-65 and -87. These use the steps of suites 1 and 3 with nonces a little wider along the share's multiples, and a test that corrects for this, so that sessions need fewer attempts. Bound sessions only (rime::shaped) |
| 18, 19 | The same, with accept bits first |
| + 32 | Fewer attempts: the description names K, and sessions are smaller and fail more often (suites 1 to 8, 11, 12, 15, 17 to 19) |
| + 64 | Wanted attempts: one signer, co-located with the coordinator, answers first. The others answer only the attempts that it accepted (suites 1, 3, 5, 6, 15, 17, with T of 3 or more) |
| + 128 | Bound sessions. In signing, a copied state or repeated fresh bytes open nothing on a side branch and give no second response on a nonce while one co-signer is sound and is never corrupted, then or later. In key generation, one sound run stops a planted key if its party is never corrupted, then or later. Both rest on paper proofs ([Theorems 4 and 5](../../proofs/rime.md#4-the-theorems), [keys from seeds](../../proofs/resets-rime.md#5-keys-from-seeds)). Available in suites 1 to 8, 11 and 12, and always on in 15 and 17 to 19, where it is a conjecture that these proofs carry over |

| Step of the specification | Function |
|-|-|
| Group description, identity keys | describe, describe_with, description_id, identity_key |
| Key generation, rounds 1 to 4 and the certification | KeyGen::start, reply; the coordinator's Relay::round, finish |
| Check, Recover, Load | group, Signer::recover |
| Acknowledgements and confirmed data | Signer::acknowledge, confirm, check_confirmed |
| Offer, Commit, Reveal, Sign, Respond | Signer::offer, commit, read_reveal and reveal, sign or flag, respond_to |
| Coordinator: sum, steering, Combine | Session::begin, committed, reveal, revealed, signed or flagged, responded |
| Wanted attempts | Session::revealed_first, follow; Signer::sign_wanted |
| Open form | OpenSigner::recover, acknowledge, offer, commit, read_reveal and reveal, sign; OpenCoordinator::new, offer, begin, committed, reveal, revealed, signed, answers, forget, signers, order, suspects |
| Clear form | ClearGroup::new; ClearSigner::recover, acknowledge, offer, commit, read_reveal and reveal, sign, respond, attest, accuse; ClearRevealed::close; ClearCoordinator with the calls of OpenCoordinator, want, responded, attested and accused |
| One round, with a stamp | Signer::commit_once, bind, ask and sign_once; Batch::begin, committed, Listed::bind, bound, Ready::sign, Signing::signed; verify_stamped |
| One round, with no stamp | Signer::commit_once, ask_plain and sign_once; Batch::begin, committed, Listed::sign_plain, Signing::signed |
| Two signers in one round trip | Session::pair_request, split_reply; Signer::read_pair and reveal_and_sign or reveal_and_flag, which ShapedSigner has too; in the open and clear forms, request_pair of the coordinator, and read_pair and reveal_and_sign of the signer |
| Repair of a lost device | repair_key, Signer::repair_parcel, take_parcels, recover_repaired |
| Shaped nonces | shaped::ShapedSigner::recover, offer, commit, read_reveal and reveal, sign, flag or sign_wanted, respond_to; the coordinator is Session |
| Tests for a calling program | KeyGen::start_at, repair_key_for; description_row; Row::threshold, parties, options |

The code and the specification do not always use the same names. In the list below, the code's name is given first and the specification's follows in brackets: d (L), ln_m (lnMZ), hidden (hid), attempts (K), bits (flags), kappa and shift in steer.rs (the offset index e), place (rank), own and peer (the local and the remote signer), parcel (a helper's message), KeyGen::root (run), and tilt (tilt, and lam in the one-round suite).

The clear form introduces three labels. At Commit, residue-label hashes gid, the signer set and the handles into rl. residue derives a pair's bits from rl, the pair's number, the attempt and the pair seed. attest hashes gid, the pair, a 69-byte cell and the value held there in a dispute, and it is the context of the signatures on these hashes.

## Assumptions

At most T - 1 parties are corrupt, and the coordinator is not trusted. The proofs rely on Module-LWE and SelfTargetMSIS in the random-oracle model (for strong forgery and for naming parties, also on MSIS), and on ML-DSA-87, ML-KEM-1024 and KMAC as a PRF. The duties in [section 10 of the specification](../../specs/rime.md#10-what-the-caller-must-ensure) and in [Table C of the proof](../../proofs/rime.md#9-inputs-under-copies-and-at-the-host) bind the caller, with those added in [the variants](../../specs/rime-variants.md) (repair, the open form, two signers, the stamp) and those added for [suite 13](../../specs/rime-one-round-plain.md#5-what-the-caller-must-ensure) and for [shaped nonces](../../specs/rime-shaped.md#4-what-the-caller-must-ensure). The caller must ensure the following, listed by stage. Where a rule guards against an attack, the attack is given with it.

### Key generation and the description

- The description passed to a call comes from a channel that the parties trust, and a seed is used for one description only. The caller takes the key at each place from the party that holds it, in a statement that names group and list.
- Running one description several times can yield several keys. Hence the group publishes the gid in use over a channel that both parties and relying parties trust, and each of them compares it. Each publication names pid, gid and a number that the group increases. The caller files it under pid, accepts it only from the group of this description, and ignores any number that is not higher. A new gid ends the states and waiting repairs under the old one, and uses of approvals and counts stay spent.
- The caller counts and bounds the runs on a description; no call does it. The count is kept in a store that neither a restart nor a restore can decrease. All processes of the party share it. Before the first reply goes to a run, the caller tests this count against its bound and increases it, in one atomic action. It may undo the increase once if (V2) fails at the first reply, and only where no run is copied. It keeps the increase after a failure at any later reply, and carries the count over to a new description intended for the same use ([forms of the count](../../proofs/rime.md#the-count-of-runs)). In that same store the caller caps run starts by a second count, which it tests and increases before the run draws, never decreases, and carries over in the same way. It authenticates each run's initiator and admits it for one description.
- Each party starts its run with KeyGen::start_at, with its place in the list.
- describe returns no description unless each identity key has 2,592 bytes and the lengths of the name and of the list each fit in a byte. A caller that forms these bytes itself must make the same test. Without it, a double key next to an empty one moves an honest party by one place, and one approved repair then gives two corrupt parties the key at 3 of 5. Whoever forms or approves the list also refuses a [blank](../../specs/definitions.md#blank-keys) key, which describe does not test.
- A party acknowledges a key only after it has stored the recovery data and recovered from them. A group uses a key only with all N acknowledgements.
- Each party stores these confirmed data, since a repair needs them and a lost seed cannot acknowledge again. A new device passes the published gid to repair_key_for.
- A party stores its seed before acknowledging a key. After a repair it keeps p and the box alongside the new seed.

### Fresh bytes

- Fresh bytes are uniform and secret, and a party never derives them from a request.
- Types prevent a second use of a state within one process. The caller prevents forks, snapshots and repeated fresh bytes, because two responses on one nonce reveal the share.
- In key generation, forks, snapshots and repeated fresh bytes let cheaters plant a key if N <= 2T - 2. With T - 1 cheaters, one copied or repeated run can suffice, and at N = T bound sessions do not change this.
- The caller passes the result of each Commit through unless_stuck, which stops a source that always returns the same bytes. ClearSigner::commit makes this test itself, on the seeds, since handles of different modes differ.
- Except in the open and clear forms, which the call rejects, the caller first runs the request through Signer::hedged, so that a snapshot of an offer, once restored, draws different nonces. A snapshot holding a committed state will nonetheless release the share, and a coordinator can keep such a state pending. For this reason, on a machine that may be saved or restored, the caller reads a value of 16 bytes from outside the process once at Commit, after it has the complete request. The value is such that after a copy all copies but one read only values that no other copy reads and no process on this seed has read before; a counter does not serve. The caller forms the hedge's bytes as this value followed by 16 drawn bytes, which processes that read one value never repeat for one handle, stores the value with the state and never shows the hedged salt. At Reveal it loads the complete request, then the state, and then reads the value a second time. If the value differs, it refuses. Before this test no byte is sent, no reply is stored and the state does not return. With two signers, the joint request takes the place of Reveal at the remote signer. The rule does not apply in the open and clear forms, and in suites 10 and 13 no bound under copies is claimed, also under this rule. A run of key generation treats its 32 bytes and each reply alike, with the test ahead of the step and of the increase of the count of runs, which then takes a form that holds under copies ([rule](../../proofs/resets-rime.md#21-a-value-from-outside-the-process)). No call does this.

### Approvals and counts

- The gid, signer set, context and message that the caller passes to a call of reveal, to sign_once or to a two-signer call are those the application approved. The caller takes the gid from the approval, not from the signer. An approval names the published gid and serves one such call unless it names a number; the caller marks its use on disk before the reply is stored or sent. An approval applies to the description for which it was given: it names this description, which the caller compares with that of the process, since no call does, or its gid comes from the recovery under this description, since another group can publish the same name as its own.
- The call refuses the gid of another key, and a request that carries other values.
- Without an approval, the caller makes none of these calls, since empty strings approve the empty message ([test](../experiments/attacks-rime/tests/hosts.rs)).
- One session can produce several signatures on its message, even if the coordinator reports a failure.
- The caller counts the sessions its party binds, signed or not, across all restarts; in suites 10 and 13 each approved call of sign_once counts. One count serves all processes of the party on a key. It is tested and increased before the reply is stored or sent, in a store that neither a restart nor a restore can decrease. The caller stops so that all parties together stay below 2^64 for a key, since no call counts them. A two-signer call runs Reveal and Sign at once. There the caller marks the use of the approval and tests and increases this count before the call, once read_pair has passed and the signer set, context and message of the request are those approved, and both stay if the call refuses. With mark and count after the call, tries that Sign refuses pass more Reveals than the approval or the cap allows ([rules](../../specs/rime-variants.md#7-two-signers-save-a-round)). A repair carries no count, so each device counts against a separate cap, and the caps of all devices, old ones included, sum to at most 2^64 for a key.

### Transport and coordinator

- Before calling a step, the caller looks the state up by the handle at the head of a request, and by key and party, and takes it in one atomic action, since two requests that race on one state act as a copy. The state handed to a step is consumed by it, even when the step refuses.
- Requests carry no kind, and two steps of the clear form can have one length, so the transport indicates which step each request is for, and the rule on stored replies looks at both the step and the bytes.
- A reply is resent only in the form of its stored bytes, and only in answer to the same request. Stored replies are keyed by requester, gid, party, step and bytes, with a name for each offer and for each request that has no bytes. The transport authenticates coordinators.
- In the open form:
  - A party responds to a handle only over the channel of its offer.
  - A reply leaves the signer inside a frame, and these framed bytes are what the party stores and sends. A refusal appears either as no reply or as an empty reply, and the crate frames none.
- In the open form, the host of a coordinator (the machine or program that runs it):
  - draws each name, salt and audit string fresh, and discards bytes for which the call answers returns false;
  - passes the empty value straight away for a signer that received no request, or whose reply was taken by request_pair. For any other signer it passes the empty value, but only once its timer has expired, because a timely signer would otherwise fall under suspicion;
  - keeps one coordinator for a key;
  - calls forget for a party whose channel has closed. From offer to begin, that signer is then classed as silent, and begin puts the empty value in its place immediately, even if its reply has arrived;
  - begins on the stored order after restarting.
- A frame or a head is something anyone can compute, so a reply is placed according to its authenticated link. The link carries the replies of one signer and nothing else, because a party that relays the bytes of others, as in key generation, could otherwise be convicted on them.
- For a signer on the coordinator's machine to count as honest, the coordinator must be unable to read or write any of its memory, store, source of fresh bytes and approvals.
- The caller accepts Abort::Party from Session and Batch as evidence only insofar as the link authenticates the party and binds the reply to its request, and for a silent signer it passes an empty value, which names no party. OpenCoordinator and ClearCoordinator bind replies themselves. Key generation names a party as evidence in one case: a false entry under that party's signature (V4). This is because the network can break a signature and the bearer of confirmed data can alter any byte (if either rule is omitted, [both moves](../experiments/attacks-rime) name an honest party). No other call names a party.

### Repair of a lost device

- A helper calls repair_parcel only after confirming with the owner of p that party p made the request under this gid, p and ek. The caller passes the published gid of the key in use and no other, since the call tests only that gid names the loaded share, and a parcel under a retired or unpublished gid can give away the key in use ([proof](../../proofs/resets-rime.md#5-keys-from-seeds)). Like an approval, the confirmation is tied to the description for which it was given. This means that either it names this description or its gid is compared with the signer recovered under this description. It also means that the owner of p is the party bound to place p of this description. Published names on record are not sufficient, because another group is free to publish the same name ([play](../calc/security/second-committees-rime-repair.py)). The confirmation is sent over an authenticated channel that bypasses the coordinator. The owner reads ek from its new device, and its confirmation binds every byte of ek, since a search over keys can match a short code.
- One wrong call hands the key to T - 1 corrupt parties. A parcel computed on wiped or altered seeds can have the same effect, so the call forms the parcel twice and tests the seeds against the mac of the box and their list against the row.
- Three kinds of fault escape this test:
  - a fault in the ek or p read by both runs;
  - a fault, lasting or transient, that hits both runs alike, as one in a table of ML-KEM or in the code does;
  - a fault that bypasses the test or comes after it.
- The outcome of the test, either a parcel or Abort::Nobody, indicates whether a fault changed a secret. Many faults that each clear one bit at a known position therefore disclose the seeds ([attack](../experiments/attacks-general/tests/guards_helper.rs), on the compiled crate: the seeds after 256 calls, 133 of them refusals). Faults that persist through both runs and end before the mac disclose them without any refusal, so the record described below does not bound such faults. After Abort::Nobody, the caller helps no further until a person clears it.
- The caller uses one record on disk, shared by all processes of the party, that survives a crash, restart or restore.
  - Before the call, as one atomic action, it declines the call if the record exists and writes the record otherwise.
  - It does not remove the record before the call that wrote it has returned a parcel or Abort::Refused.
  - Each failure still gives up about two bits, and no count bounds the clearings. Recovery reveals such outcomes too, and writes no record.
- A repair revokes nothing: the old device does not lose its share.
- A new device is dedicated to one place:
  - Its seed is new and does not appear among the seeds of the description.
  - The seed is passed to repair_key or repair_key_for, and then to take_parcels, for just one p. No call tests this.
  - From the moment the device has shown ek, it counts as a device of p, even if take_parcels never ran or refused, because its seed opens each parcel for it.
  - An owner who abandons the device before it holds a box destroys the device's seed.
  - A copied or repeated run deals the same seeds under other gids. So each device that has shown ek under any gid on the description is protected like a share of the key in use, or destroyed with its seed and box. No call tests this.

### Refusals

- The caller shows others that a call refused, and not why or how fast, since some reasons depend on secrets. In suites 1 to 8, 11 and 12 with their options, and in no other suite, it may also pass on the value of `Abort`, and no more than this value, since the calls preserve the order of tests ([proof](../../proofs/order-of-tests.md#2-the-rule-and-the-theorem)). `Rime.Tie.withReasons`, a theorem in [Lean](../../lean/ties/Refine/Rime/TOPS.txt), treats suites 1, 2 and 5 with up to five parties and sessions that are not bound.

### The stamp

- A key of suite 10 is put to no use that gives a stamped context a different meaning.
- verify_stamped is called with keys of suite 10 only. It accepts any ML-DSA-87 key; under such a key it reads an approved context of 66 bytes or more as a stamp and a shorter context.

### Clear Rime

- The rules on channels, frames and coordinators of the open form apply, and so do [the duties of the specification](../../specs/rime-clear.md#7-what-the-caller-must-ensure).
- A party retains the record of Reveal, together with the data kept by attest, until a timer started at Reveal expires. That timer outlasts the coordinator's waits for Reveal, Sign, Attest and Accuse combined. The two-signer order adds the wait for the remote reply to these, and mode 1 adds the waits for both Respond calls.
- A party that sends a pair key reports this to its operator, since the key unmasks all past responses of that pair.

## Verification

The refinement proofs operate on the Charon and Aeneas translation of the crate. They show that the calls return what the Lean model returns; it follows that the model's security bounds hold for games played on the calls. The overall scope of the development is laid out in [lean/GUIDE](../../lean/GUIDE.md).

### Suites 1, 2 and 5

`Rime.Tie.refines` (lean/ties/Refine/Rime) covers suites 1, 2 and 5 for as many as five parties and with the wanted-attempts and fewer-attempts options. It states:

- For all incoming bytes (the coordinator's reveal and pair_request take messages and requests whose length is at least 2^22 less than usize::MAX, and follow takes picks that a signer's Sign gave), the calls of key generation, recovery, acknowledgement and signing, for parties and coordinator, return the same replies, states and refusals as the Lean model and a coordinator defined by the tie.
- The static bounds of `Rime.unforgeable` hold for the forgery game played with these calls, at twice the adversary's messages and with SHAKE256 and SHAKE128 as random tables. They hold for the weak win and for the released win; under wanted attempts they hold for the weak win only. With accept bits first, an accept bit sent set counts as a release.
- The adaptive bounds hold in the same way for corruptions that reveal a seed and the drawn bytes, with numbers for classical adversaries (`Rime.Tie.adaptiveNumbers`). Their quantum forms end in solvers, and no theorem shows that these solvers are quantum programs.

Six further theorems go with it:

- `Rime.Tie.withReasons` gives such bounds for the case in which these calls also reveal why they refuse.
- hash.rs and the calls of ML-DSA are shown to compute SHAKE, KMAC and, within mldsa's loop bounds, FIPS 204, with the test on [blank](../../specs/definitions.md#blank-keys) identity keys in verify and sign. Run with these bodies, one session at 2 of 2 ends in a signature that FIPS 204's Verify accepts (`Rime.Tie.realRun`). That run begins at chosen recovery data; key generation is not part of it.
- `Rime.Tie.sized` states that a description is never written on a key of another length.
- `Rime.Tie.atVerify` extends the static bounds to forgeries accepted by a FIPS 204 Verify whose loop bounds are like those of mldsa. It covers every Verify that reads no more than 256 bytes in SampleInBall and no more than 448 triples per matrix entry (mldsa reads 336). A Verify that goes past its bound returns no verdict, and so does not count as a win. A Verify with no bound is not covered. The converse, that every win in the model's game is such a forgery, holds under the premise that both loops terminate within the bounds ([bounds on loops](../../lean/BOUNDS.md#s101)).
- `Rime.Tie.namedApprovals` gives the static classical bounds where the adversary names the key of each approval, on one description.
- `Rime.Tie.hedgedSalt` gives the static classical bounds where the calling program calls Signer::hedged before each Commit.

`Rime.Tie.hosts` states the return values of the calls of host.rs:

- Every frame opens with a hash of the key's name, the party, the step and the request.
- A coordinator's entry for a request takes a value only behind the hash of that request.
- start_at and repair_key_for are wrappers around calls covered by the other theorems. For the suites above, description_row returns the description's T, N, suite and options.
- Games run these calls only for the frames of the open form, and nowhere is a frame claimed to identify its sender.

### Bound sessions

In these suites, `Rime.Tie.Gated.refines` covers bound sessions, with or without fewer attempts. The calls behave as the model of this option prescribes, and the model's static bounds hold for the game on these calls with the adversary's message count doubled. Because that game has neither copied state nor repeated fresh bytes, the protection that bound sessions afford against them is argued only in the paper proof.

### Suites 3, 4 and 6

`Rime.Mldsa87.MaskedForm.Tie.refines` ([lean/ties/Refine/Rime87](../../lean/ties/Refine/Rime87)) transfers the claims on key generation, recovery, signing and the bounds to suites 3 and 4 for up to five parties, and to suite 6 for up to eight, with no bound sessions. In the bounds, the hashes of identity keys are assumed to be separate from the random tables. That premise is more demanding here, because a single verifier handles both identity keys and the group's key, and no term accounts for a group key equal to an identity key. No bound gives a NIST level. Suite 6 relies on an MLWE instance specific to that suite.

### The open form

For the open form (suite 9) the theorem is `Rime.Tie.OpenTie.refines` ([lean/ties/Refine/RimeOpen](../../lean/ties/Refine/RimeOpen)). On the signing side, its scope is the set of steps inside OpenSigner and OpenCoordinator.

- Its calls behave as the model prescribes, apart from the model's checks on zero outputs, and they refuse where the seed of a session key yields no key.
- The coordinator uses the model's tests to convict and reads an empty value as silence. It does not convict an honest signer that shares its view of the key, if the caller of these steps honours three stated duties, one of them being that the signer's replies arrive unchanged and in order.
- Evaluated at four times the messages and twice the offers plus one, and extended by one term, the static bound of the proof's inner game holds for the game on these calls in which the reasons for refusals are hidden. It covers the weak win and two wins that excuse each challenge on which an honest Sign passed its checks.
- Like the bounds for suite 5, it rests on an MLWE instance particular to it. At T = N it has a divisor with no lower bound.
- The model's bound on framing is not carried over.

Three companion theorems deal with the public calls of the open form:

- `Rime.Tie.OpenTie.faces` states that the public calls wrap these steps. A signer frames each value on the step that ran and the bytes it took. The coordinator refuses both a reply under another frame and a second batch, and neither refusal changes anything. It keeps the list and the handles as a table in the tie prescribes, and this table is matched to the specification by inspection.
- The claim of `Rime.Tie.OpenTie.attended` is that in a run of these calls, the coordinator never convicts an honest signer that shares its view of the key. Its hypothesis is that the bytes from the signer's link, under the frame of the due request, are the signer's reply to this request in this batch, and no claim derives this hypothesis.
- `Rime.Tie.OpenTie.boundedFramed` extends the bound to the game on the public calls of OpenSigner, with three more hash calls per message. The acknowledgement remains a private call in that game, and no game runs the coordinator's calls.

### Keys from seeds

`Rime.Tie.Seeded.refines` ([lean/ties/Refine/RimeSeeded](../../lean/ties/Refine/RimeSeeded)) treats keys from seeds in suite 7, and in suite 11 with up to five parties, with no option. Its calls, repair included, behave as the model prescribes, with two additional tests: a party's own signature in round 2, and the acknowledgements at a request for repair. For the game on these calls, the static bounds of `Rime.Estimates.unforgeable` hold with the adversary's message count doubled. Concrete numbers are given for classical adversaries only, and in suite 7 the bounds assume grid MLWE. The game imposes three conditions:

- Helpers serve only keys that a new device showed.
- Each new device draws its own seed.
- Neither a lost seed nor the secrets of a new device, abandoned or not, are read by anyone.

The success of a repair is not claimed. A parcel leaves only if the helper's seeds give the mac that it stores and its list of pieces is the row's. No claim covers a fault inside the call, a changed T or N, or mac collisions.

### The stamped form

`Rime.Mldsa87.StampedTie.refines` ([lean/ties/Refine/RimeStamped](../../lean/ties/Refine/RimeStamped)) addresses the stamped form (suite 10, no option).

- Its calls follow the model in everything but two of the model's features: the checks on zero outputs and the cap on message length.
- Inside the loop bounds of mldsa, `verify_stamped` is the FIPS 204 verifier under the stamped context.
- A forgery game that the tie defines obeys the static bound from the inner game of the proof, taken at twice the messages, twice the offers plus one and one session more, with one term added. In that game a calling program plays with these calls and runs neither guard on Commit.
- The theorem assumes the identity keys' hashes to be separate from the tables.
- At T = N a divisor appears in the bound, and all that is shown about it is that it is positive.
- Five of its solvers run an opening sampler that no program implements, so their terms say nothing about feasible programs ([limits](../../lean/TIES.md#rime-one-round-after-the-message)).

### Common premises and exclusions

These theorems all share the following premises and exclusions:

- A call taking an approval rejects a name that belongs to another key. In the games the name passed is the signer's, so no bound rests on this test, except in the game of `Rime.Tie.namedApprovals`.
- Each bound assumes that the calling program keeps the stated counts, and in their games the calling program never calls unless_stuck. It calls Signer::hedged in the game of `Rime.Tie.hedgedSalt` alone.
- The bounds assume that each ML-DSA-87 signature that the signer returns verifies. Their games hide the reasons for refusals, except that of `Rime.Tie.withReasons`.
- Excluded are seeds that give no identity key, and in the open form also seeds that give no session key.
- The forms with hedged identity signatures assume a bound on the signer's aborts, and no theorem establishes this bound for ML-DSA-87. For identity keys, and in the open form for session keys also, the other forms assume a game stronger than EUF-CMA.
- The identity signer's loop halts at a dedicated cap, which is 1,000 passes in the crate. A run that hits the cap ends without a signature ([premise on the loop](../../lean/BOUNDS.md#s14)). In the model and in the code alike, SampleInBall reads no more than 256 bytes. When those bytes are used up, it keeps a lighter challenge. The steering filter rejects that challenge, but the games' verifier continues with it ([ML-DSA-65](../../lean/BOUNDS.md#s3), [ML-DSA-87](../../lean/BOUNDS.md#s12)). A Verify that reads further is outside the bounds on the code ([bound on bytes](../../lean/BOUNDS.md#s4)).

These theorems leave out:

- all other suites and options;
- ML-KEM, modelled as fixed functions that always return. Because its sampling loop is unbounded and untranslated, every one of these theorems assumes this, for all seeds, valid keys and ciphertexts ([premise on ML-KEM](../../lean/BOUNDS.md#s69));
- num-bigint, taken to be the integers;
- the single use of states, enforced by the compiler;
- the compiler and the translators, and the models of both;
- the wrapper ct::wiped!, whose body alone the translation reads;
- memory exhaustion, timing and wiping.

What Lean proves about the model is listed in section 7 of the [proofs](../../proofs/rime.md). For the forms it builds, the crate reproduces the [vectors](vectors) of the [Python reference](reference).

### Mutation tests

Among the tests are changes to the source. The file tests/mutants.tsv lists small changes in the areas below, and a test fails under each of them:

- frames, the list of parties, batches, silence, places, handles, keys and lengths;
- approvals, faults at a helper or in a dispute, records and wiping;
- counts, and the tests that a calling program runs.

The proofs, like the tests, fail on changes:

- `Rime.Tie.refines`, its companion theorems and the proof on bound sessions fail under each source change listed for them in the mutants.tsv at the root of the crate.
- Among the changes this file gives for the proof on bound sessions are some in the code that encrypts, tags and gates.
- Each trial change to the source makes the proof listed with its file fail: `Rime.Tie.hosts` (mutants-host.tsv), the proofs on the open form (mutants-open.tsv, mutants-face.tsv), `Rime.Mldsa87.MaskedForm.Tie.refines` (mutants-87.tsv) or `Rime.Mldsa87.StampedTie.refines` (mutants-stamped.tsv).
- `Rime.Tie.Seeded.refines` breaks under each trial change to the code for seeds, estimates and repair (mutants-seeded.tsv).

## Limitations

- For some suites, no Lean theorem covers their calls:
  - bound sessions with wanted attempts (suite bytes 193, 197, 225 and 229 among them);
  - bound sessions of suites 3, 4, 6 to 8, 11 and 12;
  - suites 8, 12 and 13 to 19;
  - the further rows of suites 2 and 4, which in suite 2 reach 3 of 8 and 6 of 6. Suite 11 includes the rows among these that have N above T.

  The rows of suites 1 and 3 stop at five parties.
- The code avoids branches and addresses that depend on secrets. This is [checked on runs](../README.md#what-does-verified-mean-here), not proved.
- Wiping applies to some values:
  - Secrets held on the heap are wiped when they are dropped.
  - The same goes for ML-DSA public keys that a call recomputes from a seed without returning them, for a helper's copies of its ciphertext, and for the signature that attest withholds, because a fault can affect them.
  - A caller that repeats a call to identity_key, parts::identity, parts::kem_public, repair_key or repair_key_for compares the key it gets with the first one, sends no other and wipes it.
  - Public keys of [ML-KEM](../common/kem/README.md), the salt in the request that hedged returns and the token in a state are not wiped.
  - Many of the copies a step makes of parts of its reply are freed without being wiped, even when the reply is then not sent. A box is one of these copies. If a fault affected a box's pad, that box can reveal its secret.
- Each step runs in its own stack frames and, once done, overwrites 256 KiB of them. The amount overwritten is 640 KiB for replies of key generation, recovery, repair_key and take_parcels, 384 KiB for attest, accuse and the open form's Sign, and 16 KiB for Signer::offer, bind and hedged.
- On Linux, in optimized builds (level 2 and above), tests read these frames back, both in runs that pass and in some that refuse (replies of key generation, Sign, Accuse and repair):
  - In eight suites they run after each step of key generation.
  - They run after each of the other steps in at least one suite of the step's form, and this coverage includes bound sessions, wanted attempts and the two-signer order.
  - They scan for the party's seed, its fresh bytes, the keys, seeds and parts of its share, and the values produced during the step by F, secret hashes, ML-KEM, draws of nonces and pieces, cells, masks and products.
  - They tolerate only a few bytes below the nearest 8 or 16 KiB. After recovery, repair_key and take_parcels, which leave public values behind, they scan for secrets at every depth but count other bytes only from 192 to 640 KiB.
  - They leave registers and values passed by value uncovered. In some steps, including acknowledge and the two-signer calls, inner calls wipe almost the same frames, so no test can tell whether the wipe by the step itself ran.
- In the open and clear forms, the coordinator can make a blameless party a suspect:
  - A coordinator keeps the list of parties and one open batch. That batch is over at its last judgement, or when it names a cheater.
  - A batch that waits for its message cannot end any other way, and this is why a signer that loses its state or its channel during the wait becomes a suspect at the next message.
  - No call informs a party of which handles were dropped, and in the clear form the handle that waits need not be its newest. So a party that drops an offer before its channel closes can become a suspect.
  - The calling program owns the timer. If it drops a coordinator and its batch, or runs two coordinators, no call detects this. The proved rates, however, assume a program that discards no batch.
  - If an honest party also serves some other coordinator, that coordinator can spend the party's approval first, or fill a bound on states that coordinators share. Either way the party becomes a suspect.
- In the two-signer order, the coordinator tests the remote signer's Sign value after the local Sign request. If the session ends before this request, as at a dispute on pair seeds in the clear form, a remote Sign value that would fail is not tested.
- Bound sessions do not exist in the open, clear and one-round forms. In the open and clear forms, if Offer's fresh bytes repeat, the share is revealed for any salt.
- If a share fails the key check (Abort::KeyCheck), key generation finishes without a key. In suites 1 to 4 with up to five parties, this occurs in about 1 to 2 runs in 100 ([measured](../calc/rime/keys.out) on 300 keys per row). Sessions, too, can finish without a signature. In either case the demo starts over, and the bench includes the cost.
- Keys of suites 6, 8, 10 and 13 are in the ML-DSA-87 format, but their security is lower. They are not category 5 keys.
- Suite 10 outputs a stamp of 66 bytes and a signature under the context headed by the stamp. A verifier whose context is fixed rejects this output.
- With shaped nonces, a signer spends more time.
- A false gate or tag in a bound session ends the run or the session without naming anyone, because a party other than the one whose opening fails can be the source of the false value ([test](../experiments/attacks-rime/tests/hosts.rs); if this rule is dropped, [a changed lock](../experiments/attacks-rime/variants/name-unsigned.out) in key generation names the honest dealer).
- ExpandA reads 1,344 bytes per polynomial; SampleInBall reads 256. If these bytes are exhausted, the crate carries on with zeros or with a challenge that the filter rejects, as allowed by the specification. The chance of this is under 2^-200.
- Besides mldsa, fips.rs and frame.rs implement these two functions and three further hashes of FIPS 204, so that any hash outside the calls of ext.rs passes through hash.rs, as the oracles of the proof do. A test checks that they match mldsa's.
- Recovery needs no more than 1 MiB of stack. So do the other calls that check recovery data (group, ClearGroup::new, confirm, check_confirmed, repair_key and take_parcels). In the release profile, a key-generation reply needs at most 672 KiB and a step of a masked session at most 400 KiB, wipes included ([test](tests/stack.rs), at 3 of 5 in suites 1 and 3: `cargo test --release -p rime --test stack`). For every form, the [recorded runs](tests/vectors.rs) pass on Rust's default 2 MiB thread stack.

## See also

[Translation](../../lean/ties/Rust/Rime) and [refinement proofs](../../lean/ties/Refine/Rime).
