# moulin-helped

This crate implements threshold ML-DSA-65 where $`T`$ signers sign on their own, with at most $`T - 1`$ parties corrupt, using a batch that $`2f + 1`$ or more parties prepared beforehand. Helpers contribute to preparing the batch and to a fallback. They hold key shares and are counted in $`f`$: any $`f + 1`$ parties, be they signers or helpers, have the key. Helpers have no part in the four-round online phase. Relative to [moulin-majority](../majority/README.md), this crate adds:

- products that helpers deposit;
- an online phase of four rounds that can fall back to six;
- MACs on stored shares.

[The page](../../../ideas/test-hidden/moulin-helped.md) describes the design, [the specification](../../../specs/moulin-helped.md) pins it down, and [a second file](../../../specs/moulin-helped-bytes.md) fixes its bytes.

## Running

    cargo run --release -p moulin-helped --example demo
    cargo test -p moulin-helped
    cargo bench -p moulin-helped --bench rows -- quick     # 5-of-9 takes a minute and 3 GB
    bash ct.sh moulin-helped                               # branches and indexes on secrets

`bash check.sh reference moulin-helped-runs` tests the vectors against [a second program](../majority/reference/check.py), which needs Go 1.27. The same command takes `moulin-helped-sealed`, `-key-file` and `-wide`.

## Assumptions

Corrupt members of the committee, whether they sign, help or stay out of a batch, number at most $`f \le T - 1`$, with $`2f + 1 \le N`$, and a corrupt coordinator is allowed.

The caller here inherits all [the duties of moulin-majority's caller](../majority/README.md#duties-of-the-caller), along with the rules for operators, hosts and the coordinator's caller given in Tables A to C of [the proof](../../../proofs/moulin-majority.md). The calls of this crate perform no tests beyond those within a run. Among the duties are:

- trusted committees and sharings;
- approving each message, each key generation and each move, one approval for one run;
- seeds;
- never cloning a batch;
- never overwriting a share;
- an accurate clock, and a deadline for every run. Because none of the calls stores a deadline, the caller discards before each reply any expired batch, together with the `Short` and `Long` phases of any approval that has expired or been withdrawn. If nothing expires, copies that wake late leak the key within one waking of four rounds, [in a toy model](../../../proofs/resets-moulin-majority.md#what-dropped-rules-give-away);
- erasing the ML-KEM keys of a committee that is given up after a failed resharing, since they open the MAC key of the tags. This holds at each party that has no share of that committee, damaged or whole. A party that has stored keeps everything until it retires the committee, which must stay within its bound on corrupt parties until then.

In addition, the caller has to abide by one of two options. The first is to run sessions through the module `sealed` with the sealed layer enabled, which is the default, by the caller's own stored setting and never by the form of the task that arrives. The second is never to clone or reset a session and never to reuse a seed. The choice applies for as long as a share exists, and no share records it: a lone repeated seed in an unsealed call exposes a share that sealed runs use. In majority Moulin, these failures are what the sealed layer protects against. It resists seeds chosen by the attacker and sessions cloned by the attacker, provided that in each batch one honest signer's calls lie on one line, and in each key run one honest party's.

The signers must include the sound party of the batch. A helper cannot be that party, which is why, with $`T - 1`$ corrupt signers, one repeated draw, reset or clone at the honest signer is enough to reveal the key. At 2 of 3 and at 3 of 5, [an attack](../../experiments/attacks-moulin-helped/tests/hosts/copies.rs) forges starting from one approved message.

No host comes with the crate, so storage, approvals, order numbers and the mark are left to the caller. The module `host` in moulin-majority does not read this crate's shares or key files. That leaves the caller three tasks:

- It compares the sharing named in an approval, and its signer set if it names one, with those of the batch. The caller notes the name at the start, and `Ready::signers` lists the positions of the signers among the holders.
- It reads the key file with `key_file::read_on` and `committee::read` before `Reshare::take`, and compares its key with the trusted one and its committee and name with those of the approved old sharing, since these calls accept a file for any key and committee.
- It tags the stored share under a key belonging to the caller, because the hash in the record is computed without a key.

Together with $`T - 1`$ corrupt parties, one honest approval suffices to sign or to move the key. Further requirements follow in the list below.

- **Messages and roles.**
  - The message is FIPS 204's $`M'`$, framing included, and the caller's interface never accepts $`\mu`$ as a substitute.
  - The caller of a helper forwards the message without approving it.
  - Signers enter six rounds via `sign_long`, helpers via `help_long`. Each call rejects the other role, and roles are fixed for the length of a batch.
  - `sealed::Desk` and `coordinator::Batching` re-read the task from its bytes at the sharing, give none for any other task, and hold on to it for the deposit.
  - A coordinator starting a phase refuses any set that is not this task's. `Ready::complaints` and `Desk::handed` apply that same set when judging late complaints and answers to handed tags.
- **Erasure.**
  - A batch is as secret as a share of the key, at a signer and at a helper alike.
  - On a failed test, the code erases the batch and the phase in which that test failed. It also erases each phase of a party when that phase ends. After a failed test the caller must drop the batch's other open phases. Those phases keep their attempts and pair keys until that happens or until their next call on the batch.
  - A failed verdict leaves the batch in place.
  - The batch goes with the old share, which stays after a resharing until a valid key file of higher order retires the old committee. A helper drops the batch when it stops serving six rounds.
- **Resharing and key files.**
  - The caller refuses any resharing whose two committees list the same key, a check that the sealed calls alone make.
  - To sign a key file, a signer that holds the mark of its sharing uses `sign_own_file` for four rounds or `sign_own_file_long` for six. With six rounds, each helper calls `help_own_file_long`, and does so without the mark or any approval.
  - These calls reject a share if its set, pair keys, key, name or description differs from that of the batch and its task.
  - They read the coordinator's request, which names the batch, the attempts, the file and the kind.
  - The caller passes in the old name that it took from its approval and stored with the share. A holder whose batch or old name differs refuses and counts as silent.
  - The call `sign_key_file` is the coordinator's and refuses a party. On the sharing, the coordinator's calls run the same tests. With a different old name, all holders refuse, so the coordinator's attempts are the only ones spent.
- **Fallback limit.** In setups where helpers leave or signers refuse six rounds, the caller passes the limit `usize::MAX` to `Fallback::new`. At and above the limit, while every holder is reachable, the fallback chooses six rounds until it obtains a signature. If the caller always passes `linked = true` to `Fallback::next`, with a digest of the name that the application gives to what it asks to have signed (each retry keeps this name, even when the bytes change, and `Fallback::signed` takes the same digest at a signature), the firm limit of section 5 remains in force: a helper that gives no answer is treated as silent and dropped, and this ends a stall provided at most $`N - \max(T, 2f + 1)`$ parties are corrupt or silent.

## Code map

The code uses short for four rounds and long for six, guards for the one-time MAC material, and Both for a pair of vectors modulo $`P`$ and modulo $`q`$. Products of elements are given coefficient by coefficient.

| Step | Code |
|-|-|
| Sets (section 1), and a choice of $`W`$ | `committee::read`, `batch`, `pick_signers` |
| MAC material and deposit (2 and 3, Algorithm 1) | `deposit::Prepare`, `coordinator::Batching`, `Prepared::collect`, `sealed::Desk` |
| Four rounds (4, Algorithms 2 and 3) | `Ready::sign_short`, `Short::round`, `coordinator::FourRounds` |
| Fallback to six rounds (5) | `Ready::sign_long`, `Ready::help_long`, `Long::round`, `coordinator::long`, `Fallback` |
| Key files (6), in four rounds; in six | `Ready::sign_own_file`, `FourRounds::key_file`; `sign_own_file_long`, `help_own_file_long`, `coordinator::long_key_file` |
| Tag test (6, Algorithm 4) | `tags` |
| Key generation and resharing (6, Algorithm 5) | `keygen::KeyGen`, `reshare::Reshare`, `coordinator::Keying` |
| The sealed layer (majority Moulin, section 15) | `sealed`, on in demo and benchmark |

Batches use the rounds of moulin-majority's coordinator, and all sessions are driven by `support/run.rs`. The feature `testing` serves tests alone: it adds views of private state and a batch on a task of the caller's choice.

## Verification

### Refinement with the sealed layer off

[`Refine.MoulinHelped.refines`](../../../lean/ties/Refine/MoulinHelped) proves that the translation of the crate, with the sealed layer off, refines the model. Each claim in it states its premises.

**Behaviour of the calls.** If those premises hold, the calls below send the same bytes, and store the same shares, as the Lean model:

- key generation and resharing;
- batches, with their deposit;
- phases of six rounds and of four;
- storage;
- the coordinator;
- the decoder and the selector.

Their aborts are of the kinds defined in the session programs written for the refinement proof, and they never panic. One claim is weaker: identification called out of turn is only shown to return.

**Bounds.** The refinement transfers the model's bounds on forgery, secrecy and key consistency to the code, assuming static corruption and random oracles. The bounds reduce to MLWE and SelfTargetMSIS, or to key-only forgery and key recovery of ML-DSA-65 with $`\mathbf{t}`$ public, and ML-KEM adds terms either way.

**Scope.** The bounds are stated for:

- up to $`2^{56}`$ calls;
- as many as $`2^{23}`$ keys in the reduction to key-only forgery and key recovery;
- a caller that renders the aborts `Task`, `OutOfTurn`, `Malformed`, `OwnEntryChanged`, `FalseTag` and `Missing` as silence, and any other failed step, a complaint excepted, as an empty message.

[`Refine.MoulinHelped.Attempts`](../../../lean/ties/Refine/MoulinHelped/Attempts/Main.lean "Refine.MoulinHelped.Attempts.unforgeable") counts attempts rather than calls. The forgery and secrecy bounds are valid for as many as $`2^{64} - 256`$ opened attempts, $`2^{64}`$ starts of runs (including refused ones) and $`2^{89}`$ calls at parties, well beyond the $`2^{71}`$ calls of $`2^{63}`$ signatures at 9, 13 or 17 of 25. The code does not keep any of these counts, and the advantages are evaluated at the calls of the solvers themselves: approximately $`2^{115}`$ for the $`2^{71}`$ calls of that use ([2<sup>44</sup> each](../../../lean/MoulinHelped/Model/Bytes/CleanBound.lean#L14 "MoulinHelped.CleanOnBytes.own")), and well over $`2^{64}`$ [in ML-KEM's games](../../../lean/MoulinHelped/Model/Bytes/CombinedKemSolver.lean#L27 "MoulinHelped.OnBytes.KemSolverCalls.own"). As written, these solvers are too slow for such counts over $`2^{23}`$ keys. The bounds with [counted solvers](../../../lean/ties/Refine/MoulinHelped/Attempts/Counted/Main.lean "Refine.MoulinHelped.Attempts.Counted.bounds") hold for the code too, for calls under $`2^{27}`$ bytes and with the relay uncounted, and their work [voids the sum over the keys](../../calc/moulin/majority-code-work.py) at the quantum price from about $`2^{84}`$ calls on ($`2^{75}`$ with look-ups priced). The key-consistency bound is still $`2^{56}`$ calls.

For the aborts rendered as an empty message the specification prescribes silence too. No theorem extends the claims to a caller that is silent in them.

The game draws the public matrix in full, and the proof arranges each entry within the first 1,344 bytes (448 triples) of that entry's stream. The code sets no bound on what it reads. The claims do not cover a stream with fewer than 256 values in those bytes, and no term allows for one ([bounds in the Lean model](../../../lean/BOUNDS.md#s25)). This game, like the sealed games below, declines any task, reply or request of $`2^{60}`$ bytes or more, and ChosenMoves declines a key-file string of $`2^{58}`$ bytes or more, so the claims make no statement about the code on such strings ([bounds in the Lean model](../../../lean/BOUNDS.md#s102)).

**Limits and exclusions.**

- The claims do not extend to `support/run.rs`, the driver of the demo, the tests and the benchmark.
- The claims become void once `sealed` is called on the same key or batch, or once any call on that key or batch starts a phase on a key file.
- A forgery, or a recovered key or share, counts against a stored share only if that share reads, and `allRead` proves that each stored share does.
- Approvals, strong unforgeability and the reduction to ML-DSA-65 exactly as FIPS 204 defines it are not part of the claims.
- The bound on failed sets assumes fair findings, which no claim proves of the coordinator, and at $`N = \max(T, 2f + 1)`$ it covers no cheater.
- The coordinator's part in key generation and resharing, and its sums and signatures, conform to the specification that the refinement proof defines.

**Witnesses.** The two witnesses, `Refine.MoulinHelped.signs` and `signsBrief`, each carry key generation, a batch and six or four rounds all the way to a signature under a nonzero key. They use the translated calls of three honest parties and no helper, at chosen tables. In these runs the model supplies the signature, the replies before the phase are free, and pair keys or pads are 0. Helpers and packed batches are exercised by [a test](../../../lean/ties/test/moulin/vectors.sh) that compiles the translation and replays the crate's vectors. [`hands`](../../../lean/ties/Refine/MoulinHelped/Open.lean "Refine.MoulinHelped.hands") shows that, within the caps on key runs and unless an identifier repeats, the game answers tasks, replies and requests with the message the code produces, for any role, packing or set of corrupt members. It does not examine the last echo of a key run, nor the state after a call.

**Hash and ML-KEM calls.** [`Refine.MoulinHelped.hashes`](../../../lean/ties/Refine/MoulinHelped/Hashes) extends the claims about single calls, but not the bounds, to every hash and ML-KEM call for which the two premises stated in [moulin-majority's README](../majority/README.md) hold. In the proofs each ML-KEM call is treated as a law that returns. Since the sampling loop of ML-KEM has no bound on its steps and is not translated, this is a premise, imposed on every input ([bounds in the Lean model](../../../lean/BOUNDS.md#s69)).

**Mutants.** Of the source changes in `mutants.tsv`, the proof or the compiler rejects all but the two harmless rows. Here and below, a proof that fails under a change shows that it reads the changed line, not that the claim is then false.

**Not covered by this theorem.**

- the sealed layer (the default);
- key files;
- `Fallback` and `committee::new`;
- the order of preference among parties in `pick_signers`;
- calls whose only job is to read a field;
- parties that run builds which differ;
- the compiler, the translators and their models;
- ML-KEM;
- timing and memory wiping.

### The sealed layer

[`Refine.MoulinHelpedSealed`](../../../lean/ties/Refine/MoulinHelpedSealed/Main.lean#L16 "Refine.MoulinHelpedSealed.unforgeable, secret") extends bounds to the parties' calls for sealed batches, deposits, and phases of four and six rounds. In it the attacker may name seeds and clone processes.

**Bound.** Assume that every session of all keys has an honest signer whose calls lie on one line. A forgery, or a recovered key or whole share, then reduces to a key-only forgery of ML-DSA-65 with $`\mathbf{t}`$ public, for each key, plus additional terms. After a short set-up the largest of these additional terms is $`2^{-169}`$ per run, reaching $`2^{-103}`$ at $`2^{59}`$ steps and 128 machines and increasing with both. When $`f = T - 1`$, cloning the honest signer once voids the claim, because no helper can take its place. The root forms hold for calls in superposition. The terms other than the key-only term make them trivial once calls reach about $`2^{168}`$, and with [a search among challenges](../majority/README.md#bounds-for-sealed-batches) the sum over $`2^{23}`$ keys becomes trivial from roughly $`2^{98}`$ calls in full depth. The work of the reduction is not counted, and as written it voids the key-only term within the stated counts (below).

**Conditions.** The claim is conditional on:

- static corruption, with limits of $`2^{59}`$ steps and $`2^{23}`$ keys;
- random oracles;
- a setup for one committee over ideal channels, its pair keys and hedges uniform;
- a caller that:
  - issues no other call on the share, the batch, the pair keys or the hedge;
  - does not sign key files;
  - renders as silence empty last messages and all aborts that are not complaints;
  - names the signers and the attempts in each approval it gives.

**No copies, and more than $`2^{59}`$ steps.** Against an attacker that copies no process and never repeats a period and seed at a machine, the condition on sessions drops out of the goal at the price of one more collision term, except for secrets against calls in superposition ([`Unhit`](../../../lean/ties/Refine/MoulinHelpedSealed/Unhit/Main.lean "Refine.MoulinHelpedSealed.Unhit.Main.plain")). [`Ids`](../../../lean/ties/Refine/MoulinHelpedSealed/Ids/Main.lean "Refine.MoulinHelpedSealed.Ids.voided") counts batch identifiers instead of steps: as many as $`2^{59} - 1`$ identifiers and $`2^{78}`$ steps, corresponding to $`2^{63}`$ signatures of honest use among 25 parties. Two steps at any honest party produce an identifier without an approval, so approximately $`2^{60}`$ steps exceed this cap. In its written form the reduction is cubic in the steps, and it overtakes the key-only term once there are about $`2^{60}`$ steps for one key ($`2^{53}`$ over $`2^{23}`$ keys, [as for majority Moulin](../../calc/security/resets-moulin-majority-work.py)); beyond that point the bound is void. At $`2^{128}`$ oracle queries its scans of lists void one key from roughly $`2^{48}`$ steps, with private oracles free; with no step the relay voids the sum over the keys from $`2^{110}`$ queries that read an entire stream.

**Excluded from the claim.** Key runs, ML-KEM, the coordinator, strong forgery and the reduction's work.

**Witness and mutants.** Its run to a signature is degenerate, and no party in it is corrupt. This proof fails under the changes in `sealed-mutants.tsv`, `layer-mutants.tsv` and `phase-mutants.tsv`, in some cases inside lemmas of the refinement proof above. The harmless rows pass.

### Sealed key generation and resharing

The folders [Keys](../../../lean/ties/Refine/MoulinHelpedSealed/Keys) and [ChosenMoves](../../../lean/ties/Refine/MoulinHelpedSealed/ChosenMoves) bring in sealed key generation. ChosenMoves also adds resharing among up to 256 fixed committees on ML-KEM keys chosen by corrupt members, each with its tag test. Both ask that no seed give a blank ML-KEM key ([premises](../../../lean/BOUNDS.md#s69)).

**Keys.** Keys deals with one committee whose ML-KEM keys are honestly generated, corrupt machines included. Keys does not sign key files.

**ChosenMoves.** ChosenMoves assumes that the caller tests each committee. No party can perform that test, which models the operators' approval.

- Signers sign key files through `sign_own_file`, in four rounds only, under an approval of the usual kind. At $`f = T - 1`$ this comes down to one honest approval, and no machine reads key files.
- [Filed](../../../lean/ties/Refine/MoulinHelpedSealed/ChosenMoves/Filed), a folder inside it, narrows new parties' trust by means of key files, at three bounds for one. This assumes an ideal caller, not code, that takes keys and identifiers from the stores of all honest machines.

**Bounds and conditions.** A key run must have one honest party whose calls lie on one line. The bounds also contain:

- two terms for ML-KEM, whose calls go untranslated;
- a term for failures of ML-KEM;
- a term for repeated ciphertexts, which assumes a heuristic spread.

The goal itself includes a limit of at most $`2^{23}`$ identifiers of key generation (runs storing no key are counted toward it), and a win after that limit does not count ([bounds in the Lean model](../../../lean/BOUNDS.md#s85)). For moves, it includes the trust that new parties place in a stored public part. Having these in the goal lets the network void the claims for all keys. Moves there need no approval, which leaves each key no safer than the weakest committee. [`Unhit.Approved`](../../../lean/ties/Refine/MoulinHelpedSealed/ChosenMoves/Unhit/Approved/Main.lean "Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved.Main.unforgeable") does not have the limit, the trust or the condition on sessions in its goal, for forgery and for secrets alike, against attackers that do not copy a process or repeat a draw. Its caller runs two ideal tests and uses up one approval on each key run it starts, and at most $`2^{23}`$ approvals go out overall, counted at each machine and each retry (about $`2^{18}`$ key generations among 25). These approvals are purely a count. These games all halt at $`2^{59}`$ steps. As written, their reductions void the key-only term earlier, from roughly $`2^{53}`$ steps over $`2^{23}`$ keys, at the quantum price from $`2^{47}`$, or $`2^{55}`$ for one key, and at $`2^{128}`$ queries in these three cases with no step ([computed](../../calc/security/resets-moulin-majority-work.py)). If every step starts a key run with one challenge, the core-SVP prices void the ML-KEM terms from roughly $`2^{145}`$ queries that read an entire stream, or $`2^{120}`$ in superposition, with private oracles free, and from $`2^{97}`$ classical queries with the tables of these oracles as written ([computed](../../calc/moulin/majority-sealed-terms.py)).

**Claims not made.**

- No claim maps a history of the specification that contains a move to a run of these games.
- Stored tags are not claimed to be correct, and shares are not claimed to be untorn.
- The runs that store and sign are degenerate.

**Mutants.** These proofs fail under the changes in `sealed-keys-mutants.tsv` and `sealed-moves-mutants.tsv`, in some cases inside lemmas of the refinement proof with the layer off. The harmless rows pass. The proof on key files fails under the changes in `sealed-files-mutants.tsv`, and its harmless row passes.

**Key-file calls.**

- `FourRounds::key_file` is translated, as are the three calls for a key file in six rounds.
- According to `ChosenMoves.one_sharing`, a party's three calls for a key file refuse another sharing, another request and, in six rounds, the other role.
- According to [`ChosenMoves.Served`](../../../lean/ties/Refine/MoulinHelpedSealed/ChosenMoves/Served/Main.lean "Refine.MoulinHelpedSealed.ChosenMoves.Served.serves"), these calls return a phase on the share of the batch, in the own role and on the request for attempts that are left, save for the chance in `one_sharing`. It does not read the phase or its message. On single calls the two for six rounds start the model's phase (`Served.follows`) if the batch holds the pair keys and names of the share, though no claim shows that it does.
- No bound on forgery covers a caller that signs key files in six rounds, and neither of the coordinator's calls, `FourRounds::key_file` and `coordinator::long_key_file`, has a claim.
- In `tests/mutants.tsv`, every change to these four calls, and every other change in the file, is caught by a test.

## Limitations

None of the callers in this crate, including `support/run.rs`, is covered by the bounds above.

**Approvals and clones.**

- Together with $`T - 1`$ cheaters, one misled approval is enough to expose the key. The same is true of an approval to join that a host spends as an old party. [Both lead to a forgery](../../experiments/attacks-moulin-helped/tests/hosts/moves.rs) at 2 of 3 and at 3 of 5.
- With the layer enabled, a repeated draw or a clone at every honest signer of a batch also exposes the key, regardless of what the helpers do: [with sound helpers, one approved message suffices for a forgery](../../experiments/attacks-moulin-helped/tests/hosts/copies.rs).
- If the sealed layer is disabled, cloning all honest new parties of a resharing reveals the long-term tag key.

**Identification.** The four-round phase does not identify any party that sends a value that is false but validly formed. At $`N = 2f + 1`$, a single such party halts all signing.

**Resharing.** A confirmed resharing attests to a complete sharing, but only the key file attests to the true key. [A planted share transferred a false key that every party confirmed and that signed no key file](../../experiments/attacks-moulin-helped/tests/hosts/moves.rs).

**Pads.** Pair keys strip the pads from recorded terms. [One recorded term from a helper exposed 484 of 484 shares of <i>E</i> + <i>r</i> and of the cells](../../experiments/attacks-moulin-helped/tests/hosts/kept.rs). Guarded pads take challenges modulo 3, which separates only the values -1, 0 and 1.

**Constant time.** Run on the example for x86-64 and x86-64-v3, `ct.sh` reports no secret-dependent branch, index or division in this crate. The freed blocks in its report contain the seeds of the example's machines, ML-KEM public keys and parts of outgoing messages.

**Memory wiping.** Large, short-lived parts of a state are kept in boxes, so their empty slots carry few old stack bytes along. Size assertions in `tests/wipe.rs` make sure they stay boxed. With the stack painted beforehand, `tests/wipe.rs` detects no run longer than 8 such bytes in sealed sessions of parties and coordinator, online phases included, under both the test and release profiles. The result covers runs in which no sealed round fails, among them runs in which round 1 of an online phase fails. The test can observe only bytes that no earlier call overwrote, in states and in freed blocks of at most 64 KiB. On a best-effort basis, the parties' calls overwrite the stack they used.

This crate inherits the limitations of moulin-majority and moulin-core.

## See also

- [Measured rows](../../../benchmarks/designs/moulin-helped.md)
- [Lean model](../../../lean/MoulinHelped)
- [Translation](../../../lean/ties/Rust/MoulinHelped)
