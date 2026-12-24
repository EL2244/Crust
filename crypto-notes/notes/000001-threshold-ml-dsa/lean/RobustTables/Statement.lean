import RobustTables.Statement.Claims
import RobustTables.Statement.Progress
import RobustTables.Statement.Rate
import RobustTables.Statement.Verified
import RobustTables.Statement.Chosen
import RobustTables.Statement.Sworn.Game
import RobustTables.Statement.Sworn.Blame
import RobustTables.Statement.Sworn.Foul
import RobustTables.Statement.Run.Game
import RobustTables.Statement.Both.Game
import RobustTables.Statement.Both.Blame
import RobustTables.Statement.Batches.Translator
import RobustTables.Statement.Chain.Translator
import RobustTables.Statement.Whole.Game
import RobustTables.Statement.Joined.Whole
import RobustTables.Statement.Joined.Blame
import RobustTables.Statement.Coded.Sworn.Game
import RobustTables.Statement.Coded.Sworn.Replies

/-! # Robust Frazil

The text is proofs/frazil-robust.md, and the specification is specs/frazil-robust.md. The files are read in this order, after `MoulinTables/Statement/{Vault, Signers, Wire}`.

* `Setting`: the profile, the further oracles and the new messages as functions of points.
* `Parties`: the honest holders and the game.
* `Layers` and `Claims`: the reduction to the ideal steps of Frazil, and the claims on secrecy.
* `Requests`, `Coded/Sworn/Requests` and `RequestsAbove`: the forger's calls of the hash, counted by requests. They are read after the game that they name.
* `Counts` and `Chosen`: the queue of late parties, the audited set and the count of attempts, apart from the protocol.
* `Coordinator` and `Progress`: the honest coordinator, the cheaters, and the claims on blame and progress.
* `Rate` and `Verified`: how often tested positions pass the verdict, and give a signature but for the count of hints, in the run of `Progress` with `H` as a random oracle. For long
  lists the numbers rest on a share of challenges that programs give.
* `Sworn/Wires` and `Sworn/Game`: accounts, signatures for claims and pair keys as code, over `RobustTools`, for secrecy. The short path is `host`, `deed`,
  `sworn`, `unsworn` and `price`. `Sworn/Blame` runs the coordinator against these holders, and `Sworn/Foul` counts the attempts that are not clean.
* `Run/Forms` and `Run/Game`: the run for `u` on messages, for secrecy.
* `Batches/Program`, `Batches/Game` and `Batches/Translator`: batches on the messages of the engine, for secrecy. Each of these three games replaces its own tools and keeps the
  others ideal.
* `Both/Wires` and `Both/Game`: accounts, signatures, pair keys and the run for `u` together, over ideal batches, for secrecy. The honest account of a run does not join its
  products as the text does. `Both/Blame` runs the coordinator against these holders. Its claims have content under caps with room for this account, which those of the text do not give,
  and cover a session of the text only before its first Mask.
* `Chain/Shown`, `Chain/Game` and `Chain/Translator`: batches and the run for `u` together, for secrecy. Slots follow the index, so no bound follows for holders of the text or of the
  specification, which accept large batches among fewer than all holders.
* `Whole/Wires` and `Whole/Game`: the same with accounts after the lock, signatures and pair keys, within the limits of `Chain` and `Both`.
* `Joined/Forms`, `Joined/Run`, `Joined/Game` and `Joined/Whole`: accounts whose products are joined by shared factors, the account of a run in this form (the second form of the text), and
  the games of `Both` (with `e_u` shown early) and of `Whole` with such accounts, for secrecy. `Joined/Blame` runs the coordinator against the holders of `Joined/Game`, with the account joined and `e_u` shown early.
* `Coded/Forms`, `Coded/Codes` and `Coded/Sworn/{Calls, Game, Replies}`: the game of `Sworn/Game` for a narrower class of adversaries, whose calls are finite data, with digests on this data,
  steps on lists and streams that are drawn as they are read. No step is counted, masks of sketches from seeds enter the class by a step on paper alone (Lemma 3
  of proofs/tables-forms-steps.md), and the games with
  the run have no such form.

**The short path for secrecy** is `step`, `move` and `game` in `Parties`, and then `Reduces`, `Unforgeable`, `InNumbers` and `ToLattices` in `Claims`.

**The claims.** Five steps (`AheadStep`, `AfterStep`, `NoiseStep`, `LowerStep`, `BareStep`) give these four. `KeysShut` says that chains and seeds show on true values alone, and `PairsShut` that no
honest pair opens. `Progress` covers blame, sound ends and the number of events, `FewFoul` the audit, and `ServesOn`, `BatchesGoOn` and `CleanForms` the work after an event. `TestedPass`,
`TestedPassDrawn`, `StockLeft`, `ListedAttempts`, `ListedSigned`, `FewBlank` and `SkippedFew` count passes on the protocol, and `VerifiedOften`, `LowMissSmall` and `LowMissRare` count
signatures but for hints. `Events`, `Misses`,
`Spends` and `Chosen` read no protocol. `SwornSim`, `SwornStep`, `SwornSigns`, `SwornNumbers` and `SwornLattices` take three ideal tools out, `SwornProgress` and `SwornFoul` do so for blame and the audit,
and `RowsExact` ties the rows of accounts to the statements. `RunStep`,
`RunPasses`, `RunNumbers`, `RunReduces` and `RunToLattices` do the same for the run for `u`, and `Batch.OnBatches` and `Batch.OnLattices` with their steps for batches.
`BothSim`, `BothStep`, `BothReduces`, `BothSigns`, `BothNumbers` and `BothLattices` join accounts and the run, and `RunRows`, `RunCleared` and `RunAdmitted` are on the account of a run.
`BothProgress`, `BothFoul` and `LookedSigns` add the run for `u` to blame and the audit, within the two limits above.
`Chain.OnChain` with `ShownStep` and six further steps joins batches and the run, and `Whole.OnWhole` with `Whole.WholeStep` and `Whole.Described` adds accounts, signatures and pair keys.
`JoinedError`, `JoinedAlone`, `JoinedDelta`, `JoinedTrue`, `JoinedRounds`, `JoinedSound`, `JoinedAccounts` and `JoinedVerdict` give Lemma A for joined accounts. `JoinedRunRows`, `JoinedFollows`,
`JoinedCleared`, `JoinedAdmitted` and `JoinedRule` are on the joined account of a run. `JoinedSim`, `JoinedStep`, `JoinedReduces`, `JoinedSigns`, `JoinedNumbers` and `JoinedLattices` redo `Both`
with it, and `Whole.Knit.OnJoinedWhole` with `Whole.Knit.JoinedWholeStep` and `Whole.Knit.JoinedWider` redoes `Whole`. `JoinedProgress`, `JoinedFoul` and `JoinedLookedSigns` redo `Both/Blame`.
`CodedTests`, `CodedSteps` and `CodedForms` are on accounts as lists, and `CodedKeys`, `CodedRules`, `CodedInputs` and `CodedReplies` on codes. `CodedHonest`, `CodedGame`, `CodedSimulator`,
`CodedReads`, `CodedStep`, `CodedSigns` and `CodedLattices` redo `Sworn/Game` on finite data, but for `SwornSim` and `SwornNumbers`. -/
