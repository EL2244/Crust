import LateApproval.Statement.Honest
import LateApproval.Statement.Keys
import LateApproval.Statement.Quantum
import LateApproval.Statement.Fine

/-! # Frazil after a late approval

The text is section 1 of proofs/one-round-on-seeds.md (Theorem 1). It changes one test of Frazil (`MoulinTables`), which is read first. The files are read in this order.

* `Gate`: approvals, the gate and the three notions.
* `Bound`: what both simulators share, the bound and its numbers.
* `Three` and `Two`: the game, the simulator and the theorem over the ideal steps, in three rounds and in two.
* `Honest`: honest runs sign after a late approval, and wait with none.
* `Keys`: many keys, each with a gate of its own.
* `Quantum`: quantum calls of the hash, over the ideal steps. This goes beyond the text.
* `Wire`: both forms on messages.
* `Engine`: three rounds on the engine, also with noise from chains and the masked values of key generation.
* `Fine`: the calls of the key-only forger, counted by signing moves.

**Not covered:** adaptive corruption; copied memory; chains and masked values in two rounds, and in three rounds apart from the engine; the engine in two rounds; many keys with messages, chains or
the engine; the steps to the published SelfTargetMSIS and to the standard's game; the step to the lattice problems for the chains and for many keys with quantum calls; quantum calls of any oracle but the hash, and of the hash on messages or the engine; the strong notion. Honest runs on messages follow from `Transparent` and `Resumes`. The game with many keys is tied to the games for one key, and not to the base one. No witness parts the three notions behind the gate. No claim has approvals by some signers only, a list that signs after a skipped one, or the run with no
approval on messages. A list that is never approved spends its attempts, which `Q` counts, so whoever may announce can spend the stock. Its price is not stated. That the
verdict must not open early is shown on one step of the proof alone (`Witness/Verdict`). -/
