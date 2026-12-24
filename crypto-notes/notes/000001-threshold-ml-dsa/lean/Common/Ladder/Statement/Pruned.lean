import Common.Ladder.Statement.Published
/-! # The step to the published form of SelfTargetMSIS, for counts on branches of positive probability

`OneOracle` counts calls on each branch of a draw (`Prog.Calls`). Many reductions count them only on branches of positive
probability, for any answers of the hash (`Law.Calls`). A solver with the other branches cut off has the same distribution,
and it meets the first count. The cut is a device of the count: its test may be hard to compute, and `PruneIsIdle` shows that
the solver wins as often without it. A win of a solver is shown at a wide bound only (`Witness/OneOracle`). -/
noncomputable section
namespace Common
open Classical

/-- The program with each draw sent back to its support: a value outside it is read as one fixed value inside. -/
def prune {Q α : Type} {R : Q → Type} : Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => prune (k (if b ∈ p.support then b else p.support_nonempty.some))
  | .ask x k => .ask x fun r => prune (k r)
/-- In the random oracle model, a classical solver of ML-DSA-65's form with two calls, with at most `n` calls of the hash
(`Law.Calls`), gives a solver of the published form with at most `n + 2` calls (`Prog.Calls`). The price `oracleLoss n` is
near `2^-256` at `2^64` calls and `2^-128` at `2^128`, and it reaches 1 at `2^192`. -/
def Ladder.Pruned : Prop := ∀ (B : Rho × Mat → Vec 6 Fq → P World.Target) (n : ℕ),
  (∀ a t, Law.Calls (fun _ => true) (B a t) n) → let B' := Ladder.toOne fun a t => prune (B a t)
  World.rom.stmsis65 B ≤ Ladder.stmsisPublished B' + Ladder.oracleLoss n ∧ ∀ A t, (B' A t).Calls (fun _ => true) (n + 2)
/-- The cut changes nothing in the published game. -/
def Ladder.PruneIsIdle : Prop := ∀ B : Rho × Mat → Vec 6 Fq → P World.Target,
  Ladder.stmsisPublished (Ladder.toOne fun a t => prune (B a t)) = Ladder.stmsisPublished (Ladder.toOne B)
end Common
