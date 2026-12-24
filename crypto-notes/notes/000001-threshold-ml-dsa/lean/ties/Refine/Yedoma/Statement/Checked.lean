import Refine.SeedEngine.Statement.RunCalls
/-! # Facts behind the laws check and grow, on the engine's own programs of a size under 2^31

This file reads the translation of seed-engine and not that of yedoma, so it speaks of programs of the engine and not of nets.
May and next are those of Refine.SeedEngine, whose claims show that each call of the builder returns the program next.
May needs lists of lanes from the call picks, and a size under 2^31. Statement/Code.lean states the laws themselves of the engine's code. -/
noncomputable section
namespace Refine.Yedoma.Checked
open Aeneas Aeneas.Std Result seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Full
open seed_engine.program hiding Ring Unit
open Build (most)

/-- The last round after which a wire or a reply of a row stands that the next check covers. -/
def rowsStand (c : Program) : ℕ :=
  let P := (settle c).plan
  most ((uncovered (settle c)).map fun i =>
    most ((lineWires (line P i)).map (fun w => (node P w).ready.val) ++ (line P i).public.toList.map fun u => (shown P u.val).ready.val))

/-- **A check gives a new number and the round v of its Verdict.** If v is not later than after, the program is refused, and v is
at most 64 rounds past the later of after and the rows. A refused program stays refused under each call, and grow refuses it. -/
def Claim : Prop := Words64 →
  (∀ c after, May c (.check after) → ∃ k c' v, runs.Program.check c after = ok (k, c') ∧ k.val = c.plan.checks.val.length ∧
    runs.Program.verdict c' k = ok v ∧ (v.val ≤ after.val → c'.refused) ∧ v.val ≤ max after.val (rowsStand c) + 64) ∧
  (∀ c x, May c x → c.refused → (x.next c).refused) ∧
  ∀ c, May c .grow → c.refused → ∃ c', runs.Program.grow c = ok (.Err .Order, c') ∧ c'.refused

end Refine.Yedoma.Checked
