import Refine.SeedEngine.Witness.Placed
import Refine.SeedEngine.Statement.PlaceRows
/-! # Plans of the crate's tests keep the rules on forms and panels -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

instance (P : Plan) : Decidable (Panels P) := by unfold Panels; infer_instance
instance (L : Line) (s : Step) : Decidable (Repeats L s) := by
  have h : Repeats L s ↔ Repeats L s := .rfl
  conv at h => rhs; unfold Repeats; rw [@ite_inst _ (s.out = none)]
  exact decidable_of_iff' _ h
theorem panels_met : ∀ P ∈ plans, Panels P := by decide +kernel
/-- Each place with a form has a line that repeats it. -/
theorem repeats_met : ∀ P ∈ plans, ∀ s ∈ P.steps.val, s.form.isSome → ∃ L ∈ P.lines.val, Repeats L s := by decide +kernel
/-- Control: with degree two, three senders of a product are too few. -/
theorem panels_fail : ¬ Panels { flat with terms.f := u 2 } := by decide +kernel

end Refine.SeedEngine.Batch.Witness
