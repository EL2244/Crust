import Refine.SeedEngine.Witness.Plan
import Refine.SeedEngine.Statement.HonestRun
/-! # Plans of the crate's tests keep the rules on slots, panels and wires -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

instance (P : Plan) (w : ℕ) : Decidable (Spread P w) := by unfold Spread; infer_instance
instance (o : Op) (p : U32 → Prop) [DecidablePred p] : Decidable (∀ U, o = .OfSet U → p U) := by
  cases o with
  | OfSet U => exact decidable_of_iff (p U) (by simp)
  | _ => exact isTrue (by simp)
set_option synthInstance.maxSize 2048 in
instance (P : Plan) : Decidable (Placed P) := @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
  (by dsimp only; infer_instance)
theorem placed_met : ∀ P ∈ plans, Placed P := by decide +kernel
/-- Controls: a plan that lists its first place twice, or whose narrow panel is empty, breaks the rules. -/
theorem placed_fails : ¬ Placed { adder with steps := v (adder.steps.val.take 1 ++ adder.steps.val) } ∧
    ¬ Placed { sums with parties.narrow := s 0 } := by decide +kernel

end Refine.SeedEngine.Batch.Witness
