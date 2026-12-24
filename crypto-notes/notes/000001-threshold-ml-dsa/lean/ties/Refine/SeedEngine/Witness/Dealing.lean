import Refine.SeedEngine.Witness.Placed
import Refine.SeedEngine.Statement.LinkRun
/-! # Plans of the crate's tests keep the rules on dealers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

instance (P : Plan) : Decidable (RowsApart P) := by unfold RowsApart; infer_instance
instance (P : Plan) (d : Dealer) : Decidable (Build.Lined P d) := by unfold Build.Lined; infer_instance
instance (P : Plan) : Decidable (Dealing P) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
theorem dealing_met : (∀ P ∈ plans, Dealing P) ∧ ∀ P ∈ [adder, sums, spread], dealers P ≠ [] := by decide +kernel
/-- Control: a plan that has lost its lines breaks the rules. -/
theorem dealing_fails : ¬ Dealing { adder with lines := v [] } := by decide +kernel

end Refine.SeedEngine.Batch.Witness
