import Gyre.Engine.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Last
noncomputable section
namespace Gyre.Engine.ReadsOn
open Common _root_.ReadsOn

theorem step : Step := fun _ E NG N 𝒜 => ⟨fun _ => rfl, fun X => (verifier X).2 _ _ _ _ (run X.out E 𝒜)
  (fun a => (.of (a.1.1.rho, E a.1.1.rho) a.1.1.t, a.1.2)) (fun a => (∃ i, (a.2.1.stored i a.1.1).isSome) ∧
    ¬ a.2.1.Excused a.1.1 a.1.2.1 ∧ a.2.1.born.length ≤ NG ∧ (a.2.1.first.map (·.2.2)).sum ≤ N) 55⟩
theorem lead_of (h : Unforgeable) : Lead := fun p X E 𝒜 NG N qG a L ok b l =>
  ((step p E NG N 𝒜).2 X).trans (add_le_add (h p X.out E 𝒜 NG N qG a L ok b l) le_rfl)
theorem pins : Pins := fun _ H E _ _ 𝒜 => ⟨fun _ => pr_imp _ (run H E 𝒜) fun _ h => passes_fixed h.1, fun h => pr_never _ (run H E 𝒜) fun _ => h _⟩
end Gyre.Engine.ReadsOn
