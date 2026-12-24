import GyreHelped.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Last
noncomputable section
namespace GyreHelped.ReadsOn
open Common Engine _root_.ReadsOn

theorem step : Step := fun _ _ sl E count n 𝒜 => ⟨fun _ => rfl, fun X => (verifier X).2 _ _ _ Env.closed (play X.out E sl 𝒜)
  (fun a => (.of (keyOf E a.2.2 a.2.1 a.1.1).1 (keyOf E a.2.2 a.2.1 a.1.1).2, a.1.2)) (fun a => a.1.1 ∈ a.2.1.born ∧
    ¬ a.2.1.Signed a.1.1 a.1.2.1 ∧ a.2.1.born.length ≤ count ∧ ∀ r' ∈ a.2.1.born, (a.2.1.lanes r').length ≤ n) 55⟩
theorem lead_of (h : Lazy.Unforgeable65) : Lead := fun p lock sl X E 𝒜 count n Qc QG Qb Rk passes ok s b l =>
  ((step p lock sl E count n 𝒜).2 X).trans (add_le_add (h p lock sl X.out E 𝒜 count n Qc QG Qb Rk passes ok s b l) le_rfl)
theorem pins : Pins := fun _ _ sl H E _ _ 𝒜 =>
  ⟨fun _ => pr_imp Env.closed (play H E sl 𝒜) fun _ h => passes_fixed h.1, fun h => pr_never Env.closed (play H E sl 𝒜) fun _ => h _⟩
end GyreHelped.ReadsOn
