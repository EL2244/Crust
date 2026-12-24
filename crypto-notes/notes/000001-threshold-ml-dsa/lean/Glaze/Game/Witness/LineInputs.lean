import Glaze.Game.Proof.Line.Top
/-! # The inputs of the programs for heavy draws exist -/
namespace Glaze.Game.Witness
open Finset JointTest

/-- On each row, all signers but one may cheat, at an admissible challenge. -/
theorem line_inputs : ∀ ρ ∈ rows, ∃ (C : Finset (Party ρ)) (h : ℕ) (c : Chal), 1 ≤ h ∧ h ≤ ρ.m ∧ h + #C = ρ.T ∧ Fit c := fun ρ hρ => by
  obtain ⟨c, f⟩ := Prem.exists_fit
  have t : 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N := (by decide +kernel : ∀ ρ ∈ rows, 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N) _ hρ
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simp; omega)
  exact ⟨C, 1, c, le_rfl, Nat.le_add_left .., by omega, f⟩

end Glaze.Game.Witness
