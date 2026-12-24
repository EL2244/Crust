import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Centred.Game.Statement.Key
-- A copy of `Glaze.Centred.Proof.Check.Deal` at the constants of ML-DSA-87.
/-! # The zero deal has a positive chance -/
noncomputable section
namespace Glaze.Game.Centred
open Common Finset

theorem wide_zero (ρ : Row) (v : ℚ → ℚ) : wide ρ v 0 ≠ 0 := by
  have g (s : ℝ) : gauss s 0 0 ≠ 0 := by
    rw [gauss]
    split_ifs with h
    · exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (ENNReal.inv_ne_zero.2 h.2)
    · exact (PMF.mem_support_pure_iff ..).2 rfl
  rw [wide, Gauss.gauss₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => g _) (prod_ne_zero_iff.2 fun _ _ => g _)
theorem zero_deal (ρ : Row) : (⟨0, 0⟩ : Deal ρ) ∈ (deal ρ).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  all_goals rw [PMF.mem_support_iff, indep_apply]
  · exact prod_ne_zero_iff.2 fun _ _ => wide_zero ρ _
  · refine prod_ne_zero_iff.2 fun G _ => ?_
    cases ρ.noise G with
    | none => exact (PMF.mem_support_pure_iff ..).2 rfl
    | some a => exact (PMF.mem_support_map_iff ..).2 ⟨0, wide_zero ρ _, by simp⟩
/-- An event that holds at the zero deal has a positive chance. -/
theorem deal_pos {ρ : Row} {P : Deal ρ → Prop} (h : P ⟨0, 0⟩) : 0 < ((deal ρ).toOuterMeasure {d | P d}).toReal :=
  ENNReal.toReal_pos (fun e => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 e) (zero_deal ρ) h)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (((deal ρ).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))))
/-- At the zero deal each rest is zero, for a cut that is zero on zero estimates. -/
theorem rest_zero {ρ : Row} {cut : Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair} (h : ∀ S i, cut S i 0 = 0) (S i) :
    ((⟨0, 0⟩ : Deal ρ).heldBy i).share S i - cut S i ((⟨0, 0⟩ : Deal ρ).heldBy i).estimate = 0 := by
  have : ((⟨0, 0⟩ : Deal ρ).heldBy i).estimate = 0 := funext fun G => by simp [Deal.heldBy]
  rw [this, h]; simp [Deal.share, Deal.heldBy]

end Glaze.Game.Centred
