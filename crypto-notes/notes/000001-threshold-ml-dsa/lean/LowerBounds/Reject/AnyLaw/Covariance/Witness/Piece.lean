import LowerBounds.Reject.AnyLaw.Covariance.Witness.Box
import LowerBounds.Reject.AnyLaw.Covariance.Proof.Numbers
/-! # The bound for one piece says something

A piece that is uniform on a box meets the premises of the bound in two blocks, with a seventeenth of the reference
variances and the key deviations 6.3 and 1.41. The right side of the bound is then at most 0.55. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real
open LowerBounds.Reject.Gauss (Vec negacyclic level)
open scoped ENNReal NNReal

theorem fall_blocks {K k₁ h Ω₁ Ω₂ A : ℝ} (h1 : 0 ≤ Ω₁) (h2 : 0 ≤ Ω₂) (hl : 0 ≤ depth K / (A + k₁ * h)) :
    fall (256 : ℕ) 49 K k₁ h (blocks (Ω₁ / 5) (Ω₂ / 6)) A = (let l := depth K / (A + k₁ * h)
      exp (l * h + (K * l * h) ^ 2 / 8) * ((1 + 2 * l * 49 * Ω₁ / 1280) ^ (-(1280 / (2 * 49) : ℝ)) *
        (1 + 2 * l * 49 * Ω₂ / 1536) ^ (-(1536 / (2 * 49) : ℝ)))) := by
  simp only [fall]
  set l := depth K / (A + k₁ * h)
  have e1 : (1 + 2 * l * 49 * Ω₁ / 1280) ^ (-(1280 / (2 * 49) : ℝ)) =
      ((1 + 2 * l * 49 * (Ω₁ / 5) / (256 : ℕ)) ^ (-((256 : ℕ) / (2 * 49) : ℝ))) ^ 5 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1 <;> push_cast <;> ring
  have e2 : (1 + 2 * l * 49 * Ω₂ / 1536) ^ (-(1536 / (2 * 49) : ℝ)) =
      ((1 + 2 * l * 49 * (Ω₂ / 6) / (256 : ℕ)) ^ (-((256 : ℕ) / (2 * 49) : ℝ))) ^ 6 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1 <;> push_cast <;> ring
  rw [e1, e2]
  congr 1
  simp only [blocks, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

/-- For each ML-DSA-65 challenge, a piece meets the premises of `TwoBlocks` at `ρ = (6.3, 1.41)`, the reference widths,
`α = 1/17`, `Ω = (0.032, 0.05)`, `K = 8`, `k₁ = 3.7`, `k₂ = 19` and `ν = 3/4`, and its conclusion bounds the mass by 0.55. -/
theorem witness_piece (c : Fin 256 → ℤ) (hc : IsChallenge c) (h : ℝ) (hh : h = 49 * max (0.032 / 1280) (0.05 / 1536)) :
    ∃ f : Vec 11 256 → ℝ≥0, ChallengeOk 49 (negacyclic c) ∧ Measurable f ∧ ∫⁻ y, f y = 1 ∧
      Shares (negacyclic c) (volume.withDensity fun y => f y) 124000 24500 (1 / 17) (1 / 17) ∧
      depth 8 / (19 - 8) ≤ 3 / 4 ∧
      (0.032 : ℝ) ^ 2 / (1280 * 49 * 6.3 ^ 2 / (1 / 17 * 124000 ^ 2)) +
        0.05 ^ 2 / (1536 * 49 * 1.41 ^ 2 / (1 / 17 * 24500 ^ 2)) ≤ 1 ∧
      ∀ m, Under m (fun A => let l := depth 8 / (A + 3.7 * h)
        exp (l * h + (8 * l * h) ^ 2 / 8) * ((1 + 2 * l * 49 * 0.032 / 1280) ^ (-(1280 / (2 * 49) : ℝ)) *
          (1 + 2 * l * 49 * 0.05 / 1536) ^ (-(1536 / (2 * 49) : ℝ))))
        (rest 8 3.7 19 (3 / 4) h (0.032 + 0.05)) (19 * h) → m ≤ ENNReal.ofReal 0.55 := by
  rw [max_eq_right (by norm_num)] at hh
  have h0 := ok_box (T := 17) (data := Measure.dirac ()) (c := fun _ => c) measurable_const
  have h1 := equal_box (T := 17) (data := Measure.dirac ()) (c := fun _ => c) (by norm_num) (by norm_num) 0 ()
  have hC := challengeOk_negacyclic hc
  refine ⟨_, hC, measurable_boxDensity, (h0.2.2.2.1 0).2 (), by
      have h2 := h1.shares hC
      rw [Nat.cast_ofNat] at h2
      exact h2,
    (div_le_div_of_nonneg_right (depth_le (by norm_num)) (by norm_num)).trans (by norm_num), by norm_num, fun m hm => ?_⟩
  have hF : ∀ A, 19 * h ≤ A → fall (256 : ℕ) 49 8 3.7 h (blocks (0.032 / 5) (0.05 / 6)) A ≤ _ := fun A hA =>
    fall_le_line (p := 0.0804) (q := 0.00014) (l₀ := 8) (A₀ := 1) (c := 0.54) (by norm_num) (by norm_num)
      (fun r => by unfold blocks; split_ifs <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hh]; norm_num)
      (by rw [sum_map_blocks fun y => y, hh]; norm_num) (by rw [sum_map_blocks fun y => y ^ 2, hh]; norm_num)
      (by rw [hh]; norm_num) (by norm_num) (by rw [hh, level]; norm_num) (by rw [hh]; norm_num) rfl (by norm_num)
      (exp_le_of_sum (x := 0.634) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)) hA
  have hr := rest_le (K := 8) (k₂ := 19) (h := h) (s := 0.032 + 0.05) 10 (by norm_num) le_rfl (by norm_num)
    (by rw [hh]; norm_num) (by rw [hh]; norm_num)
  refine (hm.le_line (by rw [hh]; norm_num) (by rw [hh]; norm_num) (rest_nonneg (by norm_num)) fun A hA =>
    (fall_blocks (by norm_num) (by norm_num) ?_).symm.trans_le (hF A hA)).trans (ENNReal.ofReal_le_ofReal ?_)
  · exact div_nonneg (depth_pos 8).le (by rw [hh] at hA ⊢; linarith)
  · refine (add_le_add_right hr _).trans ?_
    rw [hh]; norm_num

end LowerBounds.Reject.AnyLaw.Covariance
