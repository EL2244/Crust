import LowerBounds.Reject.Masked.Rows.Proof.AnyNumbers
/-! # The counts for all sharings, from the chains -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Cell
open Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.Cells

theorem any_three (h : Placed 3 5 1 700 1.19) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 5 (3 - 1) → Fin M → ℝ} {Q : Sets 5 3 → Model 3 11 256 M D} (hψ : Sharing a ψ)
    (hS : ∀ S, Signs a ψ 6.3 1.41 S (Q S)) : ∃ S, (Q S).pass ≤ 10 / (16 : ℕ) := by
  obtain ⟨S, hC⟩ := h M a ψ hψ
  have hP := (hS S).1
  have hR := ref_of (hS S).2.2.1 (hS S).2.2.2.1
  refine ⟨S, carried hC (hS S) (fun _ => True) (fun _ _ => trivial) (fun ι _ _ X Ξ hX hp hf hc hΞ hv hK _ => ?_)
    fun X Ξ hX hf hΞ hv hK _ => ?_⟩
  · have a0 := le_one (by norm_num) hX hΞ hf
    have top := (one_le_value X Ξ).trans hv.le
    refine late hP hR hX hp hΞ hK hc hv a0 (gap_of_le (by norm_num) hX hΞ hf top) (peak_of_le (by norm_num) hX hΞ hf top) depth_b tail_b 16
      0.51234 1 21 0.0663608 0.0044038 0.00008518 0.000129 0.99829 0.99658 0.02275 0.03675 0.181 6.412 845000000 1.748 1.6689 0.01039 0.000002
      (le_exp 20 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) (exp_le_of 0 (by norm_num) (by norm_num) (by norm_num))
      (le_exp 0 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  rcases le_total (value Ξ) 1.5 with b | b
  · have b' := (one_eq_value hΞ).trans_le b
    refine head hP hR hX hΞ hK hv (gap_of_le (by norm_num) hX hΞ hf b') (peak_of_le (by norm_num) hX hΞ hf b') depth_b (Bq := 12125800) (tail_b.trans (by norm_num)) 16
      0.512196 1 0.0663608 0.025606 0.0087328 1.66895 (le_exp 0 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · have hG : X.Gap (1 / 201) := by
      have := gap_pad hX hf
      norm_num at this ⊢
      exact this
    refine head hP hR hX hΞ hK b hG (peak_one X Ξ) depth_a (Bq := 2636710) (tail_a.trans (by norm_num)) 16
      0.542916 1 0.0745047 0.036742 0.015076 1.72101 (le_exp 0 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem any_seven (h : Placed 7 10 3 10100 1.52) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 10 (7 - 1) → Fin M → ℝ} {Q : Sets 10 7 → Model 7 11 256 M D} (hψ : Sharing a ψ)
    (hS : ∀ S, Signs a ψ 6.3 1.41 S (Q S)) : ∃ S, (Q S).pass ≤ 10 / (36 : ℕ) := by
  obtain ⟨S, hC⟩ := h M a ψ hψ
  have hP := (hS S).1
  have hR := ref_of (hS S).2.2.1 (hS S).2.2.2.1
  refine ⟨S, carried hC (hS S) (fun _ => True) (fun _ _ => trivial) (fun ι _ _ X Ξ hX hp hf hc hΞ hv hK _ => ?_)
    fun X Ξ hX hf hΞ hv hK _ => ?_⟩
  · have a0 := le_one (by norm_num) hX hΞ hf
    have top := (one_le_value X Ξ).trans hv.le
    refine late hP hR hX hp hΞ hK hc hv a0 (gap_of_le (by norm_num) hX hΞ hf top) (peak_of_le (by norm_num) hX hΞ hf top) depth_b tail_b 36
      1.3511 1 21 0.174999 0.030625 0.0005924 0.000917 0.98808 0.97601 0.01871 0.03675 0.38 5.161 607000 5.256 3.8581 0.02489 0.00057
      (le_exp 13 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) (exp_le_of 1 (by norm_num) (by norm_num) (by norm_num))
      (le_exp 1 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  rcases le_total (value Ξ) 1.9 with b | b
  · have b' := (one_eq_value hΞ).trans_le b
    refine head hP hR hX hΞ hK hv (gap_of_le (by norm_num) hX hΞ hf b') (peak_of_le (by norm_num) hX hΞ hf b') depth_b (Bq := 12125800) (tail_b.trans (by norm_num)) 36
      1.35299 1 0.174999 0.022261 0.021421 3.86897 (le_exp 1 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · have hG : X.Gap (1 / 201) := by
      have := gap_pad hX hf
      norm_num at this ⊢
      exact this
    refine head hP hR hX hΞ hK b hG (peak_one X Ξ) depth_a (Bq := 2636710) (tail_a.trans (by norm_num)) 36
      1.42574 1 0.195655 0.036742 0.023028 4.16093 (le_exp 1 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem any_thirteen (h : Placed 13 19 3 21400 1.738) {M : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ}
    {ψ : Sets 19 (13 - 1) → Fin M → ℝ} {Q : Sets 19 13 → Model 13 11 256 M D} (hψ : Sharing a ψ)
    (hS : ∀ S, Signs a ψ 6.3 1.41 S (Q S)) : ∃ S, (Q S).pass ≤ 10 / (130 : ℕ) := by
  obtain ⟨S, hC⟩ := h M a ψ hψ
  have hP := (hS S).1
  have hR := ref_of (hS S).2.2.1 (hS S).2.2.2.1
  refine ⟨S, carried hC (hS S) (fun _ => True) (fun _ _ => trivial) (fun ι _ _ X Ξ hX hp hf hc hΞ hv hK _ => ?_)
    fun X Ξ hX hf hΞ hv hK _ => ?_⟩
  · have a0 := le_one (by norm_num) hX hΞ hf
    have top := (one_le_value X Ξ).trans hv.le
    rcases le_total (one X Ξ) 1.15 with b | a1
    · refine late hP hR hX hp hΞ hK hc hv a0 (gap_of_le (by norm_num) hX hΞ hf b) (peak_of_le (by norm_num) hX hΞ hf b) depth_c tail_c 130
        2.7106 1.3901 21 0.347524 0.12078 0.002337 0.00399 0.95211 0.90168 0.01309 0.05189 0.471 4.677 56100 50.43 14.978 0.04241 0.014
        (le_exp 10 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) (exp_le_of 3 (by norm_num) (by norm_num) (by norm_num))
        (le_exp 2 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    rcases le_total (one X Ξ) 1.45 with b | a2
    · refine late hP hR hX hp hΞ hK hc hv a1 (gap_of_le (by norm_num) hX hΞ hf b) (peak_of_le (by norm_num) hX hΞ hf b) depth_b tail_b 130
        2.675 1.3719 21 0.347524 0.12078 0.002337 0.00399 0.95211 0.90168 0.02058 0.05118 0.373 5.203 755000 48.66 14.454 0.04038 0.0023
        (le_exp 13 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) (exp_le_of 3 (by norm_num) (by norm_num) (by norm_num))
        (le_exp 2 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    refine late hP hR hX hp hΞ hK hc hv a2 (gap_of_le (by norm_num) hX hΞ hf top) (peak_of_le (by norm_num) hX hΞ hf top) depth_b tail_b 130
      2.6766 1.3727 21 0.347524 0.12078 0.002337 0.00399 0.95211 0.90168 0.02553 0.05121 0.183 6.398 773000000 48.74 14.477 0.0491 0.000059
      (le_exp 20 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) (exp_le_of 3 (by norm_num) (by norm_num) (by norm_num))
      (le_exp 2 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  rcases le_total (value Ξ) 2 with b | b
  · have b' := (one_eq_value hΞ).trans_le b
    refine head hP hR hX hΞ hK hv (gap_of_le (by norm_num) hX hΞ hf b') (peak_of_le (by norm_num) hX hΞ hf b') depth_b (Bq := 12125800) (tail_b.trans (by norm_num)) 130
      2.67893 1.3395 0.347524 0.028094 0.039495 14.5694 (le_exp 2 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · have hG : X.Gap (1 / 201) := by
      have := gap_pad hX hf
      norm_num at this ⊢
      exact this
    refine head hP hR hX hΞ hK b hG (peak_one X Ξ) depth_a (Bq := 2636710) (tail_a.trans (by norm_num)) 130
      2.69787 1.349 0.372799 0.050271 0.031382 14.848 (le_exp 2 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

end LowerBounds.Reject.Masked.Rows.Cell
