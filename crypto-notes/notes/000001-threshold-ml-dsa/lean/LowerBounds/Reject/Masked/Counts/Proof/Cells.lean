import LowerBounds.Reject.Masked.Counts.Proof.CellsLate
/-! # The counts from the first level alone -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Real Finset
open scoped ENNReal

namespace Cells
variable {M : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι] {P : Model 17 11 256 M D}

theorem head_cell (hS : FirstLevel) {X : Chain 17 M 0 ι} {Ξ : Fin 17 → Euc (Fin M ⊕ ι)} (hP : P.Ok 49) (hW : Wide P)
    (hX : X.Ok P.key) (hΞ : X.Shift Ξ) (hK : KeyFree P X.miss X.lack (1 / 2 ^ 64)) {K κ m Bq inv ς b e x E : ℝ} {N : ℕ}
    (hN : 0 < N) (K0 : 0 < K) (hκ : 2 ≤ κ ∧ κ ≤ 4) (hm : 0 ≤ m ∧ m ≤ depth K κ) (hB : 1 / tail K ≤ Bq ^ 2) (B0 : 0 ≤ Bq)
    (i0 : 0 < inv) (hG : X.Gap (1 / inv)) (hPk : X.Peak Ξ ς) (hς : 0 ≤ ς ∧ ς ≤ 1) (b0 : 0 ≤ b)
    (hb : b ^ 2 ≤ 289 * (value Ξ * P.base 49)) (e0 : 0 ≤ e) (he : e ^ 2 ≤ 1 - 2 * (κ / 2 * 49 * ς) * (1 / 5) / 256)
    (n1 : κ ≤ m * b * e) (x0 : 0 ≤ x ∧ x < 1) (n2 : (1 + Bq) ^ 2 * (17 * (1 / 2 ^ 64) * inv) ≤ x ^ 2) (hE : E ≤ exp κ)
    (n3 : N ≤ E * (1 - x) ^ 2) : P.pass ≤ 1 / N := by
  have hj : max 1 (κ / 2) = κ / 2 := max_eq_right (by linarith [hκ.1])
  have hx : (1 + √(1 / tail K)) * √((17 : ℕ) * (1 / 2 ^ 64) / (1 / inv)) ≤ x := by
    refine le_of_sq (le_trans ?_ n2) x0.1
    rw [mul_pow, sq_sqrt (by positivity)]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (sqrt_le_iff.2 ⟨B0, hB⟩) 1) 2) (le_of_eq ?_)
      (by positivity) (by positivity)
    field_simp; norm_num
  have main := hS 17 11 256 M D ι P X Ξ 49 (1 / 2 ^ 64) K κ (1 / inv) ς hP hX hΞ (by positivity) hK K0 (by linarith [hκ.1])
    (by positivity) hG hPk hς.2 (fun r => ?_) ?_ (hx.trans_lt x0.2)
  · refine main.trans (ofReal_le hN ?_)
    have a1 : 0 < 1 - x := sub_pos.2 x0.2
    have a2 := pow_le_pow_left₀ a1.le (sub_le_sub_left hx 1) 2
    have a3 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [exp_neg, div_le_div_iff₀ ((pow_pos a1 2).trans_le a2) a3, inv_mul_le_iff₀ (exp_pos _), one_mul]
    exact n3.trans (mul_le_mul hE a2 (by positivity) (exp_pos _).le)
  · rw [hj]
    have := hW.2 r
    push_cast
    nlinarith [hκ.2, this.1, this.2]
  · rw [hj]
    have d1 := discount_wide hW (τ := κ / 2 * 49 * ς) (by have := hς.1; have := hκ.1; positivity)
      (by nlinarith [hς.1, hς.2, hκ.1, hκ.2])
    have d2 : b ≤ ((17 : ℕ) : ℝ) * √(value Ξ * P.base 49) := by
      refine le_of_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt (by nlinarith [sq_nonneg b])]
      exact hb.trans_eq (by norm_num)
    exact n1.trans (mul_le_mul (mul_le_mul hm.2 d2 b0 (hm.1.trans hm.2)) (le_sqrt_of_sq_le (he.trans d1)) e0
      (mul_nonneg (hm.1.trans hm.2) (b0.trans d2)))

end Cells
open Cells

theorem headCount_of (h : FirstLevel) : HeadCount := by
  intro M D ι _ _ _ P X Ξ hP hW hX hf hΞ hv hK
  have hb := hW.1
  rcases le_total (value Ξ) 2.2 with a | a
  · have h1 := (one_eq_value hΞ).trans_le a
    have hG := gap_of_le (by norm_num) hX hΞ hf h1
    have hPk := peak_of_le (by norm_num) hX hΞ hf h1
    refine head_cell h hP hW hX hΞ hK (N := 27) (K := 7.6) (κ := 3.45) (m := 7.7196) (Bq := 8220000) (b := 0.46758) (e := 0.959)
      (x := 0.038) (E := 31.5) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, depth_a (by norm_num) (by norm_num)⟩
      (inv_tail_a.trans (by norm_num)) (by norm_num) (by norm_num) hG hPk (by norm_num) (by norm_num)
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hv (by norm_num))) ?_ ?_ ?_ ?_ ?_
      (le_exp_of 3 (by norm_num) (by norm_num)) ?_ <;> norm_num
  · have hG : X.Gap (1 / 201) := by
      have := gap_pad hX hf
      norm_num at this ⊢
      exact this
    refine head_cell h hP hW hX hΞ hK (N := 27) (K := 7.6) (κ := 3.6) (m := 7.7196) (Bq := 8220000) (b := 0.5112) (e := 0.928)
      (x := 0.112) (E := 36.5) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, depth_a (by norm_num) (by norm_num)⟩
      (inv_tail_a.trans (by norm_num)) (by norm_num) (by norm_num) hG (peak_one X Ξ) (by norm_num) (by norm_num)
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (mul_le_mul a hb (by norm_num) (by linarith)) (by norm_num)))
      ?_ ?_ ?_ ?_ ?_ (le_exp_of 3 (by norm_num) (by norm_num)) ?_ <;> norm_num

theorem evenCount_of (h : FirstLevel) (h' : ShiftExists) : EvenCount := by
  intro M D ι _ _ _ P X γ hP hW hX hp g1 g2 hγ hK
  have g0 : 0 ≤ γ := by linarith
  have hG := gap_even g0 hp hγ
  obtain ⟨Ξ, hΞ, -⟩ := h' 17 M 0 ι X _ hX (Or.inr ⟨rfl, _, by linarith, hG⟩)
  obtain ⟨h1, h2⟩ := one_even (by norm_num) hX hΞ g0 (by linarith) hp hγ
  rw [one_eq_value hΞ] at h1
  have q : γ / (1 + ((17 : ℕ) - 1) * γ) ≤ 0.05575 := by
    rw [div_le_iff₀ (by push_cast; linarith)]; push_cast; linarith
  have hv : 1.94972 ≤ value Ξ := by
    rw [h1, le_div_iff₀ (by linarith)]; linarith
  have hPk : X.Peak Ξ 0.0623 := fun c => (h2 c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by push_cast at q ⊢; linarith)]; push_cast at q ⊢; linarith) (by positivity)) (by positivity))
  have hG' : X.Gap (1 / 2.0662) := fun c =>
    le_trans (mul_le_mul_of_nonneg_right (by norm_num at g2 ⊢; linarith) (by positivity)) (hG c)
  refine head_cell h hP hW hX hΞ hK (N := 43) (K := 8) (κ := 3.885) (m := 8.1147) (Bq := 40100000) (b := 0.4813) (e := 0.9953)
    (x := 0.0554) (E := 48.65) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, depth_b (by norm_num) (by norm_num)⟩
    (inv_tail_b.trans (by norm_num)) (by norm_num) (by norm_num) hG' hPk (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (mul_le_mul hv hW.1 (by norm_num) (by linarith)) (by norm_num)))
    ?_ ?_ ?_ ?_ ?_ (le_exp_of 3 (by norm_num) (by norm_num)) ?_ <;> norm_num

end LowerBounds.Reject.Masked.Counts
