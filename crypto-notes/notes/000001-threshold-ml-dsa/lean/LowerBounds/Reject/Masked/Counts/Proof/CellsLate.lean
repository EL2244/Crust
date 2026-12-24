import LowerBounds.Reject.Masked.Counts.Proof.CellsExp
import LowerBounds.Reject.Masked.Counts.Proof.Dual
/-! # The count from a whole chain, in three intervals of the first level -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Real Finset
open LowerBounds.Reject.Gauss (discount)
open scoped ENNReal

namespace Cells

theorem ofReal_le {y : ℝ} {N : ℕ} (hN : 0 < N) (h : y ≤ 1 / N) : ENNReal.ofReal y ≤ 1 / (N : ℝ≥0∞) := by
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

theorem le_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem two_powers {d₁ d₂ u₁ u₂ x x' : ℝ} (h1 : exp (-u₁) ≤ d₁) (h2 : exp (-u₂) ≤ d₂) (hu : u₁ ≤ u₂) (h0 : 0 ≤ x) (hx : x ≤ x')
    (hx1 : x ≤ 1) : 1 - (u₁ * (1 - x') + u₂ * x') / 2 ≤ d₁ ^ ((1 - x) / 2) * d₂ ^ (x / 2) := by
  have a1 := rpow_le_rpow (exp_pos _).le h1 (show 0 ≤ (1 - x) / 2 by linarith)
  have a2 := rpow_le_rpow (exp_pos _).le h2 (show 0 ≤ x / 2 by linarith)
  refine le_trans ?_ (mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1))
  rw [← exp_mul, ← exp_mul, ← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hx)]

theorem loss : 1 / √(1 - 24 * 0.00837) + 1 / √(1 - 2 * 24 * 0.00837) - 1 ≤ exp (24 * 0.0144) := by
  have a1 : (0.8939 : ℝ) ≤ √(1 - 24 * 0.00837) := le_sqrt_of_sq_le (by norm_num)
  have a2 : (0.7734 : ℝ) ≤ √(1 - 2 * 24 * 0.00837) := le_sqrt_of_sq_le (by norm_num)
  have b1 := one_div_le_one_div_of_le (by norm_num) a1
  have b2 := one_div_le_one_div_of_le (by norm_num) a2
  have c : (1.4127 : ℝ) ≤ exp (24 * 0.0144) := le_exp_of 0 (by norm_num) (by norm_num)
  norm_num at b1 b2 c ⊢
  linarith

variable {M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι] {P : Model 17 11 256 M D}

theorem discount_wide (hW : Wide P) {τ : ℝ} (hτ : 0 ≤ τ) (h : 2 * τ * (1 / 5) < 256) :
    1 - 2 * τ * (1 / 5) / 256 ≤ discount (256 : ℕ) τ (P.weight 49) := by
  have := discount_ge (n := (256 : ℕ)) (by norm_num) hτ (fun r => (hW.2 r).1) (fun r => (hW.2 r).2)
    (sum_weight P (lt_of_lt_of_le (by norm_num) hW.1).ne') (by exact_mod_cast h)
  exact_mod_cast this

theorem late_cell (hS : Sharp) {X : Chain 17 M L ι} {Ξ : Fin 17 → Euc (Fin M ⊕ ι)} (hP : P.Ok 49) (hW : Wide P)
    (hX : X.Ok P.key) (hp : ∀ J, 0 < X.pad J) (hf : ∀ h, X.pad (X.first h) = 1 / 200) (hc : crowd X ≤ 88400) (hΞ : X.Shift Ξ)
    (hv : value Ξ * P.base 49 = 1.84 * 0.020277 ^ 2) (hK : KeyFree P X.miss X.lack (1 / 2 ^ 64))
    {lo hi ϱ' t E Bo x₁ x₂ u ς inv : ℝ} (hlo : lo ≤ one X Ξ) (hhi : one X Ξ ≤ hi) (lo0 : 0 ≤ lo)
    (hς : ς = 1 - 16 ^ 2 / (17 ^ 2 * (1 + 1 / 200) * hi)) (hinv : inv = (1 + 1 / 200) * (17 * hi - 16 ^ 2 / (17 * (1 + 1 / 200))))
    (n1 : 0 ≤ ς ∧ ς ≤ 1) (n2 : 0 < inv) (n3 : 8 / 7 * (1 - lo / 1.84) ≤ ϱ') (n4 : ϱ' < 1) (ht : 0 < t)
    (htK : t ^ 2 * (1 + ϱ') ≤ 7.6 ^ 2 * (1 - ϱ')) (hE : 0 < E) (hE' : E ≤ exp (t ^ 2 / 2))
    (hB : 7.7275 * (1 / (2.50662 * E)) * ((1 + ϱ') / (7.6 * t)) * 67543000000000 ≤ Bo)
    (n5 : 67543000000000 * (34 * (1 / 2 ^ 64) * inv) ≤ x₁ ^ 2) (x1 : 0 ≤ x₁)
    (n6 : 4 * (1 / 2 ^ 64) * 144.1 * (Bo * 88400) ≤ x₂ ^ 2) (x2 : 0 ≤ x₂) (hu : 0 ≤ u) (hu2 : u ≤ 0.148)
    (n7 : 1 ≤ (1 - 2 * (1.795 * 49 * ς) * (1 / 5) / 256) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6))
    (n8 : 3.44 ≤ 7.7196 * 0.46758 * (1 - (u * (1 - (1 - lo / 1.84)) + 0.148 * (1 - lo / 1.84)) / 2))
    (n9 : x₁ + x₂ < 1) (n10 : 27 ≤ 30.74 * ((1 - x₁) * (1 - x₁ - x₂))) : P.pass ≤ 1 / 27 := by
  have hb := hW.1
  have hb0 : 0 < P.base 49 := lt_of_lt_of_le (by norm_num) hb
  have v0 : 0 < value Ξ := (mul_pos_iff_of_pos_right hb0).1 (by rw [hv]; norm_num)
  have v1 : value Ξ ≤ 1.84 := by
    by_contra hn
    have := not_le.1 hn
    nlinarith
  have l0 : 0 ≤ 1 - X.share Ξ 0 := by
    rw [share_zero, sub_nonneg, div_le_one v0]; exact one_le_value X Ξ
  have l1 : 1 - X.share Ξ 0 ≤ 1 - lo / 1.84 := by
    rw [share_zero]
    exact sub_le_sub_left (div_le_div₀ (lo0.trans hlo) hlo v0 v1) 1
  have l2 : 1 - lo / 1.84 ≤ 1 := sub_le_self _ (by positivity)
  have hbb : (((17 : ℕ) : ℝ) * √(value Ξ * P.base 49)) ^ 2 = 289 * (1.84 * 0.020277 ^ 2) := by
    rw [hv, mul_pow, sq_sqrt (by norm_num)]; norm_num
  have hbl : (0.46758 : ℝ) ≤ ((17 : ℕ) : ℝ) * √(value Ξ * P.base 49) :=
    le_of_sq (by rw [hbb]; norm_num) (by positivity)
  have hG : X.Gap (1 / inv) := by
    have := gap_of_le (by norm_num) hX hΞ hf hhi
    rw [hinv]; convert this using 3; norm_num
  have hPk : X.Peak Ξ ς := by
    have := peak_of_le (by norm_num) hX hΞ hf hhi
    rw [hς]; convert this using 3 <;> norm_num
  have hϱ : (15 + 1) / (15 - 1) * (1 - X.share Ξ 0) ≤ ϱ' := le_trans (by norm_num at l1 ⊢; linarith) n3
  have main := hS 17 11 256 M L D ι P X Ξ 49 (1 / 2 ^ 64) 7.6 3.44 (1 / inv) ς (24 / 23) 24 15 1.795 0.00837 0.0144 x₁ x₂ hP hX hp
    hΞ (by positivity) hK (by norm_num) (by norm_num) (by positivity) hG hPk n1.2
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (fun r => ?_) (fun r => ?_)
    (by norm_num) (hϱ.trans_lt n4) loss ?_ ?_ ?_ n9
  · refine main.trans (ofReal_le (N := 27) (by norm_num) ?_)
    have a1 : (30.74 : ℝ) ≤ exp (3.44 - 0.0144) := le_exp_of 3 (by norm_num) (by norm_num)
    have a2 : 0 < (1 - x₁) * (1 - x₁ - x₂) := by nlinarith
    rw [show (-3.44 + 0.0144 : ℝ) = -(3.44 - 0.0144) by ring, exp_neg, div_le_div_iff₀ a2 (by norm_num),
      inv_mul_le_iff₀ (exp_pos _)]
    push_cast
    nlinarith
  · rw [hbb]
    have := (hW.2 r).2
    norm_num at this ⊢
    linarith
  · have := (hW.2 r).2
    norm_num at this ⊢
    linarith
  · rw [← sqrt_mul (by have := tail_pos 7.6; positivity)]
    refine sqrt_le_iff.2 ⟨x1, le_trans ?_ n5⟩
    refine mul_le_mul inv_tail_a (le_of_eq ?_) (by positivity) (by norm_num)
    field_simp; norm_num
  · have c0 : ∀ r : Fin (L + 1), 0 ≤ ∑ J with X.level J ≤ r, (1 + 1 / X.pad J) := fun r =>
      sum_nonneg fun J _ => by have := hp J; positivity
    have c1 : ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J) ≤ 88400 :=
      (sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩)
        fun r _ _ => c0 r).trans hc
    have c2 := both_a (mul_nonneg (by norm_num) l0) hϱ n4 ht htK hE hE' hB
    have c3 := mul_le_mul c2 c1 (sum_nonneg fun r _ => c0 r) ((both_nonneg _ _).trans c2)
    have c4 : exp (3.44 + 7 * (289 * (1.84 * 0.020277 ^ 2))) ≤ 144.1 := exp_le_of 4 (by norm_num) (by norm_num) (by norm_num)
    have c5 := mul_nonneg (both_nonneg 7.6 ((15 + 1) / (15 - 1) * (1 - X.share Ξ 0)))
      (sum_nonneg (s := {r | r ≠ 0 ∧ X.share Ξ r ≠ 0}) fun r _ => c0 r)
    refine le_of_sq (le_trans ?_ n6) x2
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt c5, hbb, ← exp_nat_mul]
    refine mul_le_mul (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c4 (by norm_num))) c3 c5 (by norm_num)
    rw [exp_add, show ((2 : ℕ) : ℝ) * ((15 - 1) * (289 * (1.84 * 0.020277 ^ 2)) / 4) = 7 * (289 * (1.84 * 0.020277 ^ 2)) by
      push_cast; ring]
    ring
  · have d1 := (exp_neg_le hu n7).trans (discount_wide hW (by have := n1.1; positivity) (by linarith only [n1.2]))
    have d2 := (exp_neg_le (u := 0.148) (by norm_num) (by norm_num)).trans
      (discount_wide hW (τ := 1.795 * 49) (by norm_num) (by norm_num))
    have d3 := two_powers d1 d2 hu2 l0 l1 (l1.trans l2)
    have d4 := depth_a (κ := 3.44) (by norm_num) (by norm_num)
    refine n8.trans (mul_le_mul (mul_le_mul d4 hbl (by norm_num) (by linarith only [d4])) d3 (by linarith only [n8])
      (mul_nonneg (by linarith only [d4]) (by positivity)))

end Cells
open Cells

theorem lateCount_of (h : Sharp) : LateCount := by
  intro M L D ι _ _ _ P X Ξ hP hW hX hp hf hc hΞ hv hK
  have h0 := le_one (by norm_num) hX hΞ hf
  have hb := hW.1
  have v1 : value Ξ ≤ 1.84 := by
    by_contra hn
    have := not_le.1 hn
    nlinarith
  rcases le_total (one X Ξ) 1.1 with a | a
  · refine late_cell h hP hW hX hp hf hc hΞ hv hK (ϱ' := 0.525) (t := 4.24) (E := 8000) (Bo := 1240000000) (x₁ := 0.0217)
      (x₂ := 0.059) (u := 0.028) h0 a (by norm_num) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ (le_exp_of 8 (by norm_num) (by norm_num))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  rcases le_total (one X Ξ) 1.4 with b | b
  · refine late_cell h hP hW hX hp hf hc hΞ hv hK (ϱ' := 0.46) (t := 4.6) (E := 39000) (Bo := 230000000) (x₁ := 0.0334)
      (x₂ := 0.026) (u := 0.0524) a b (by norm_num) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ (le_exp_of 10 (by norm_num) (by norm_num))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine late_cell h hP hW hX hp hf hc hΞ hv hK (ϱ' := 0.46) (t := 4.6) (E := 39000) (Bo := 230000000) (x₁ := 0.0453)
      (x₂ := 0.026) (u := 0.0744) b ((one_le_value X Ξ).trans v1) (by norm_num) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (le_exp_of 10 (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

end LowerBounds.Reject.Masked.Counts
