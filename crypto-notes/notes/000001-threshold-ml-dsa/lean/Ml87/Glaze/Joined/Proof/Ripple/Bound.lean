import Ml87.Glaze.Joined.Proof.Ripple.Lines
-- A copy of `Glaze.Joined.Proof.Ripple.Bound` at the constants of ML-DSA-87.
/-! # The product over the coordinates -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
variable {L : Line}

theorem bee_nonneg (L : Line) (φ : ℝ) : 0 ≤ bee L φ := sq_nonneg _
theorem expo_nonneg (h : L ∈ lines) {s : ℝ} (hs : 2 ≤ s) (φ : ℝ) : 0 ≤ expo L s φ := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  have t := (lineFacts h).t.1; have b := bee_nonneg L φ
  have a : 0 ≤ 1 - omega L := by linarith
  have c : 0 ≤ omega L := by linarith
  have d : 0 < s - 1 := by linarith
  have e : 0 ≤ s := by linarith
  have f : 0 < 1 + L.t := by linarith
  simp only [expo]
  positivity
theorem root_mem {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (√√(1 + x))⁻¹ ∧ (√√(1 + x))⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (one_le_sqrt.2 (one_le_sqrt.2 (by linarith)))⟩
theorem front_mem (h : L ∈ lines) (φ : ℝ) : 0 ≤ front L φ ∧ front L φ ≤ 1 := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨a, b⟩ := root_mem (x := bee L φ * (2 * omega L - omega L ^ 2)) (mul_nonneg (bee_nonneg L φ) (by nlinarith))
  exact ⟨pow_nonneg a _, pow_le_one₀ a b⟩
variable {v k z g : Fin 257 → ℝ} {φ s σ : ℝ}
/-- The precision of the power `s` of `fall`, in the mean of a coordinate. -/
def prec (L : Line) (s φ v : ℝ) : ℝ := s * bee L φ * v / (1 + bee L φ * v ^ 2)
theorem prec_mem (hs : 0 ≤ s) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ prec L s φ v ∧ prec L s φ v ≤ s / 2 * √(bee L φ) := by
  have b := bee_nonneg L φ
  refine ⟨by unfold prec; positivity, ?_⟩
  rw [prec, div_le_iff₀ (by positivity)]
  have e := sq_sqrt b
  have r := sqrt_nonneg (bee L φ)
  generalize √(bee L φ) = x at *
  rw [← e]
  nlinarith [mul_nonneg (mul_nonneg hs r) (sq_nonneg (x * v - 1))]
/-- A chord below the weight of a coordinate. -/
theorem chord {b w v s : ℝ} (hb : 0 ≤ b) (w0 : 0 ≤ w) (h : w ≤ v) (v1 : v ≤ 1) (hs : 2 ≤ s) :
    w / (1 + b * w ^ 2 + s * b * w * (1 - w)) + (v - w) / ((1 + b * s ^ 2 / (4 * (s - 1))) * (1 + b * w ^ 2 + s * b * w * (1 - w))) ≤
      v / (1 + b * v ^ 2 + s * b * v * (1 - v)) := by
  have v0 : 0 ≤ v := w0.trans h
  have s0 : 0 ≤ s := by linarith
  have s1 : 0 < s - 1 := by linarith
  have a1 : 0 ≤ 1 - w := by linarith
  have a2 : 0 ≤ 1 - v := by linarith
  have dw : 0 < 1 + b * w ^ 2 + s * b * w * (1 - w) := by positivity
  have dv : 0 < 1 + b * v ^ 2 + s * b * v * (1 - v) := by positivity
  have top : 1 + b * v ^ 2 + s * b * v * (1 - v) ≤ 1 + b * s ^ 2 / (4 * (s - 1)) := by
    rw [add_assoc, add_le_add_iff_left, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hb (sq_nonneg (s - 2 * (s - 1) * v))]
  have d0 : 0 ≤ v - w := by linarith
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left d0 (mul_pos dv dw) (mul_le_mul_of_nonneg_right top dw.le))) ?_
  rw [div_add_div _ _ dw.ne' (mul_pos dv dw).ne', div_le_div_iff₀ (by positivity) dv]
  have : 0 ≤ (v - w) * ((s - 1) * b * v * w) * (1 + b * v ^ 2 + s * b * v * (1 - v)) * (1 + b * w ^ 2 + s * b * w * (1 - w)) := by positivity
  nlinarith
/-- **Lemma W2 (b)** of proofs/glaze-shaped.md, after the normal integrals. `z j` is the mean of coordinate `j` plus `k j / t'`, and `g j` its variance. -/
theorem prod_fall (h : L ∈ lines) (hv : ∀ j, omega L ≤ v j ∧ v j ≤ 1) (hk : ∑ j, k j ^ 2 = L.B ^ 2 / (1 + L.t) ^ 3)
    (hD : (L.reserve / 10 ^ 4 : ℝ) ^ 2 / (1 + L.t) ^ 3 ≤ ∑ j, v j * k j ^ 2) (hs : 2 ≤ s) (hσ : 1 ≤ σ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ σ * (1 - v j))
    (hz : ∀ j, k j ^ 2 ≤ (L.t / (1 + L.t) * z j) ^ 2) :
    ∏ j, exp (-(prec L s φ (v j) * z j ^ 2) / (2 * (1 + prec L s φ (v j) * g j))) ≤ exp (-(s * expo L (s * σ) φ)) := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  have t := (lineFacts h).t.1; have b0 := bee_nonneg L φ
  have s0 : 0 ≤ s := by linarith
  have s' : 2 ≤ s * σ := by nlinarith
  have T : 0 < (1 + L.t) ^ 3 := by positivity
  set b := bee L φ with hb
  set w := omega L
  set D := 1 + b * w ^ 2 + s * σ * b * w * (1 - w) with hD'
  set Q := (1 + b * (s * σ) ^ 2 / (4 * (s * σ - 1))) * D with hQ
  have a1 : 0 ≤ 1 - w := by linarith
  have w' : 0 ≤ w := by linarith
  have s1 : 0 < s * σ - 1 := by linarith
  have D0 : 0 < D := by positivity
  have Q0 : 0 < Q := by positivity
  have one (j) : s * φ ^ 2 / 2 * (k j ^ 2 * (w / D + (v j - w) / Q)) ≤ prec L s φ (v j) * z j ^ 2 / (2 * (1 + prec L s φ (v j) * g j)) := by
    obtain ⟨v0, v1⟩ := hv j
    obtain ⟨g0, g1⟩ := hg j
    have vp : 0 ≤ v j := by linarith
    have a2 : 0 ≤ 1 - v j := by linarith
    have p : 0 < 1 + b * v j ^ 2 := by positivity
    have e : prec L s φ (v j) * z j ^ 2 / (2 * (1 + prec L s φ (v j) * g j)) = s / 2 * (b * z j ^ 2) * (v j / (1 + b * v j ^ 2 + s * b * v j * g j)) := by
      have : 0 < 1 + b * v j ^ 2 + s * b * v j * g j := by positivity
      rw [prec, ← hb]; field_simp
    have z1 : φ ^ 2 * k j ^ 2 ≤ b * z j ^ 2 := by
      rw [hb, bee, mul_pow φ, mul_assoc, ← mul_pow _ (z j)]; exact mul_le_mul_of_nonneg_left (hz j) (sq_nonneg φ)
    have c := (chord b0 w' v0 v1 s').trans (div_le_div_of_nonneg_left vp (show 0 < 1 + b * v j ^ 2 + s * b * v j * g j by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left g1 (show 0 ≤ s * b * v j by positivity)]))
    have n : 0 ≤ w / D + (v j - w) / Q := by have := sub_nonneg.2 v0; positivity
    rw [e]
    calc _ = s / 2 * (φ ^ 2 * k j ^ 2) * (w / D + (v j - w) / Q) := by ring
      _ ≤ _ := by gcongr
  rw [← exp_sum, exp_le_exp]
  simp only [neg_div]
  rw [sum_neg_distrib, neg_le_neg_iff]
  refine le_trans ?_ (sum_le_sum fun j _ => one j)
  have m : max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / (1 + L.t) ^ 3 ≤ ∑ j, k j ^ 2 * (v j - w) := by
    rw [← max_div_div_right T.le, zero_div]
    refine max_le ?_ (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hv j).1))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hk, mul_comm (k _ ^ 2) (v _)]
    rw [sub_div, mul_div_assoc, mul_comm w]; linarith
  have e : ∑ j, s * φ ^ 2 / 2 * (k j ^ 2 * (w / D + (v j - w) / Q)) =
      s * φ ^ 2 / 2 * (L.B ^ 2 / (1 + L.t) ^ 3 * (w / D) + (∑ j, k j ^ 2 * (v j - w)) / Q) := by
    rw [← mul_sum, ← hk, sum_mul, sum_div, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  rw [e]
  calc s * expo L (s * σ) φ = s * φ ^ 2 / 2 * (L.B ^ 2 / (1 + L.t) ^ 3 * (w / D) + max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / (1 + L.t) ^ 3 / Q) := by
        show s * (φ ^ 2 / (2 * (1 + L.t) ^ 3) * (L.B ^ 2 * w / D + max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / Q)) = _
        generalize max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 = y
        generalize (1 + L.t) ^ 3 = T'
        ring
    _ ≤ _ := by gcongr
theorem prod_pre (h : L ∈ lines) (hv : ∀ j, omega L ≤ v j ∧ v j ≤ 1) :
    ∏ j, pre (bee L φ) (v j) ^ 2 * (√(1 + prec L 2 φ (v j) * (1 - v j)))⁻¹ ≤ front L φ ^ 2 := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  have b0 := bee_nonneg L φ
  have q : 0 < 1 + bee L φ * (2 * omega L - omega L ^ 2) := by
    have : 0 ≤ 2 * omega L - omega L ^ 2 := by nlinarith
    positivity
  have e : front L φ ^ 2 = ∏ _j : Fin 257, (√(1 + bee L φ * (2 * omega L - omega L ^ 2)))⁻¹ := by
    rw [front, ← pow_mul, mul_comm 257, pow_mul, inv_pow, sq_sqrt (sqrt_nonneg _), prod_const, card_univ, Fintype.card_fin]
  rw [e]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  obtain ⟨v0, v1⟩ := hv j
  have p : 0 < 1 + bee L φ * v j ^ 2 := by positivity
  rw [pre, inv_pow, sq_sqrt (sqrt_nonneg _), ← mul_inv, ← sqrt_mul p.le]
  refine inv_anti₀ (sqrt_pos.2 q) (sqrt_le_sqrt ?_)
  rw [prec, show (1 + bee L φ * v j ^ 2) * (1 + 2 * bee L φ * v j / (1 + bee L φ * v j ^ 2) * (1 - v j)) = 1 + bee L φ * (2 * v j - v j ^ 2) by field_simp; ring]
  have : 2 * omega L - omega L ^ 2 ≤ 2 * v j - v j ^ 2 := by nlinarith
  gcongr
theorem fall_anti {φ φ' τ v z : ℝ} (h0 : 0 ≤ φ') (h1 : φ' ≤ φ) (hv : 0 ≤ v) : fall φ ((φ * τ) ^ 2) v z ≤ fall φ' ((φ' * τ) ^ 2) v z := by
  rw [fall, fall, exp_le_exp, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (φ ^ 2 - φ' ^ 2) * (v * z ^ 2) := mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h0 h1 2)) (by positivity)
  nlinarith
theorem pre_mem {b v : ℝ} (hb : 0 ≤ b) : 0 ≤ pre b v ∧ pre b v ≤ 1 := root_mem (by positivity)

end Glaze.Game.Joined.Rip
