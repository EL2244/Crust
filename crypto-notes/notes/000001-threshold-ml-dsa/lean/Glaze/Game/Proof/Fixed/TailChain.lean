import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The inverse of a tail, checked by its differential equation

Let `G` be a tail with density `exp φ`, and let `P` stand for the inverse of `G` at `2^(-l)`. The ratio of the slopes of `G(P(l))` and `2^(-l)` has a small
logarithmic derivative, so it is nearly constant for `l` from 1 to 256. The whole mass fixes the constant. -/
noncomputable section
namespace Glaze.Game.Fixed.Tail
open Real Set

theorem near_of_slope {f f' : ℝ → ℝ} {a b C x y : ℝ} (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t ∧ |f' t| ≤ C) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : |f y - f x| ≤ C * |y - x| :=
  (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (h t ht).1.hasDerivWithinAt) (fun t ht => (h t ht).2) hx hy
theorem le_of_slope {f f' : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t ∧ 0 ≤ f' t) : f a ≤ f b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t ht => (h t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (h t (interior_subset ht)).1.deriv ▸ (h t (interior_subset ht)).2) (left_mem_Icc.2 ab) (right_mem_Icc.2 ab) ab
theorem le_last {u u' : ℕ → ℝ → ℝ} (h : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, HasDerivAt (u i) (u' i w) w ∧ 0 ≤ u' i w)
    (join : ∀ i < 7, u (i + 1) (-2) = u i 2) {i : ℕ} (hi : i < 8) {w : ℝ} (hw : w ∈ Icc (-2 : ℝ) 2) : u i w ≤ u 7 2 := by
  have up (i) (hi : i < 8) (w) (hw : w ∈ Icc (-2 : ℝ) 2) : u i w ≤ u i 2 := le_of_slope hw.2 fun t ht => h i hi t ⟨hw.1.trans ht.1, ht.2⟩
  refine (up i hi w hw).trans (Nat.decreasingInduction (motive := fun i _ => u i 2 ≤ u 7 2) (fun k hk ih => ?_) le_rfl (Nat.le_of_lt_succ hi))
  exact (join k hk ▸ up (k + 1) (by omega) (-2) (by norm_num)).trans ih

/-- `2^(-l)` at the place `w` of row `i`, where `l = 2^i (6 + w)/4`. -/
def chance (i : ℕ) (w : ℝ) : ℝ := exp (-(2 ^ i / 4 * log 2 * (6 + w)))
theorem chance_join (i : ℕ) : chance (i + 1) (-2) = chance i 2 := by unfold chance; congr 1; ring
theorem chance_first : chance 0 (-2) = 1 / 2 := by
  rw [chance, show -(2 ^ 0 / 4 * log 2 * (6 + -2)) = -log 2 by ring, exp_neg, exp_log two_pos, one_div]
theorem chance_last : chance 7 2 = 2⁻¹ ^ 256 := by
  rw [chance, show -(2 ^ 7 / 4 * log 2 * (6 + 2)) = (256 : ℕ) * -log 2 by push_cast; ring, exp_nat_mul, exp_neg, exp_log two_pos]
theorem chance_der (i : ℕ) (w : ℝ) : HasDerivAt (chance i) (-(2 ^ i / 4 * log 2) * chance i w) w :=
  ((((hasDerivAt_id w).const_add 6).const_mul (2 ^ i / 4 * log 2)).neg.exp).congr_deriv (by simp [chance, mul_comm])

structure Chain (G φ ψ : ℝ → ℝ) (lo hi : ℝ) (P P' P'' : ℕ → ℝ → ℝ) : Prop where
  anti : Antitone G
  tail : ∀ x ∈ Icc (lo - 1) (hi + 1), HasDerivAt G (-exp (φ x)) x ∧ HasDerivAt φ (ψ x) x ∧ |ψ x| ≤ 128
  der : ∀ i w, HasDerivAt (P i) (P' i w) w ∧ HasDerivAt (P' i) (P'' i w) w
  row : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, P i w ∈ Icc lo hi ∧ 0 < P' i w ∧ P' i w ≤ 2 ^ i / 4 ∧
    |ψ (P i w) * P' i w + P'' i w / P' i w + 2 ^ i / 4 * log 2| ≤ 2⁻¹ ^ 95
  join : ∀ i < 7, P (i + 1) (-2) = P i 2 ∧ P' (i + 1) (-2) = 2 * P' i 2
  last : 0 ≤ G (P 7 2) ∧ G (P 7 2) ≤ 2⁻¹ ^ 190

/-- The ratio of the slopes of `G(P(l))` and `2^(-l)`. -/
def ratio (φ : ℝ → ℝ) (P P' : ℕ → ℝ → ℝ) (i : ℕ) (w : ℝ) : ℝ := exp (φ (P i w)) * P' i w / (2 ^ i / 4 * log 2 * chance i w)

namespace Chain
variable {G φ ψ : ℝ → ℝ} {lo hi : ℝ} {P P' P'' : ℕ → ℝ → ℝ} (h : Chain G φ ψ lo hi P P' P'') {i : ℕ} {w : ℝ}
include h

theorem tail_at (hi' : i < 8) (hw : w ∈ Icc (-2 : ℝ) 2) {x : ℝ} (hx : |x - P i w| ≤ 1) :
    HasDerivAt G (-exp (φ x)) x ∧ HasDerivAt φ (ψ x) x ∧ |ψ x| ≤ 128 := by
  obtain ⟨⟨a, b⟩, -⟩ := h.row i hi' w hw
  exact h.tail x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩

theorem ratio_pos (hi' : i < 8) (hw : w ∈ Icc (-2 : ℝ) 2) : 0 < ratio φ P P' i w := by
  have := (h.row i hi' w hw).2.1
  have := log_pos one_lt_two
  unfold ratio chance; positivity

theorem log_ratio (hi' : i < 8) (hw : w ∈ Icc (-2 : ℝ) 2) :
    |log (ratio φ P P' i w) - log (ratio φ P P' 0 (-2))| ≤ (i + 1) * 2⁻¹ ^ 93 := by
  have l := log_pos one_lt_two
  have left : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have row (i) (hi : i < 8) (w) (hw : w ∈ Icc (-2 : ℝ) 2) : |log (ratio φ P P' i w) - log (ratio φ P P' i (-2))| ≤ 2⁻¹ ^ 93 := by
    have e (w) (hw : w ∈ Icc (-2 : ℝ) 2) : log (ratio φ P P' i w) =
        φ (P i w) + log (P' i w) + 2 ^ i / 4 * log 2 * w + (2 ^ i / 4 * log 2 * 6 - log (2 ^ i / 4 * log 2)) := by
      have := (h.row i hi w hw).2.1
      rw [ratio, chance, log_div (by positivity) (by positivity), log_mul (by positivity) this.ne', log_exp,
        log_mul (by positivity) (by positivity), log_exp]
      ring
    rw [e w hw, e _ left, add_sub_add_right_eq_sub]
    refine (near_of_slope (f := fun w => φ (P i w) + log (P' i w) + 2 ^ i / 4 * log 2 * w) (fun t ht => ⟨?_, (h.row i hi t ht).2.2.2⟩)
      left hw).trans ?_
    · exact (((h.tail_at hi ht (by simp)).2.1.comp t (h.der i t).1).add ((h.der i t).2.log (h.row i hi t ht).2.1.ne')).add
        (hasDerivAt_const_mul _)
    · rw [abs_of_nonneg (by linarith [hw.1])]; linarith [hw.2]
  induction i generalizing w with
  | zero => simpa using row 0 hi' w hw
  | succ i ih =>
    have e : ratio φ P P' (i + 1) (-2) = ratio φ P P' i 2 := by
      rw [ratio, ratio, (h.join i (by omega)).1, (h.join i (by omega)).2, chance_join, pow_succ]
      field_simp
    have a := row _ hi' w hw
    rw [e] at a
    refine (abs_sub_le _ _ _).trans ((add_le_add a (ih (by omega) (by norm_num))).trans_eq ?_)
    push_cast; ring

theorem ratio_mem (hi' : i < 8) (hw : w ∈ Icc (-2 : ℝ) 2) : ratio φ P P' 0 (-2) * (1 - 2⁻¹ ^ 90) ≤ ratio φ P P' i w ∧
    ratio φ P P' i w * (1 - 2⁻¹ ^ 90) ≤ ratio φ P P' 0 (-2) := by
  have a := h.ratio_pos hi' hw
  have b := h.ratio_pos (i := 0) (w := -2) (by norm_num) (by norm_num)
  have c : (i : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hi'
  have d := abs_le.1 (h.log_ratio hi' hw)
  have key {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) (l : log x - log y ≤ 2⁻¹ ^ 90) : x * (1 - 2⁻¹ ^ 90) ≤ y := by
    have := log_le_sub_one_of_pos (div_pos y0 x0)
    rw [log_div y0.ne' x0.ne'] at this
    rw [mul_comm, ← le_div_iff₀ x0]; linarith
  exact ⟨key b a (by linarith [d.1]), key a b (by linarith [d.2])⟩

theorem tail_mem (hi' : i < 8) (hw : w ∈ Icc (-2 : ℝ) 2) : let K := ratio φ P P' 0 (-2)
    (1 - 2⁻¹ ^ 90) * (K * chance i w) - (1 - 2⁻¹ ^ 90) * K * 2⁻¹ ^ 256 ≤ G (P i w) ∧
    G (P i w) ≤ (1 + 2⁻¹ ^ 89) * (K * chance i w) + 2⁻¹ ^ 190 := by
  intro K
  have l := log_pos one_lt_two
  have K0 : 0 < K := h.ratio_pos (by norm_num) (by norm_num)
  have key (σ k : ℝ) (hk : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, 0 ≤ σ * (k - ratio φ P P' i w)) :
      σ * (G (P i w) - k * chance i w) ≤ σ * (G (P 7 2) - k * chance 7 2) :=
    le_last (u := fun i w => σ * (G (P i w) - k * chance i w))
      (u' := fun i w => σ * (k - ratio φ P P' i w) * (2 ^ i / 4 * log 2 * chance i w)) (fun i hi w hw => by
        have : 0 < chance i w := exp_pos _
        refine ⟨((((h.tail_at hi hw (by simp)).1.comp w (h.der i w).1).sub ((chance_der i w).const_mul k)).const_mul σ).congr_deriv ?_,
          mul_nonneg (hk i hi w hw) (by positivity)⟩
        rw [ratio]; field_simp; ring) (fun i hi => by rw [(h.join i hi).1, chance_join]) hi' hw
  have a := key (-1) (K * (1 - 2⁻¹ ^ 90)) fun i hi w hw => by linarith [(h.ratio_mem hi hw).1]
  have b := key 1 (K * (1 + 2⁻¹ ^ 89)) fun i hi w hw => by linarith [(h.ratio_mem hi hw).2]
  rw [chance_last] at a b
  constructor <;> linarith [h.last.1, h.last.2]

theorem near (cal : |ratio φ P P' 0 (-2) - 1| ≤ 2⁻¹ ^ 88) (hi' : i < 8) (hw : w ∈ Icc (-2 : ℝ) 2) (q0 : 2⁻¹ ^ 96 ≤ chance i w) {z : ℝ}
    (hz : |G z - chance i w| ≤ 2⁻¹ ^ 190) : |P i w - z| ≤ 2⁻¹ ^ 86 := by
  obtain ⟨a, b⟩ := h.tail_mem hi' hw
  obtain ⟨c, d⟩ := abs_le.1 cal
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨-, p0, p1, -⟩ := h.row i hi' w hw
  have r := (h.ratio_mem hi' hw).1
  have q : 0 < chance i w := exp_pos _
  have l := log_two_gt_d9
  have c := mul_le_mul_of_nonneg_right c q.le
  have d' := mul_le_mul_of_nonneg_right d q.le
  have dense : 0.69 * chance i w ≤ exp (φ (P i w)) := by
    have r : 0.999 ≤ ratio φ P P' i w := by linarith [(abs_le.1 cal).1]
    rw [ratio, le_div_iff₀ (by positivity)] at r
    refine le_of_mul_le_mul_right (le_trans ?_ (r.trans (mul_le_mul_of_nonneg_left p1 (exp_pos _).le))) (show 0 < (2 : ℝ) ^ i / 4 by positivity)
    have := mul_le_mul_of_nonneg_right l.le (show 0 ≤ 2 ^ i / 4 * chance i w by positivity)
    have : 0 ≤ 2 ^ i / 4 * chance i w := by positivity
    linarith
  have step {x y : ℝ} (xy : x ≤ y) (hx : P i w - 2⁻¹ ^ 86 ≤ x) (hy : y ≤ P i w + 2⁻¹ ^ 86) :
      -G x - 0.68 * chance i w * x ≤ -G y - 0.68 * chance i w * y :=
    le_of_slope (f := fun x => -G x - 0.68 * chance i w * x) (f' := fun x => exp (φ x) - 0.68 * chance i w) xy fun t ht => by
      have m : |t - P i w| ≤ 2⁻¹ ^ 86 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨((h.tail_at hi' hw (m.trans (by norm_num))).1.neg.sub (hasDerivAt_const_mul _)).congr_deriv (by rw [neg_neg]), ?_⟩
      have s := near_of_slope (a := P i w - 1) (b := P i w + 1) (x := P i w) (y := t) (fun t ht =>
        (h.tail_at hi' hw (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2) (by simp) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have e := mul_le_mul_of_nonneg_left (show 0.999 ≤ exp (φ t - φ (P i w)) by
        linarith [add_one_le_exp (φ t - φ (P i w)), (abs_le.1 s).1]) (exp_pos (φ (P i w))).le
      rw [← exp_add, add_sub_cancel] at e
      linarith
  have s1 := step (x := P i w - 2⁻¹ ^ 86) (y := P i w) (by linarith) le_rfl (by linarith)
  have s2 := step (x := P i w) (y := P i w + 2⁻¹ ^ 86) (by linarith) (by linarith) le_rfl
  rw [abs_le]
  constructor <;> refine not_lt.1 fun c => ?_
  · linarith [h.anti (show P i w + 2⁻¹ ^ 86 ≤ z by linarith)]
  · linarith [h.anti (show z ≤ P i w - 2⁻¹ ^ 86 by linarith)]
end Chain

/-- Two chains with the same ratio, whose tails at `l = 1` add to one. -/
theorem ratio_near {G φ ψ G₁ φ₁ ψ₁ : ℝ → ℝ} {lo hi lo₁ hi₁ : ℝ} {P P' P'' Q Q' Q'' : ℕ → ℝ → ℝ} (h : Chain G φ ψ lo hi P P' P'')
    (h₁ : Chain G₁ φ₁ ψ₁ lo₁ hi₁ Q Q' Q'') (e : ratio φ₁ Q Q' 0 (-2) = ratio φ P P' 0 (-2)) (one : G (P 0 (-2)) + G₁ (Q 0 (-2)) = 1) :
    |ratio φ P P' 0 (-2) - 1| ≤ 2⁻¹ ^ 88 := by
  obtain ⟨a, b⟩ := h.tail_mem (i := 0) (w := -2) (by norm_num) (by norm_num)
  obtain ⟨c, d⟩ := h₁.tail_mem (i := 0) (w := -2) (by norm_num) (by norm_num)
  rw [e] at c d
  rw [chance_first] at a b c d
  rw [abs_le]
  constructor <;> linarith

end Glaze.Game.Fixed.Tail
