import Mathlib

/-! # Convexity bounds for the moment of one test -/
noncomputable section
namespace MoulinCores.Tests
open Real
open scoped ENNReal

/-- The second-order bound on a power near one. -/
theorem pow_near_one {α δ : ℝ} (a : 0 ≤ α) (d : -1 ≤ δ) (t : |α * δ| ≤ 1 / 1000) :
    (1 + δ) ^ α ≤ 1 + α * δ + 0.501 * (α * δ) ^ 2 := by
  have e1 : (1 + δ) ^ α ≤ exp (α * δ) := by
    rw [mul_comm, exp_mul]
    exact rpow_le_rpow (by linarith) (by linarith [add_one_le_exp δ]) a
  have e2 := Real.exp_bound (x := α * δ) (t.trans (by norm_num)) (n := 3) (by norm_num)
  set x := α * δ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at e2
  have e3 : |x| ^ 3 ≤ x ^ 2 / 1000 := by
    rw [pow_succ, sq_abs]; nlinarith [sq_nonneg x, abs_nonneg x]
  have := (abs_le.1 e2).2
  norm_num at this ⊢
  nlinarith [sq_nonneg x]

/-- `Ψ(y) = y^α - 1 - α (y - 1)` at a value between `(1 - ε) l - m` and `(1 + ε) l`, with all terms moved to the side where they add. -/
theorem between {α ε y l m : ℝ} (a : 1 ≤ α) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (y0 : 0 ≤ y) (l0 : 0 ≤ l) (m0 : 0 ≤ m)
    (up : y ≤ (1 + ε) * l) (dn : (1 - ε) * l ≤ y + m) :
    y ^ α + 2 * α * l + 1 ≤ ((1 + ε) ^ α + (1 - ε) ^ α) * l ^ α + α * y + α + α * m := by
  have psi (z : ℝ) (z0 : 0 ≤ z) : 1 + α * (z - 1) ≤ z ^ α := by
    simpa using one_add_mul_self_le_rpow_one_add (s := z - 1) (by linarith) a
  have hu : ((1 + ε) * l) ^ α = (1 + ε) ^ α * l ^ α := mul_rpow (by linarith) l0
  have hd : ((1 - ε) * l) ^ α = (1 - ε) ^ α * l ^ α := mul_rpow (by linarith) l0
  have u0 : 0 ≤ (1 + ε) * l := by positivity
  have d0 : 0 ≤ (1 - ε) * l := mul_nonneg (by linarith) l0
  have pu := psi _ u0
  have pd := psi _ d0
  rw [add_mul _ _ (l ^ α), ← hu, ← hd]
  by_cases h : (1 - ε) * l ≤ y
  · have cv : ConvexOn ℝ (Set.Ici 0) fun z : ℝ => z ^ α - α * z :=
      (convexOn_rpow a).sub ((concaveOn_id (convex_Ici 0)).smul (c := α) (by linarith))
    have := cv.le_on_segment d0 u0 (z := y) (by rw [segment_eq_Icc (h.trans up)]; exact ⟨h, up⟩)
    rcases le_max_iff.1 this with t | t <;> nlinarith
  · have := rpow_le_rpow y0 (not_le.1 h).le (show 0 ≤ α by linarith)
    nlinarith

/-- The same for masses: `a` is the true mass, `g` the ideal one, `t` the tilted one and `w` the lack. -/
theorem between_mass {α ε : ℝ} (a1 : 1 < α) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) {a t g w : ℝ≥0∞} (ha : a ≠ ⊤) (ht : t ≠ ⊤) (hg : g ≠ ⊤)
    (up : a ≤ .ofReal (1 + ε) * t) (dn : .ofReal (1 - ε) * t ≤ a + w) :
    a ^ α / g ^ (α - 1) + .ofReal (2 * α) * t + g ≤
      .ofReal ((1 + ε) ^ α + (1 - ε) ^ α) * (t ^ α / g ^ (α - 1)) + .ofReal α * a + .ofReal α * g + .ofReal α * w := by
  have a0 : 0 < α := by linarith
  have c0 : 0 < (1 + ε) ^ α + (1 - ε) ^ α := add_pos_of_pos_of_nonneg (by positivity) (rpow_nonneg (by linarith) _)
  rcases eq_or_ne w ⊤ with rfl | hw
  · rw [ENNReal.mul_top (by simpa using a0), add_top]; exact le_top
  rcases eq_or_ne g 0 with rfl | g0
  · rcases eq_or_ne t 0 with rfl | t0
    · obtain rfl : a = 0 := by simpa using up
      simp [ENNReal.zero_rpow_of_pos a0]
    · rw [ENNReal.zero_rpow_of_pos (show 0 < α - 1 by linarith), ENNReal.div_zero (a := t ^ α) (by simp [t0, ht]),
        ENNReal.mul_top (by simpa using c0)]
      simp
  lift a to NNReal using ha
  lift t to NNReal using ht
  lift g to NNReal using hg
  lift w to NNReal using hw
  have gp : (0 : ℝ) < g := by simpa [pos_iff_ne_zero] using g0
  have up' : (a : ℝ) ≤ (1 + ε) * t := by
    rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at up
  have dn' : (1 - ε) * t ≤ (a : ℝ) + w := by
    rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at dn
  have key := between (y := a / g) (l := t / g) (m := w / g) a1.le e0 e1 (by positivity) (by positivity) (by positivity)
    (by rw [← mul_div_assoc]; gcongr) (by rw [← mul_div_assoc, ← add_div]; gcongr)
  have q (x : NNReal) : (x : ℝ≥0∞) ^ α / (g : ℝ≥0∞) ^ (α - 1) = .ofReal (g * ((x : ℝ) / g) ^ α) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := g), ENNReal.ofReal_rpow_of_nonneg x.coe_nonneg a0.le,
      ENNReal.ofReal_rpow_of_pos gp, ← ENNReal.ofReal_div_of_pos (by positivity), div_rpow x.coe_nonneg gp.le, rpow_sub_one gp.ne']
    congr 1; field_simp
  rw [q, q]
  simp only [← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul c0.le, ← ENNReal.ofReal_mul a0.le, ← ENNReal.ofReal_mul a0.le,
    ← ENNReal.ofReal_mul a0.le]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left key gp.le
  have e (x : ℝ) : g * (x / g) = x := by field_simp
  nlinarith [e a, e t, e w]

end MoulinCores.Tests
