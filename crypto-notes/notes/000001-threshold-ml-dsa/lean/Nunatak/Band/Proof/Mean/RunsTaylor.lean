import Mathlib
/-! # Taylor bounds for the sine and the cosine, and the sine over its argument

Each rung of the ladder follows from the one before by comparing derivatives on the half line from 0: the sine and the
cosine lie alternately above and below their Taylor polynomials, up to degree 9. The ratio sin x / x falls on (0, π],
since the sine is concave there and vanishes at 0. -/
namespace Nunatak.Band.Mean
open Real

/-- Two functions that agree in order at 0 keep that order on the half line from 0 when their derivatives do. -/
theorem le_of_hasDerivAt_le {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f 0 ≤ g 0) (h : ∀ x, 0 ≤ x → f' x ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : f x ≤ g x := by
  have hk (y : ℝ) : HasDerivAt (fun y => g y - f y) (g' y - f' y) y := (hg y).fun_sub (hf y)
  have mono : MonotoneOn (fun y => g y - f y) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun y _ => (hk y).continuousAt.continuousWithinAt)
      (fun y _ => (hk y).hasDerivWithinAt) fun y hy => by
        rw [interior_Ici] at hy
        exact sub_nonneg.2 (h y (le_of_lt hy))
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only at this
  linarith

theorem cos_le_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  refine le_of_hasDerivAt_le (f := cos) (g := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24) (f' := fun x => -sin x)
    (g' := fun x => -x + x ^ 3 / 6) (fun x => hasDerivAt_cos x) (fun x => ?_) (by simp) (fun y hy => ?_) hx
  · have := ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add ((hasDerivAt_pow 4 x).div_const 24)
    exact this.congr_deriv (by norm_num; ring)
  · linarith [sin_ge_sub_cube hy]

theorem sin_le_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  refine le_of_hasDerivAt_le (f := sin) (g := fun x => x - x ^ 3 / 6 + x ^ 5 / 120) (f' := cos)
    (g' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24) (fun x => hasDerivAt_sin x) (fun x => ?_) (by simp)
    (fun y hy => cos_le_four hy) hx
  have := ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add ((hasDerivAt_pow 5 x).div_const 120)
  exact this.congr_deriv (by norm_num; ring)

theorem six_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  refine le_of_hasDerivAt_le (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) (g := cos)
    (f' := fun x => -x + x ^ 3 / 6 - x ^ 5 / 120) (g' := fun x => -sin x) (fun x => ?_) (fun x => hasDerivAt_cos x)
    (by simp) (fun y hy => ?_) hx
  · have := (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).fun_sub ((hasDerivAt_pow 6 x).div_const 720)
    exact this.congr_deriv (by norm_num; ring)
  · linarith [sin_le_five hy]

theorem seven_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  refine le_of_hasDerivAt_le (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) (g := sin)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) (g' := cos) (fun x => ?_) (fun x => hasDerivAt_sin x)
    (by simp) (fun y hy => six_le_cos hy) hx
  have := (((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).fun_sub ((hasDerivAt_pow 7 x).div_const 5040)
  exact this.congr_deriv (by norm_num; ring)

theorem cos_le_eight {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  refine le_of_hasDerivAt_le (f := cos) (g := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)
    (f' := fun x => -sin x) (g' := fun x => -x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040) (fun x => hasDerivAt_cos x)
    (fun x => ?_) (by simp) (fun y hy => ?_) hx
  · have := ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).fun_sub ((hasDerivAt_pow 6 x).div_const 720)).add
      ((hasDerivAt_pow 8 x).div_const 40320)
    exact this.congr_deriv (by norm_num; ring)
  · linarith [seven_le_sin hy]

theorem sin_le_nine {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  refine le_of_hasDerivAt_le (f := sin) (g := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)
    (f' := cos) (g' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) (fun x => hasDerivAt_sin x)
    (fun x => ?_) (by simp) (fun y hy => cos_le_eight hy) hx
  have := ((((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).fun_sub ((hasDerivAt_pow 7 x).div_const 5040)).add
    ((hasDerivAt_pow 9 x).div_const 362880)
  exact this.congr_deriv (by norm_num; ring)

/-- The sine over its argument falls on (0, π]: the chord of a concave function from 0 flattens. -/
theorem sin_div_anti {a b : ℝ} (a0 : 0 < a) (ab : a ≤ b) (bπ : b ≤ π) : sin b / b ≤ sin a / a := by
  have b0 : 0 < b := a0.trans_le ab
  have c := strictConcaveOn_sin_Icc.concaveOn.2 (show b ∈ Set.Icc 0 π from ⟨b0.le, bπ⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩) (div_nonneg a0.le b0.le)
    (show 0 ≤ 1 - a / b by rw [sub_nonneg, div_le_one b0]; exact ab) (show a / b + (1 - a / b) = 1 by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at c
  rw [div_mul_cancel₀ a b0.ne'] at c
  rw [div_le_div_iff₀ b0 a0]
  have := mul_le_mul_of_nonneg_right c b0.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ b0.ne'] at this
  linarith

end Nunatak.Band.Mean
