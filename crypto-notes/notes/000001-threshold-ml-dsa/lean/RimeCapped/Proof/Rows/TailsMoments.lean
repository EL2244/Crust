import RimeCapped.Proof.Rows.Plan
/-! # The moments of a shifted normal tail, and their continued fraction -/
noncomputable section
namespace RimeCapped.Rows
open Real MeasureTheory Set Filter Topology Num

/-- The weight exp(-x u - u²/2), which is the normal density at x + u over that at x. -/
def weight (x u : ℝ) : ℝ := exp (-x * u - u ^ 2 / 2)
/-- The moment J_k(x). -/
def moment (k : ℕ) (x : ℝ) : ℝ := ∫ u in Ioi 0, u ^ k * weight x u
variable {x : ℝ}

theorem weight_pos (x u : ℝ) : 0 < weight x u := exp_pos _
theorem integrable_moment (hx : 0 ≤ x) (k : ℕ) : IntegrableOn (fun u => u ^ k * weight x u) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := k) (by norm_num) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  refine Integrable.mono' h (by unfold weight; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [rpow_natCast, norm_of_nonneg (by have := weight_pos x u; positivity)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
theorem moment_nonneg (k : ℕ) (x : ℝ) : 0 ≤ moment k x :=
  setIntegral_nonneg measurableSet_Ioi fun u hu => by have : 0 < u := hu; have := weight_pos x u; positivity
theorem hasDerivAt_weight (x u : ℝ) : HasDerivAt (weight x) (weight x u * (-x - u)) u := by
  have h : HasDerivAt (fun u : ℝ => -x * u - u ^ 2 / 2) (-x - u) u :=
    (((hasDerivAt_id u).const_mul (-x)).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by simp)
  exact h.exp

/-- Integration by parts. -/
theorem parts (hx : 0 ≤ x) (k : ℕ) : k * moment (k - 1) x + 0 ^ k = x * moment k x + moment (k + 1) x := by
  have i0 := (integrable_moment hx (k - 1)).const_mul (k : ℝ)
  have i1 := (integrable_moment hx k).const_mul x
  have i2 := integrable_moment hx (k + 1)
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u ^ k * weight x u)
      (k * (u ^ (k - 1) * weight x u) - x * (u ^ k * weight x u) - u ^ (k + 1) * weight x u) u := fun u =>
    ((hasDerivAt_pow k u).mul (hasDerivAt_weight x u)).congr_deriv (by ring)
  have hi : IntegrableOn (fun u => k * (u ^ (k - 1) * weight x u) - x * (u ^ k * weight x u) - u ^ (k + 1) * weight x u) (Ioi 0) :=
    (i0.sub i1).sub i2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ => hd u) hi (integrable_moment hx k))
  have i3 : IntegrableOn (fun u => k * (u ^ (k - 1) * weight x u) - x * (u ^ k * weight x u)) (Ioi 0) := i0.sub i1
  rw [integral_sub i3 i2, integral_sub i0 i1, integral_const_mul, integral_const_mul] at h
  have w : weight x 0 = 1 := by simp [weight]
  rw [w] at h
  unfold moment
  linarith
theorem parts_zero (hx : 0 ≤ x) : 1 = x * moment 0 x + moment 1 x := by simpa using parts hx 0
theorem parts_succ (hx : 0 ≤ x) (k : ℕ) : (k + 1) * moment k x = x * moment (k + 1) x + moment (k + 2) x := by
  simpa using parts hx (k + 1)

/-- The ratio J_(k+1)/J_k lies above t if s = 1, and below t if s = -1. -/
def Side (x s : ℝ) (k : ℕ) (t : ℝ) : Prop := 0 ≤ s * (moment (k + 1) x - t * moment k x)
theorem Side.step {s t : ℝ} {k : ℕ} (hx : 0 < x) (ht : 0 ≤ t) (h : Side x s (k + 1) t) : Side x (-s) k ((k + 1) / (x + t)) := by
  have p := parts_succ hx.le k
  have e : -s * (moment (k + 1) x - (k + 1) / (x + t) * moment k x) = s * (moment (k + 2) x - t * moment (k + 1) x) / (x + t) := by
    have : x + t ≠ 0 := by positivity
    field_simp
    linear_combination s * p
  unfold Side
  rw [e]
  exact div_nonneg h (by positivity)
theorem side_inward {x : ℚ} (hx : 0 < x) : ∀ (n : ℕ) (s : ℝ) (t : ℚ), 0 ≤ t → Side x s n t →
    0 ≤ inward x n t ∧ Side x ((-1) ^ n * s) 0 (inward x n t)
  | 0, s, t, ht, h => ⟨ht, by simpa [inward] using h⟩
  | n + 1, s, t, ht, h => by
    rw [inward, fix_eq, pow_succ, mul_assoc, neg_one_mul]
    refine side_inward hx n _ _ (by positivity) ?_
    have := h.step (by exact_mod_cast hx) (by exact_mod_cast ht)
    push_cast
    exact this
theorem side_start (x : ℝ) (n : ℕ) : Side x 1 n ((0 : ℚ) : ℝ) := by simpa [Side] using moment_nonneg (n + 1) x

/-- An even number of steps bounds J₀ above. -/
theorem moment_zero_le {x : ℚ} (hx : 0 < x) : moment 0 x ≤ 1 / (x + inward x 10 0) := by
  obtain ⟨t0, h⟩ := side_inward hx 10 1 0 le_rfl (side_start _ _)
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have t0' : (0 : ℝ) ≤ inward x 10 0 := by exact_mod_cast t0
  have p := parts_zero hx'.le
  unfold Side at h
  rw [le_div_iff₀ (by positivity)]
  norm_num at h
  linarith
/-- An odd number of steps bounds J₀ below and J₁ above. -/
theorem moment_one_le {x : ℚ} (hx : 0 < x) : let t : ℝ := inward x 41 0
    0 ≤ t ∧ 1 / (x + t) ≤ moment 0 x ∧ moment 1 x ≤ t / (x + t) := by
  intro t
  obtain ⟨t0, h⟩ := side_inward hx 41 1 0 le_rfl (side_start _ _)
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have p := parts_zero hx'.le
  unfold Side at h
  norm_num at h
  have a : 1 / (x + t) ≤ moment 0 x := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨t0', a, ?_⟩
  have e : t / (x + t) = 1 - x * (1 / (x + t)) := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left a hx'.le]
theorem moment_zero_le_inv (hx : 0 < x) : moment 0 x ≤ 1 / x := by
  have := parts_zero hx.le; have := moment_nonneg 1 x
  rw [le_div_iff₀ hx]; linarith
end RimeCapped.Rows
