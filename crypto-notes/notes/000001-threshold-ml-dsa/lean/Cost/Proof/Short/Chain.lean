import Cost.Proof.Short.Tables
/-! # Rounding a centre step by step

A draw of width `b` around `v`, then a draw of width `a` around `λ` times the first, is near a draw of width
`√(a² + λ² b²)` around `λ v`, if the widths are wide enough for the lattice. So a centre on the grid of `16^-64` is
rounded by 63 draws of width 3.2 on the grid of sixteenths, with tables for the 16 residues. -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Gauss Finset Real
open scoped ENNReal

theorem mix_exponent {a b c w l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc2 : c ^ 2 = a ^ 2 + l ^ 2 * b ^ 2) (hw : w * c = a * b)
    (v z y : ℝ) : (y - v) ^ 2 / b ^ 2 + (z - l * y) ^ 2 / a ^ 2 =
      (z - l * v) ^ 2 / c ^ 2 + (y - w ^ 2 * (v / b ^ 2 + l * z / a ^ 2)) ^ 2 / w ^ 2 := by
  have hc : 0 < c ^ 2 := by rw [hc2]; positivity
  have c0 : c ≠ 0 := fun h => by rw [h] at hc; simp at hc
  have hw' : w = a * b / c := by rw [← hw]; field_simp
  subst hw'
  rw [div_pow, hc2] at *
  field_simp
  ring
theorem mix_apply {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (v : ℝ) (z : ℤ) :
    ((gauss b v).bind fun y => gauss a (l * y)) z =
      ∑' y : ℤ, ENNReal.ofReal (rho b (y - v) / theta b v) * ENNReal.ofReal (rho a (z - l * y) / theta a (l * y)) := by
  rw [PMF.bind_apply]
  exact tsum_congr fun y => by rw [gauss_apply hb.ne', gauss_apply ha.ne']
theorem mix_sum {a b c w l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc2 : c ^ 2 = a ^ 2 + l ^ 2 * b ^ 2) (hw : w * c = a * b)
    (w0 : 0 < w) (v : ℝ) (z : ℤ) : ∑' y : ℤ, ENNReal.ofReal (rho b (y - v) * rho a (z - l * y)) =
      ENNReal.ofReal (rho c (z - l * v) * theta w (w ^ 2 * (v / b ^ 2 + l * z / a ^ 2))) := by
  have e : ∀ y : ℤ, rho b (y - v) * rho a (z - l * y) = rho c (z - l * v) * rho w (y - w ^ 2 * (v / b ^ 2 + l * z / a ^ 2)) :=
    fun y => by
      simp only [rho, ← Real.exp_add]
      congr 1
      have := mix_exponent ha hb hc2 hw v z y
      have b0 : b ^ 2 ≠ 0 := by positivity
      have a0 : a ^ 2 ≠ 0 := by positivity
      have w0' : w ^ 2 ≠ 0 := by positivity
      have c0 : c ^ 2 ≠ 0 := by rw [hc2]; positivity
      field_simp at this ⊢
      linarith
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (rho_pos _ _).le (rho_pos _ _).le)
    ((summable_rho w0 _).mul_left _), tsum_mul_left]; rfl
theorem mix_band {a b c w l α : ℝ} (ha : 0 < a) (hb : 0 < b) (hc2 : c ^ 2 = a ^ 2 + l ^ 2 * b ^ 2) (hw : w * c = a * b)
    (hα : 1 ≤ α) (h1 : α ≤ a) (w0 : 0 < w) (v : ℝ) (z : ℤ) :
    let M := rho c (z - l * v) * theta w (w ^ 2 * (v / b ^ 2 + l * z / a ^ 2)) / theta b v
    ENNReal.ofReal (M / (a * √(2 * Real.pi) * (1 + delta α))) ≤ ((gauss b v).bind fun y => gauss a (l * y)) z ∧
      ((gauss b v).bind fun y => gauss a (l * y)) z ≤ ENNReal.ofReal (M / (a * √(2 * Real.pi) * (1 - delta α))) := by
  intro M
  have α0 : 0 < α := by linarith
  have d1 := delta_lt_one hα; have d0 := delta_nonneg α
  have tbp := theta_pos hb v
  have A0 : 0 < a * √(2 * Real.pi) * (1 - delta α) := by have : 0 < 1 - delta α := (by linarith); positivity
  have A1 : 0 < a * √(2 * Real.pi) * (1 + delta α) := by positivity
  have ta := fun u => theta_mem α0 h1 u
  have sum := mix_sum ha hb hc2 hw w0 v z
  have M' : ∀ K : ℝ, 0 < K → ENNReal.ofReal (M / K) = ∑' y : ℤ, ENNReal.ofReal (rho b (y - v) * rho a (z - l * y) / (theta b v * K)) :=
    fun K hK => by
      have : ∀ y : ℤ, ENNReal.ofReal (rho b (y - v) * rho a (z - l * y) / (theta b v * K)) =
          ENNReal.ofReal (rho b (y - v) * rho a (z - l * y)) * ENNReal.ofReal (theta b v * K)⁻¹ := fun y => by
        rw [← ENNReal.ofReal_mul (mul_nonneg (rho_pos _ _).le (rho_pos _ _).le), div_eq_mul_inv]
      simp only [this, ENNReal.tsum_mul_right, sum]
      rw [← ENNReal.ofReal_mul (mul_nonneg (rho_pos _ _).le (theta_pos w0 _).le)]
      congr 1; unfold M; field_simp
  rw [mix_apply ha hb, M' _ A1, M' _ A0]
  constructor
  · refine ENNReal.tsum_le_tsum fun y => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le tbp.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (rho_pos _ _).le (rho_pos _ _).le) (mul_pos tbp (theta_pos ha _))
      (mul_le_mul_of_nonneg_left (ta _).2 tbp.le)
  · refine ENNReal.tsum_le_tsum fun y => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le tbp.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (rho_pos _ _).le (rho_pos _ _).le) (mul_pos tbp A0)
      (mul_le_mul_of_nonneg_left (ta _).1 tbp.le)
theorem ratio_le_of {ρ θw θb θc K r : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < θb) (hc : 0 < θc) (hK : 0 < K)
    (h : θw * θc ≤ r * (θb * K)) : ρ * θw / θb / K ≤ r * (ρ / θc) := by
  rw [div_div, div_le_iff₀ (mul_pos hb hK), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left h hρ]
theorem ratio_ge_of {ρ θw θb θc K r : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < θb) (hc : 0 < θc) (hK : 0 < K)
    (h : θb * K ≤ r * (θw * θc)) : ρ / θc ≤ r * (ρ * θw / θb / K) := by
  rw [div_div, mul_div_assoc', le_div_iff₀ (mul_pos hb hK), div_mul_eq_mul_div, div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left h hρ]
/-- **Mixing.** -/
theorem mix_ratio {a b c w l α : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 + l ^ 2 * b ^ 2)
    (hw : w * c = a * b) (hα : 1 ≤ α) (h1 : α ≤ a) (h2 : α ≤ b) (h3 : α ≤ c) (h4 : α ≤ w) (v : ℝ) :
    let r := ENNReal.ofReal (((1 + delta α) / (1 - delta α)) ^ 2)
    RatioLe r ((gauss b v).bind fun y => gauss a (l * y)) (gauss c (l * v)) ∧
      RatioLe r (gauss c (l * v)) ((gauss b v).bind fun y => gauss a (l * y)) := by
  intro r
  have α0 : 0 < α := by linarith
  have d1 := delta_lt_one hα; have d0 := delta_nonneg α
  have q : 0 < 1 - delta α := by linarith
  have w0 : 0 < w := by nlinarith
  set S := √(2 * Real.pi)
  have S0 : 0 < S := by positivity
  have tb := theta_mem α0 h2 v
  have tc := theta_mem α0 h3 (l * v)
  have tbp := theta_pos hb v
  have tcp := theta_pos hc (l * v)
  have e3 : w * S * (1 + delta α) * (c * S * (1 + delta α)) =
      ((1 + delta α) / (1 - delta α)) ^ 2 * (b * S * (1 - delta α) * (a * S * (1 - delta α))) := by
    rw [div_pow, show w * S * (1 + delta α) * (c * S * (1 + delta α)) = (w * c) * (S ^ 2 * (1 + delta α) ^ 2) by ring, hw]
    field_simp
  have e4 : b * S * (1 + delta α) * (a * S * (1 + delta α)) =
      ((1 + delta α) / (1 - delta α)) ^ 2 * (w * S * (1 - delta α) * (c * S * (1 - delta α))) := by
    rw [div_pow, show w * S * (1 - delta α) * (c * S * (1 - delta α)) = (w * c) * (S ^ 2 * (1 - delta α) ^ 2) by ring, hw]
    field_simp
  constructor
  · intro z
    obtain ⟨-, hi⟩ := mix_band ha hb hc2 hw hα h1 w0 v z
    refine hi.trans ?_
    have tw := theta_mem α0 h4 (w ^ 2 * (v / b ^ 2 + l * z / a ^ 2))
    rw [gauss_apply hc.ne', ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (ratio_le_of (rho_pos _ _).le tbp tcp (by positivity) ?_)
    calc _ ≤ (w * S * (1 + delta α)) * (c * S * (1 + delta α)) := mul_le_mul tw.2 tc.2 tcp.le (by positivity)
      _ = _ := e3
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tb.1 (by positivity)) (by positivity)
  · intro z
    obtain ⟨lo, -⟩ := mix_band ha hb hc2 hw hα h1 w0 v z
    refine le_trans ?_ (mul_le_mul' le_rfl lo)
    have tw := theta_mem α0 h4 (w ^ 2 * (v / b ^ 2 + l * z / a ^ 2))
    have twp := theta_pos w0 (w ^ 2 * (v / b ^ 2 + l * z / a ^ 2))
    rw [gauss_apply hc.ne', ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (ratio_ge_of (rho_pos _ _).le tbp tcp (by positivity) ?_)
    calc _ ≤ (b * S * (1 + delta α)) * (a * S * (1 + delta α)) := mul_le_mul_of_nonneg_right tb.2 (by positivity)
      _ = _ := e4
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul tw.1 tc.1 (by positivity) twp.le) (by positivity)

/-! ## The chain -/
theorem frac_split (x : ℤ) : ((x % 16 : ℤ) : ℝ) / 16 + ((x / 16 : ℤ) : ℝ) = (x : ℝ) / 16 := by
  have : x % 16 + 16 * (x / 16) = x := by omega
  have e : ((x % 16 : ℤ) : ℝ) + 16 * ((x / 16 : ℤ) : ℝ) = x := by exact_mod_cast this
  linarith
theorem frac_abs (x : ℤ) : |((x % 16 : ℤ) : ℝ) / 16| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ ((x % 16 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg x (by norm_num)
  have h1 : ((x % 16 : ℤ) : ℝ) < 16 := by exact_mod_cast Int.emod_lt_of_pos x (by norm_num)
  rw [abs_le]; constructor <;> linarith [show ((x % 16 : ℤ) : ℝ) / 16 < 1 by rw [div_lt_one (by norm_num)]; exact h1,
    show (0 : ℝ) ≤ ((x % 16 : ℤ) : ℝ) / 16 from by positivity]
/-- One step of width 3.2 from the table for the residue. -/
theorem step_gauss (x : ℤ) : statDist (step (fun u => gauss 3.2 u) 60 x) (gauss 3.2 ((x : ℝ) / 16)) ≤ 1 / 2 ^ 231 := by
  have e : gauss 3.2 ((x : ℝ) / 16) = (gauss 3.2 (((x % 16 : ℤ) : ℝ) / 16)).map (· + x / 16) := by
    rw [gauss_map_add (by norm_num), frac_split]
  rw [e, step, PMF.monad_map_eq_map, statDist_comm]
  exact (statDist_map _ _ _).trans (tab_gauss (by norm_num) (frac_abs x) (by norm_num) (by norm_num))
/-- The error of one mixing at width 3 or more. -/
def mixErr : ℝ := ((1 + delta 3) / (1 - delta 3)) ^ 2 - 1
theorem mixErr_le : mixErr ≤ 1 / 2 ^ 251 := by
  have h := delta_small
  have d := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d0 := delta_nonneg 3
  have r1 : 1 ≤ (1 + delta 3) / (1 - delta 3) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold mixErr
  nlinarith
theorem mix_statDist {a b c w l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc2 : c ^ 2 = a ^ 2 + l ^ 2 * b ^ 2)
    (hw : w * c = a * b) (h1 : 3 ≤ a) (h2 : 3 ≤ b) (h3 : 3 ≤ c) (h4 : 3 ≤ w) (v : ℝ) :
    statDist (gauss c (l * v)) ((gauss b v).bind fun y => gauss a (l * y)) ≤ mixErr := by
  have d := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d0 := delta_nonneg 3
  have r1 : 1 ≤ ((1 + delta 3) / (1 - delta 3)) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ (by linarith)]; linarith)
  exact statDist_of_ratio r1 (mix_ratio ha hb hc hc2 hw (by norm_num) h1 h2 h3 h4 v).2
theorem added_succ (j : ℕ) : added (j + 1) = added j + 3.2 ^ 2 / 256 ^ j := by
  simp only [added, sum_range_succ, mul_add]; ring
theorem added_ge (j : ℕ) : 3.2 ^ 2 ≤ added (j + 1) := by
  rw [added, sum_range_succ']
  simp only [pow_zero, div_one, Nat.cast_zero]
  have : 0 ≤ ∑ i ∈ range j, (1 : ℝ) / 256 ^ (i + 1) := sum_nonneg fun _ _ => by positivity
  nlinarith
/-- **The chain.** -/
theorem chain_near (j : ℕ) (x : ℤ) :
    statDist (chain (j + 1) x) (gauss (√(added (j + 1))) ((x : ℝ) / 16 ^ (j + 1))) ≤ (j + 1) * (1 / 2 ^ 231 + mixErr) := by
  have m0 : 0 ≤ mixErr := by
    have d := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d0 := delta_nonneg 3
    have : 1 ≤ (1 + delta 3) / (1 - delta 3) := by rw [le_div_iff₀ (by linarith)]; linarith
    unfold mixErr; nlinarith
  induction j generalizing x with
  | zero =>
    have e : chain (0 + 1) x = step (fun u => gauss 3.2 u) 60 x := by simp [chain]
    have e2 : √(added (0 + 1)) = 3.2 := by
      rw [show added (0 + 1) = 3.2 ^ 2 by simp [added]]; exact Real.sqrt_sq (by norm_num)
    rw [e, e2]
    simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
    linarith [step_gauss x]
  | succ j ih =>
    set a := √(added (j + 1))
    set c := √(added (j + 1 + 1))
    have ha2 : a ^ 2 = added (j + 1) := Real.sq_sqrt (by linarith [added_ge j])
    have hc2' : c ^ 2 = added (j + 1 + 1) := Real.sq_sqrt (by linarith [added_ge (j + 1)])
    have a3 : 3.2 ≤ a := Real.le_sqrt_of_sq_le (added_ge j)
    have c3 : 3.2 ≤ c := Real.le_sqrt_of_sq_le (added_ge (j + 1))
    set l : ℝ := 1 / 16 ^ (j + 1)
    have hc2 : c ^ 2 = a ^ 2 + l ^ 2 * 3.2 ^ 2 := by
      rw [hc2', ha2, added_succ]; simp only [l]; rw [div_pow, one_pow, ← pow_mul, show (16 : ℝ) ^ ((j + 1) * 2) = 256 ^ (j + 1) by
        rw [pow_mul']; norm_num]; ring
    set w := a * 3.2 / c
    have hw : w * c = a * 3.2 := by simp only [w]; field_simp
    have w3 : 3 ≤ w := by
      simp only [w]; rw [le_div_iff₀ (by linarith)]
      have : l ^ 2 ≤ 1 / 256 := by
        simp only [l]; rw [div_pow, one_pow, ← pow_mul]
        exact one_div_le_one_div_of_le (by norm_num) (by
          calc (256 : ℝ) = 16 ^ 2 := by norm_num
            _ ≤ 16 ^ ((j + 1) * 2) := pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith
    have mix := mix_statDist (v := (x : ℝ) / 16) (by linarith) (by norm_num) (by linarith) hc2 hw (by linarith) (by norm_num)
      (by linarith) w3
    have e1 : l * ((x : ℝ) / 16) = (x : ℝ) / 16 ^ (j + 1 + 1) := by simp only [l]; rw [pow_succ (16 : ℝ) (j + 1)]; field_simp
    have e2 : ∀ y : ℤ, gauss a (l * y) = gauss a ((y : ℝ) / 16 ^ (j + 1)) := fun y => by simp only [l]; rw [one_div_mul_eq_div]
    rw [e1] at mix
    simp only [e2] at mix
    have s1 : statDist (chain (j + 1 + 1) x) ((step (fun u => gauss 3.2 u) 60 x).bind fun y => gauss a ((y : ℝ) / 16 ^ (j + 1))) ≤
        (j + 1) * (1 / 2 ^ 231 + mixErr) := by
      show statDist ((step (fun u => gauss 3.2 u) 60 x).bind (chain (j + 1))) _ ≤ _
      exact statDist_bind_right _ fun y _ => ih y
    have s2 := statDist_bind_left (step (fun u => gauss 3.2 u) 60 x) (gauss 3.2 ((x : ℝ) / 16)) fun y => gauss a ((y : ℝ) / 16 ^ (j + 1))
    have s3 := step_gauss x
    have t1 := statDist_triangle (chain (j + 1 + 1) x) ((step (fun u => gauss 3.2 u) 60 x).bind fun y => gauss a ((y : ℝ) / 16 ^ (j + 1)))
      ((gauss 3.2 ((x : ℝ) / 16)).bind fun y => gauss a ((y : ℝ) / 16 ^ (j + 1)))
    have t2 := statDist_triangle (chain (j + 1 + 1) x) ((gauss 3.2 ((x : ℝ) / 16)).bind fun y => gauss a ((y : ℝ) / 16 ^ (j + 1)))
      (gauss c ((x : ℝ) / 16 ^ (j + 1 + 1)))
    rw [statDist_comm] at mix
    push_cast
    nlinarith
end Cost.Short
