import Common.Projection.Proof.Poisson
import Common.Projection.Proof.Tail

/-! # One coordinate of size at least b (s = 1, mean (1 + exp(-2.5))/2 = 0.541042) and one with 1 <= s <= 2, where
convexity of s -> f^s bounds the mean by a mix of the cases s = 1 and s = 2. -/

open scoped BigOperators Real

namespace Common.Projection

/-! ## Numbers -/

lemma exp25_le : Real.exp (-(5 / 2)) ≤ 82105 / 1000000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 11
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma exp10_le : Real.exp (-10) ≤ 5 / 100000 := by
  have : Real.exp (-10) = Real.exp (-(5 / 2)) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp (-(5 / 2)) ^ 4 ≤ (82105 / 1000000 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp25_le 4
    _ ≤ 5 / 100000 := by norm_num

lemma exp20_le : Real.exp (-20) ≤ 1 / 10 ^ 8 := by
  have : Real.exp (-20) = Real.exp (-10) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp (-10) ^ 2 ≤ (5 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp10_le 2
    _ ≤ 1 / 10 ^ 8 := by norm_num

lemma exp40_le : Real.exp (-40) ≤ 1 / 10 ^ 16 := by
  have : Real.exp (-40) = Real.exp (-20) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp (-20) ^ 2 ≤ (1 / 10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp20_le 2
    _ ≤ 1 / 10 ^ 16 := by norm_num

lemma exp2_le : Real.exp (-2) ≤ 1354 / 10000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma exp5_le : Real.exp (-5) ≤ 68 / 10000 := by
  have : Real.exp (-5) = Real.exp (-(5 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp (-(5 / 2)) ^ 2 ≤ (82105 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp25_le 2
    _ ≤ 68 / 10000 := by norm_num

/-! ## The chord of e^(-2.5/s) -/

lemma deriv_bound {t : ℝ} (ht : 0 < t) :
    Real.exp (-(5 / 2) * t⁻¹) * (-(5 / 2) * -(t ^ 2)⁻¹) ≤ 8 / 5 * Real.exp (-2) := by
  set w := 5 / 2 * t⁻¹ with hw
  have hw0 : 0 < w := by positivity
  have h1 : w / 2 ≤ Real.exp (w / 2 - 1) := by have := Real.add_one_le_exp (w / 2 - 1); linarith
  have h2 : (w / 2) ^ 2 ≤ Real.exp (w / 2 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (w / 2 - 1) ^ 2 = Real.exp w * Real.exp (-2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h4 : -(5 / 2) * -(t ^ 2)⁻¹ = 2 / 5 * w ^ 2 := by rw [hw]; field_simp
  rw [h4, show -(5 / 2) * t⁻¹ = -w by rw [hw]; ring, Real.exp_neg]
  have hE : 0 < Real.exp w := Real.exp_pos w
  rw [h3] at h2
  have : w ^ 2 ≤ 4 * Real.exp w * Real.exp (-2) := by nlinarith
  calc (Real.exp w)⁻¹ * (2 / 5 * w ^ 2) = 2 / 5 * (w ^ 2 / Real.exp w) := by ring
    _ ≤ 2 / 5 * (4 * Real.exp (-2)) := by
        gcongr
        rw [div_le_iff₀ hE]; nlinarith
    _ = 8 / 5 * Real.exp (-2) := by ring

lemma exp_chord {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-(5 / 2) * s⁻¹) ≤ Real.exp (-(5 / 2)) + 8 / 5 * Real.exp (-2) * (s - 1) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst h; simp
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(5 / 2) * t⁻¹)) (Set.Icc 1 s) := by
    apply ContinuousOn.rexp
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx; simp only [id]; linarith [hx.1]
  have hder : ∀ x ∈ Set.Ioo 1 s, HasDerivAt (fun t : ℝ => Real.exp (-(5 / 2) * t⁻¹))
      (Real.exp (-(5 / 2) * x⁻¹) * (-(5 / 2) * -(x ^ 2)⁻¹)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact ((hasDerivAt_inv hx0).const_mul (-(5 / 2))).exp
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope _ _ h hcont hder
  have hc0 : 0 < c := by linarith [hc.1]
  have hb := deriv_bound hc0
  rw [hcs, div_le_iff₀ (by linarith)] at hb
  simp only [inv_one, mul_one] at hb
  linarith

/-! ## Sums of cos^2 and cos^4 against the coefficients -/

lemma hasSum_cos2 {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (u : ℝ) :
    HasSum (fun n : ℤ => cf a Q n * Real.cos (π * n * u / Q) ^ 2) ((theta a Q 0 + theta a Q u) / 2) := by
  have h := ((poisson_holds a Q ha hQ 0).add (poisson_holds a Q ha hQ u)).div_const 2
  refine h.congr_fun (fun n => ?_)
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  rw [Real.cos_sq]; ring_nf

lemma hasSum_cos4 {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (u : ℝ) :
    HasSum (fun n : ℤ => cf a Q n * (Real.cos (π * n * u / Q) ^ 2) ^ 2)
      ((3 * theta a Q 0 + 4 * theta a Q u + theta a Q (2 * u)) / 8) := by
  have h := ((((poisson_holds a Q ha hQ 0).mul_left 3).add ((poisson_holds a Q ha hQ u).mul_left 4)).add
    (poisson_holds a Q ha hQ (2 * u))).div_const 8
  refine h.congr_fun (fun n => ?_)
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  have e1 : Real.cos (π * n * u / Q) ^ 2 = 1 / 2 + Real.cos (2 * π * n * u / Q) / 2 := by
    rw [Real.cos_sq]; ring_nf
  have e2 : Real.cos (2 * π * n * u / Q) ^ 2 = 1 / 2 + Real.cos (2 * π * n * (2 * u) / Q) / 2 := by
    rw [Real.cos_sq]; ring_nf
  rw [e1]
  have : (1 / 2 + Real.cos (2 * π * n * u / Q) / 2) ^ 2 =
      1 / 4 + Real.cos (2 * π * n * u / Q) / 2 + Real.cos (2 * π * n * u / Q) ^ 2 / 4 := by ring
  rw [this, e2]; ring

lemma theta0_le {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (h40 : 40 ≤ a * Q ^ 2) :
    theta a Q 0 ≤ 1 + 5 * Real.exp (-40) := by
  have h := theta_le ha hQ h40 (x := 0) (by simp; linarith)
  simp only [abs_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero] at h
  have : Real.exp (-a * Q ^ 2) ≤ Real.exp (-40) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma sc_pos {b : ℝ} (hb : 0 < b) : 0 < sc b := by unfold sc; positivity

lemma sc_mul {b : ℝ} (hb : 0 < b) (x : ℝ) : sc b * x = 5 / 2 * (x / b ^ 2) := by
  unfold sc; field_simp

lemma h40_of {Q b : ℝ} (hb : 0 < b) (h4 : 4 * b ≤ Q) : 40 ≤ sc b * Q ^ 2 := by
  rw [sc_mul hb]
  have h0 : 0 ≤ b := hb.le
  have : 16 ≤ Q ^ 2 / b ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

end Common.Projection
