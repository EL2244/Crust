import Moulin.Proof.Renyi.HermSpec

open MeasureTheory ProbabilityTheory Finset Real
open scoped Nat

namespace Moulin.Proof.Renyi.E4

lemma integ (n : ℕ) {b : ℝ} (hb : 0 < b) : Integrable fun x : ℝ => x ^ n * exp (-b * x ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  simpa [Real.rpow_natCast] using this

lemma step (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ (2 * (n + 1)) * exp (-b * x ^ 2) =
      (2 * n + 1) / (2 * b) * ∫ x : ℝ, x ^ (2 * n) * exp (-b * x ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (2 * n + 1) * exp (-b * x ^ 2))
      ((2 * n + 1) * (x ^ (2 * n) * exp (-b * x ^ 2))
        - 2 * b * (x ^ (2 * (n + 1)) * exp (-b * x ^ 2))) x := by
    intro x
    have h1 := hasDerivAt_pow (2 * n + 1) x
    have h2 := (((hasDerivAt_pow 2 x).const_mul (-b)).exp)
    refine (h1.mul h2).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have i1 := (integ (2 * n) hb).const_mul ((2 * n + 1 : ℝ))
  have i2 := (integ (2 * (n + 1)) hb).const_mul (2 * b)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.sub i2) (integ (2 * n + 1) hb)
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at h0
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

lemma mom (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ (2 * n) * exp (-b * x ^ 2) = ((2 * n - 1)‼ : ℝ) / (2 * b) ^ n * √(π / b) := by
  induction n with
  | zero => simpa using integral_gaussian b
  | succ n ih =>
    rw [step n hb, ih]
    have : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
    rw [this]
    push_cast
    field_simp
    ring

lemma wmom (n : ℕ) {a : ℝ} (ha : 2 * a < 1) :
    ∫ x : ℝ, (√(2 * π))⁻¹ * (x ^ (2 * n) * exp (-(1 / 2 - a) * x ^ 2)) =
      ((2 * n - 1)‼ : ℝ) / ((1 - 2 * a) ^ n * √(1 - 2 * a)) := by
  have hb : 0 < 1 / 2 - a := by linarith
  have h1 : 0 < 1 - 2 * a := by linarith
  rw [integral_const_mul, mom n hb]
  have e : π / (1 / 2 - a) = (2 * π) / (1 - 2 * a) := by field_simp
  rw [e, Real.sqrt_div (by positivity), show 2 * (1 / 2 - a) = 1 - 2 * a by ring]
  have : 0 < √(2 * π) := by positivity
  have : 0 < √(1 - 2 * a) := Real.sqrt_pos.2 h1
  field_simp

lemma exp_le_taylor (J : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    exp u ≤ ∑ j ∈ range J, u ^ j / (j ! : ℝ) + u ^ J / (J ! : ℝ) * exp u := by
  have hs : HasSum (fun n : ℕ => u ^ n / (n ! : ℝ)) (exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have h1 := (hasSum_nat_add_iff' J).2 hs
  have h2 := hs.mul_left (u ^ J / (J ! : ℝ))
  have := hasSum_le (fun k => ?_) h1 h2
  · linarith
  have hk : ((J ! * k ! : ℕ) : ℝ) ≤ ((k + J) ! : ℕ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (by rw [add_comm]; exact Nat.factorial_mul_factorial_dvd_factorial_add J k)
  rw [div_mul_div_comm, ← pow_add, add_comm J k]
  push_cast at hk
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk

lemma conv {θ A B s : ℝ} (hθ : 0 ≤ θ) (h1 : A ≤ s) (h2 : s ≤ B) :
    θ * s ^ 2 - s / 2 ≤ θ * A ^ 2 - A / 2 ∨ θ * s ^ 2 - s / 2 ≤ θ * B ^ 2 - B / 2 := by
  by_cases h : θ * (s + A) ≤ 1 / 2
  · left; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · right
    have : θ * (s + A) ≤ θ * (B + s) := mul_le_mul_of_nonneg_left (by linarith) hθ
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ θ * (B + s) - 1 / 2 by linarith)]

lemma inv_sqrt_le : (√(2 * π))⁻¹ ≤ 2 / 5 := by
  have : (5 / 2 : ℝ) ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

end Moulin.Proof.Renyi.E4

namespace Moulin.Proof.Renyi
open Moulin.Proof.Renyi.E4

theorem herm_e4bound : HermSpec.E4Bound := by
  intro θ L0 L J hθ hL0 hL ha
  set c : ℝ := (√(2 * π))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set M := max (exp (θ * L0 ^ 4 - L0 ^ 2 / 2)) (exp (θ * L ^ 4 - L ^ 2 / 2)) with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (exp_pos _).le
  have ha' : 2 * (θ * L0 ^ 2) < 1 := by linarith
  let f : ℕ → ℝ → ℝ := fun j x => θ ^ j / (j ! : ℝ) * (c * (x ^ (2 * (2 * j)) * exp (-(1 / 2 - 0) * x ^ 2)))
  let g : ℝ → ℝ := fun x => θ ^ J / (J ! : ℝ) *
    (c * (x ^ (2 * (2 * J)) * exp (-(1 / 2 - θ * L0 ^ 2) * x ^ 2)))
  let k1 : ℝ → ℝ := (Set.Icc L0 L).indicator fun _ => c * M
  let k2 : ℝ → ℝ := (Set.Icc (-L) (-L0)).indicator fun _ => c * M
  have If : ∀ j, Integrable (f j) := fun j =>
    ((integ _ (by norm_num)).const_mul c).const_mul _
  have Ig : Integrable g := ((integ _ (by linarith)).const_mul c).const_mul _
  have I1 : Integrable k1 := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have I2 : Integrable k2 := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have IS : Integrable fun x => ∑ j ∈ range J, f j x := integrable_finsetSum _ fun j _ => If j
  have f0 : ∀ j x, 0 ≤ f j x := fun j x => by
    have : 0 ≤ x ^ (2 * (2 * j)) := by rw [pow_mul]; positivity
    simp only [f]; positivity
  have g0 : ∀ x, 0 ≤ g x := fun x => by
    have : 0 ≤ x ^ (2 * (2 * J)) := by rw [pow_mul]; positivity
    simp only [g]; positivity
  have k10 : ∀ x, 0 ≤ k1 x := fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
  have k20 : ∀ x, 0 ≤ k2 x := fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
  have S0 : ∀ x, 0 ≤ ∑ j ∈ range J, f j x := fun x => sum_nonneg fun j _ => f0 j x
  have pdf : ∀ x, gaussianPDFReal 0 1 x = c * exp (-x ^ 2 / 2) := fun x => by
    simp [gaussianPDFReal, hc]
  have mid : ∀ x : ℝ, L0 ^ 2 ≤ x ^ 2 → x ^ 2 ≤ L ^ 2 →
      c * exp (-x ^ 2 / 2) * exp (θ * x ^ 4) ≤ c * M := fun x h1 h2 => by
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rcases conv hθ h1 h2 with h | h
    · exact le_max_of_le_left (exp_le_exp.2 (by nlinarith))
    · exact le_max_of_le_right (exp_le_exp.2 (by nlinarith))
  have pw : ∀ x, gaussianPDFReal 0 1 x • (Set.Icc (-L) L).indicator (fun y => exp (θ * y ^ 4)) x ≤
      ∑ j ∈ range J, f j x + g x + k1 x + k2 x := by
    intro x
    have := S0 x; have := g0 x; have := k10 x; have := k20 x
    rw [pdf, smul_eq_mul]
    by_cases hx : x ∈ Set.Icc (-L) L
    swap
    · rw [Set.indicator_of_notMem hx]; linarith
    rw [Set.indicator_of_mem hx]
    have hx2 : x ^ 2 ≤ L ^ 2 := sq_le_sq' hx.1 hx.2
    by_cases h1 : L0 ≤ x
    · have : k1 x = c * M := Set.indicator_of_mem (Set.mem_Icc.2 ⟨h1, hx.2⟩) _
      have := mid x (by nlinarith) hx2
      linarith
    by_cases h2 : x ≤ -L0
    · have : k2 x = c * M := Set.indicator_of_mem (Set.mem_Icc.2 ⟨hx.1, h2⟩) _
      have := mid x (by nlinarith) hx2
      linarith
    have hx0 : x ^ 2 ≤ L0 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hu : 0 ≤ θ * x ^ 4 := by positivity
    have t := exp_le_taylor J hu
    have hle : exp (θ * x ^ 4) ≤ exp (θ * L0 ^ 2 * x ^ 2) := exp_le_exp.2 (by
      have : θ * x ^ 2 * x ^ 2 ≤ θ * x ^ 2 * L0 ^ 2 := mul_le_mul_of_nonneg_left hx0 (by positivity)
      nlinarith)
    have t2 : exp (θ * x ^ 4) ≤ ∑ j ∈ range J, (θ * x ^ 4) ^ j / (j ! : ℝ)
        + (θ * x ^ 4) ^ J / (J ! : ℝ) * exp (θ * L0 ^ 2 * x ^ 2) :=
      t.trans (by gcongr)
    have t3 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ c * exp (-x ^ 2 / 2) by positivity)
    have e1 : c * exp (-x ^ 2 / 2) * ∑ j ∈ range J, (θ * x ^ 4) ^ j / (j ! : ℝ)
        = ∑ j ∈ range J, f j x := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [f]
      rw [show -(1 / 2 - 0) * x ^ 2 = -x ^ 2 / 2 by ring, mul_pow, ← pow_mul,
        show 4 * j = 2 * (2 * j) by ring]
      ring
    have e2 : c * exp (-x ^ 2 / 2) * ((θ * x ^ 4) ^ J / (J ! : ℝ) * exp (θ * L0 ^ 2 * x ^ 2)) = g x := by
      simp only [g]
      rw [show -(1 / 2 - θ * L0 ^ 2) * x ^ 2 = -x ^ 2 / 2 + θ * L0 ^ 2 * x ^ 2 by ring, exp_add,
        mul_pow, ← pow_mul, show 4 * J = 2 * (2 * J) by ring]
      ring
    rw [mul_add, e1, e2] at t3
    linarith
  have hE : HermSpec.E4 θ L = ∫ x, gaussianPDFReal 0 1 x •
      (Set.Icc (-L) L).indicator (fun y => exp (θ * y ^ 4)) x := by
    unfold HermSpec.E4
    rw [← integral_indicator measurableSet_Icc, integral_gaussianReal_eq_integral_smul one_ne_zero]
  rw [hE]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
    (((IS.add Ig).add I1).add I2) (Filter.Eventually.of_forall pw)).trans ?_
  · exact smul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) x)
  have a1 := integral_add ((IS.add Ig).add I1) I2
  have a2 := integral_add (IS.add Ig) I1
  have a3 := integral_add IS Ig
  simp only [Pi.add_apply] at a1 a2 a3 ⊢
  rw [a1, a2, a3, integral_finsetSum _ fun j _ => If j]
  have b1 : ∀ j, ∫ x, f j x = θ ^ j * ((4 * j - 1)‼ : ℝ) / (j ! : ℝ) := fun j => by
    simp only [f]
    rw [integral_const_mul, wmom (2 * j) (a := 0) (by norm_num), show 2 * (2 * j) = 4 * j by ring]
    simp
    ring
  have b2 : ∫ x, g x = θ ^ J * ((4 * J - 1)‼ : ℝ) / (J ! : ℝ) /
      ((1 - 2 * θ * L0 ^ 2) ^ (2 * J) * √(1 - 2 * θ * L0 ^ 2)) := by
    simp only [g]
    rw [integral_const_mul, wmom (2 * J) ha', show 2 * (2 * J) = 4 * J by ring, mul_assoc 2 θ]
    ring
  have b3 : ∫ x, k1 x = (L - L0) * (c * M) := by
    simp only [k1]
    rw [integral_indicator measurableSet_Icc]
    simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.2 hL)]
  have b4 : ∫ x, k2 x = (L - L0) * (c * M) := by
    simp only [k2]
    rw [integral_indicator measurableSet_Icc]
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [show -L0 - -L = L - L0 by ring, ENNReal.toReal_ofReal (sub_nonneg.2 hL)]
  rw [b2, b3, b4, sum_congr rfl fun j _ => b1 j]
  have : (L - L0) * (c * M) ≤ (L - L0) * (2 / 5 * M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right inv_sqrt_le hM0) (sub_nonneg.2 hL)
  linarith

end Moulin.Proof.Renyi
