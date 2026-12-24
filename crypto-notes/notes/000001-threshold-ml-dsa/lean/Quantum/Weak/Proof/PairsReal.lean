import Quantum.Weak.Statement
import Quantum.Proof.BaseForm
import Quantum.Textbook.Proof.Hiding
/-! # Real numbers for the walk between passes -/
noncomputable section
namespace Quantum.Weak
open Real

theorem one_sub_tanh_sq (y : ℝ) : 1 - tanh y ^ 2 = 1 / cosh y ^ 2 := by
  have c := cosh_pos y
  rw [tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), cosh_sq]; ring
theorem one_sub_tanh_mul (y y' : ℝ) : 1 - tanh y * tanh y' = cosh (y - y') / (cosh y * cosh y') := by
  have c := cosh_pos y; have c' := cosh_pos y'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, cosh_sub]; field_simp
theorem tanh_nonneg_p {y : ℝ} (hy : 0 ≤ y) : 0 ≤ tanh y := by
  rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 hy) (cosh_pos y).le
theorem tanh_lt_one_p (y : ℝ) : tanh y < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_lt_one (cosh_pos y)]; exact sinh_lt_cosh y
/-- The ratio that the two passes give is the hyperbolic cosine of the distance of their rapidities. -/
theorem tanh_ratio (y y' : ℝ) : (1 - tanh y * tanh y') / √((1 - tanh y ^ 2) * (1 - tanh y' ^ 2)) = cosh (y - y') := by
  have c := cosh_pos y; have c' := cosh_pos y'
  rw [one_sub_tanh_mul, one_sub_tanh_sq, one_sub_tanh_sq, show 1 / cosh y ^ 2 * (1 / cosh y' ^ 2) = (1 / (cosh y * cosh y')) ^ 2 by ring,
    sqrt_sq (by positivity)]
  field_simp
theorem exp_ratio (y : ℝ) : (1 - tanh y) ^ 2 / (1 - tanh y ^ 2) = exp (-(2 * y)) := by
  have c := cosh_pos y
  have e1 : 1 - tanh y = exp (-y) / cosh y := by rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]; field_simp
  rw [e1, one_sub_tanh_sq, div_pow, div_div_eq_mul_div, show -(2 * y) = -y + -y by ring, exp_add]; field_simp
theorem cosh_sub_one (x : ℝ) : 2 * (cosh x - 1) = (2 * sinh (|x| / 2)) ^ 2 := by
  have : cosh x = cosh |x| := (cosh_abs x).symm
  rw [this, show |x| = 2 * (|x| / 2) by ring, cosh_two_mul, cosh_sq]; ring_nf

/-- The bound for two passes, as real numbers. -/
theorem pair_real {p p' F F' w w' : ℝ} (hp' : 0 ≤ p') (hF : 0 ≤ F) (hF' : 0 ≤ F') (hw : 0 ≤ w) (hw1 : w < 1) (hw' : 0 ≤ w')
    (hw1' : w' < 1) (key : ∀ τ > 0, ∀ lam > 0, p + (1 + 1 / τ) * (F + F') ≤
      (1 + τ) * p' + (1 + 1 / τ) * ((1 - w * w') * (lam / (1 - w ^ 2) * F + 1 / (lam * (1 - w' ^ 2)) * F'))) :
    √p ≤ √p' + √(2 * ((1 - w * w') / √((1 - w ^ 2) * (1 - w' ^ 2)) - 1) * √(F * F')) := by
  have a2 : 0 < 1 - w ^ 2 := by nlinarith
  have b2 : 0 < 1 - w' ^ 2 := by nlinarith
  have c0 : 0 < 1 - w * w' := by nlinarith
  set a := √(1 - w ^ 2); set b := √(1 - w' ^ 2)
  have ha : 0 < a := sqrt_pos.2 a2
  have hb : 0 < b := sqrt_pos.2 b2
  have ea : a ^ 2 = 1 - w ^ 2 := sq_sqrt a2.le
  have eb : b ^ 2 = 1 - w' ^ 2 := sq_sqrt b2.le
  have eab : √((1 - w ^ 2) * (1 - w' ^ 2)) = a * b := sqrt_mul a2.le _
  have ch1 : a * b ≤ 1 - w * w' := by
    have : (a * b) ^ 2 ≤ (1 - w * w') ^ 2 := by rw [mul_pow, ea, eb]; nlinarith [sq_nonneg (w - w')]
    nlinarith [mul_pos ha hb]
  rw [eab]
  set A := √F; set B := √F'
  have eA : A ^ 2 = F := sq_sqrt hF
  have eB : B ^ 2 = F' := sq_sqrt hF'
  have hA : 0 ≤ A := sqrt_nonneg F
  have hB : 0 ≤ B := sqrt_nonneg F'
  rw [sqrt_mul hF]
  have r1 : 1 ≤ (1 - w * w') / (a * b) := by rw [le_div_iff₀ (mul_pos ha hb)]; linarith
  have X0 : 0 ≤ 2 * ((1 - w * w') / (a * b) - 1) * (A * B) := by
    have : 0 ≤ (1 - w * w') / (a * b) - 1 := by linarith
    positivity
  refine sqrt_le_of_linear hp' X0 fun τ hτ => ?_
  have K0 : 0 < 1 + 1 / τ := by positivity
  by_cases zA : A = 0
  · have F0 : F = 0 := by rw [← eA, zA]; ring
    have := key τ hτ ((1 - w * w') / (1 - w' ^ 2) + 1) (by positivity)
    rw [F0, mul_zero, zero_add, zero_add] at this
    have t1 : (1 - w * w') * (1 / (((1 - w * w') / (1 - w' ^ 2) + 1) * (1 - w' ^ 2)) * F') ≤ F' := by
      have e : ((1 - w * w') / (1 - w' ^ 2) + 1) * (1 - w' ^ 2) = (1 - w * w') + (1 - w' ^ 2) := by field_simp
      rw [e, ← mul_assoc, mul_one_div]
      refine mul_le_of_le_one_left hF' ?_
      rw [div_le_one (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left t1 K0.le, mul_nonneg K0.le X0]
  by_cases zB : B = 0
  · have F0 : F' = 0 := by rw [← eB, zB]; ring
    have := key τ hτ ((1 - w ^ 2) / (1 - w * w')) (by positivity)
    have t1 : (1 - w * w') * ((1 - w ^ 2) / (1 - w * w') / (1 - w ^ 2) * F + 1 / ((1 - w ^ 2) / (1 - w * w') * (1 - w' ^ 2)) * F') = F := by
      rw [F0]; field_simp; ring
    rw [t1, F0, add_zero] at this
    nlinarith [mul_nonneg K0.le X0]
  · have pA : 0 < A := lt_of_le_of_ne hA (Ne.symm zA)
    have pB : 0 < B := lt_of_le_of_ne hB (Ne.symm zB)
    have := key τ hτ (B * a / (A * b)) (by positivity)
    have e : B * a / (A * b) / (1 - w ^ 2) * F + 1 / (B * a / (A * b) * (1 - w' ^ 2)) * F' = 2 * (A * B) / (a * b) := by
      rw [← ea, ← eb, ← eA, ← eB]; field_simp; ring
    rw [e] at this
    have amgm : 2 * (A * B) ≤ F + F' := by rw [← eA, ← eB]; nlinarith [sq_nonneg (A - B)]
    have : (1 - w * w') * (2 * (A * B) / (a * b)) = 2 * ((1 - w * w') / (a * b)) * (A * B) := by ring
    nlinarith [mul_le_mul_of_nonneg_left amgm K0.le]

/-- The bound between no test and the pass w, as real numbers. -/
theorem last_real {p p' c F : ℝ} {d : ℕ} (hp' : 0 ≤ p') (hc : 0 ≤ c) (hF : 0 ≤ F)
    (key : ∀ τ > 0, ∀ β > (d : ℝ), p ≤ (1 + τ) * p' + (1 + 1 / τ) * (β * c * F)) : √p ≤ √p' + √(d * c * F) := by
  refine sqrt_le_of_linear hp' (by positivity) fun τ hτ => ?_
  have := Textbook.limit (x := p) (y := (1 + τ) * p') (z := (1 + 1 / τ) * (c * F)) (d := d) (by positivity) fun c' hc' => by
    have := key τ hτ (c' + d) (by linarith)
    nlinarith
  nlinarith

/-- The two forms of closeness that chain. -/
theorem near2_of {p p' x : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ p') (hq1 : p' ≤ 1) (h1 : √p ≤ √p' + x)
    (h2 : √p' ≤ √p + x) : Near2 p p' x := by
  have r : |√p - √p'| ≤ x := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨r, ?_⟩
  have s1 : √p ≤ 1 := sqrt_le_one.mpr hp1
  have s2 : √p' ≤ 1 := sqrt_le_one.mpr hq1
  have e : p - p' = (√p - √p') * (√p + √p') := by
    have := sq_sqrt hp; have := sq_sqrt hq; nlinarith
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √p + √p')]
  have x0 : 0 ≤ x := (abs_nonneg _).trans r
  nlinarith [abs_nonneg (√p - √p'), sqrt_nonneg p, sqrt_nonneg p']
theorem near2_trans {a b c x y : ℝ} (h : Near2 a b x) (h' : Near2 b c y) : Near2 a c (x + y) :=
  ⟨(abs_sub_le _ _ _).trans (add_le_add h.1 h'.1), (abs_sub_le _ _ _).trans (by linarith [h.2, h'.2])⟩
theorem near2_refl (a : ℝ) : Near2 a a 0 := ⟨by simp, by simp⟩
end Quantum.Weak
