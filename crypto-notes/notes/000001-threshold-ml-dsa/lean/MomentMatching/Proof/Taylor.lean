import MomentMatching.Statement
/-! # The Taylor bound on the Rényi function -/

section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace MomentMatching.Proof.Renyi
noncomputable def Psi (a L : ℝ) : ℝ := L ^ a - 1 - a * (L - 1)

theorem Psi_nonneg {a L : ℝ} (ha : 1 ≤ a) (hL : 0 ≤ L) : 0 ≤ Psi a L := by
  have h := one_add_mul_self_le_rpow_one_add (s := L - 1) (by linarith) ha
  have : 1 + (L - 1) = L := by ring
  rw [this] at h
  unfold Psi; linarith

end MomentMatching.Proof.Renyi
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace MomentMatching.Proof.Renyi
variable {α : Type*} [MeasurableSpace α]

theorem lintegral_rpow_le {p : ℝ} (hp : 1 ≤ p) {ν : Measure α} (hν : ν univ ≤ 1) {G : α → ℝ≥0∞}
    (hG : Measurable G) : (∫⁻ x, G x ∂ν) ^ p ≤ ∫⁻ x, G x ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := fun x => G x ^ p) (g := fun _ => 1)
    (hG.pow_const p).aemeasurable aemeasurable_const (p := 1 / p) (q := 1 - 1 / p)
    (by positivity) (by rw [sub_nonneg, div_le_one hp0]; exact hp) (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow,
    mul_one, lintegral_const, one_mul] at h
  have h2 : (ν univ) ^ (1 - 1 / p) ≤ 1 :=
    ENNReal.rpow_le_one hν (by rw [sub_nonneg, div_le_one hp0]; exact hp)
  have h3 : ∫⁻ x, G x ∂ν ≤ (∫⁻ x, G x ^ p ∂ν) ^ (1 / p) :=
    h.trans (by simpa using mul_le_mul_right h2 _)
  calc (∫⁻ x, G x ∂ν) ^ p ≤ ((∫⁻ x, G x ^ p ∂ν) ^ (1 / p)) ^ p := by gcongr
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

end MomentMatching.Proof.Renyi
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace MomentMatching.Proof.Renyi

theorem taylor_pow {a τ L : ℝ} (ha : 2 ≤ a) (hτ : 0 ≤ τ) (h0 : 0 ≤ L) (h1 : L ≤ 1 + τ) :
    L ^ a ≤ 1 + a * (L - 1) + a * (a - 1) / 2 * Real.exp (a * τ) * (L - 1) ^ 2 := by
  set K := Real.exp (a * τ) with hK
  have hK1 : ∀ y ∈ Icc (0 : ℝ) (1 + τ), y ^ (a - 1 - 1) ≤ K := by
    intro y hy
    calc y ^ (a - 1 - 1) ≤ (Real.exp τ) ^ (a - 1 - 1) :=
          Real.rpow_le_rpow hy.1 (hy.2.trans (by linarith [Real.add_one_le_exp τ])) (by linarith)
      _ = Real.exp (τ * (a - 1 - 1)) := by rw [← Real.exp_mul]
      _ ≤ K := Real.exp_le_exp.2 (by nlinarith)
  have step1 : ∀ y ∈ Icc (0 : ℝ) (1 + τ), |y ^ (a - 1) - 1| ≤ (a - 1) * K * |y - 1| := by
    intro y hy
    have := (convex_Icc (0 : ℝ) (1 + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => y ^ (a - 1)) (f' := fun y => (a - 1) * y ^ (a - 1 - 1)) (C := (a - 1) * K)
      (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr (by linarith))).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
        exact mul_le_mul_of_nonneg_left (hK1 x hx) (by linarith))
      (x := 1) (y := y) ⟨zero_le_one, by linarith⟩ hy
    simpa [Real.norm_eq_abs] using this
  set h : ℝ → ℝ := fun y => 1 + a * (y - 1) + a * (a - 1) / 2 * K * (y - 1) ^ 2 - y ^ a with hh
  set h' : ℝ → ℝ := fun y => a + a * (a - 1) * K * (y - 1) - a * y ^ (a - 1) with hh'
  have hd : ∀ y, HasDerivAt h (h' y) y := by
    intro y
    have d1 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have d2 := ((d1.const_mul a).const_add 1).add ((d1.pow 2).const_mul (a * (a - 1) / 2 * K))
    have d3 := d2.sub (Real.hasDerivAt_rpow_const (x := y) (p := a) (Or.inr (by linarith)))
    refine d3.congr_deriv ?_
    simp only [hh']
    push_cast
    ring
  have hc : Continuous h := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have h1' : h 1 = 0 := by simp [hh]
  have ha0 : 0 ≤ a := by linarith
  suffices 0 ≤ h L by simp only [hh] at this; linarith
  rcases lt_trichotomy L 1 with hL | hL | hL
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope h h' hL hc.continuousOn fun x _ => hd x
    have hs := step1 c ⟨h0.trans hc'.1.le, by linarith [hc'.2]⟩
    rw [abs_of_nonpos (by linarith [hc'.2] : c - 1 ≤ 0)] at hs
    have hneg : h' c ≤ 0 := by
      have := (abs_le.1 hs).1
      simp only [hh']
      nlinarith
    rw [he, h1', div_nonpos_iff] at hneg
    rcases hneg with h | h <;> linarith [h.1, h.2]
  · rw [hL, h1']
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope h h' hL hc.continuousOn fun x _ => hd x
    have hs := step1 c ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    rw [abs_of_nonneg (by linarith [hc'.1] : 0 ≤ c - 1)] at hs
    have hpos : 0 ≤ h' c := by
      have := (abs_le.1 hs).2
      simp only [hh']
      nlinarith
    rw [he, h1', div_nonneg_iff] at hpos
    rcases hpos with h | h <;> linarith [h.1, h.2]

end MomentMatching.Proof.Renyi
end
