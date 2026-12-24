import Graupel.Proof.Rejection.AdDefs
import Graupel.Proof.Rejection.AsmClipWBase
import Graupel.Proof.Rejection.AsmClipWMills
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.StepP

lemma int_exp_shift {c a : ℝ} (hc : c < 0) :
    IntegrableOn (fun x => Real.exp (c * (x - a))) (Ioi a) ∧
      ∫ x in Ioi a, Real.exp (c * (x - a)) = -1 / c := by
  have e : ∀ x, Real.exp (c * (x - a)) = Real.exp (-(c * a)) * Real.exp (c * x) := fun x => by
    rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  refine ⟨(integrableOn_exp_mul_Ioi hc a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi hc, ← mul_div_assoc, mul_neg, ← Real.exp_add]
  simp

theorem mills2 {v a : ℝ} (hv : 0 < v) (hk : 2 < a / v) :
    ∫ x, max (Real.exp (-x - a) - 1) 0 ^ 2 ∂(gaussianReal 0 v.toNNReal) ≤
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-a ^ 2 / (2 * v)) *
        (2 / (a / v * (a / v - 1) * (a / v - 2))) := by
  set k := a / v with hkdef
  have hv' : v.toNNReal ≠ 0 := by simpa using hv
  have hneg : (gaussianReal 0 v.toNNReal).map (fun x => -x) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_neg]; simp
  rw [← hneg, integral_map (by fun_prop) (by fun_prop), integral_gaussianReal_eq_integral_smul hv']
  set C := (√(2 * Real.pi * v))⁻¹ * Real.exp (-a ^ 2 / (2 * v)) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨i1, j1⟩ := int_exp_shift (a := a) (c := 2 - k) (by linarith)
  obtain ⟨i2, j2⟩ := int_exp_shift (a := a) (c := 1 - k) (by linarith)
  obtain ⟨i3, j3⟩ := int_exp_shift (a := a) (c := -k) (by linarith)
  let G : ℝ → ℝ := fun x => C * (Real.exp ((2 - k) * (x - a)) - 2 * Real.exp ((1 - k) * (x - a)) +
    Real.exp (-k * (x - a)))
  have iG : IntegrableOn G (Ioi a) := ((i1.sub (i2.const_mul 2)).add i3).const_mul _
  have key : ∀ x, (Real.exp (x - a) - 1) ^ 2 * Real.exp (-k * (x - a)) =
      Real.exp ((2 - k) * (x - a)) - 2 * Real.exp ((1 - k) * (x - a)) + Real.exp (-k * (x - a)) := by
    intro x
    have h1 : Real.exp ((2 - k) * (x - a)) = Real.exp (x - a) ^ 2 * Real.exp (-k * (x - a)) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp ((1 - k) * (x - a)) = Real.exp (x - a) * Real.exp (-k * (x - a)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1, h2]; ring
  have hle : ∀ x, gaussianPDFReal 0 v.toNNReal x • max (Real.exp (- -x - a) - 1) 0 ^ 2 ≤
      (Ioi a).indicator G x := by
    intro x
    rw [smul_eq_mul, neg_neg]
    by_cases hx : a < x
    · rw [indicator_of_mem (show x ∈ Ioi a from hx)]
      have h1 : 1 ≤ Real.exp (x - a) := Real.one_le_exp (by linarith)
      rw [max_eq_left (by linarith)]
      have h2 : gaussianPDFReal 0 v.toNNReal x ≤ C * Real.exp (-k * (x - a)) := by
        rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le, hC, mul_assoc (√_)⁻¹, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : -a ^ 2 / (2 * v) + -k * (x - a) - -(x - 0) ^ 2 / (2 * v) = (x - a) ^ 2 / (2 * v) := by
          rw [hkdef]; field_simp; ring
        have h3 : 0 ≤ (x - a) ^ 2 / (2 * v) := by positivity
        linarith
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
      simp only [G]
      rw [mul_assoc, mul_comm (Real.exp (-k * (x - a))), key]
    · rw [indicator_of_notMem (show x ∉ Ioi a from hx)]
      have h1 : Real.exp (x - a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [max_eq_right (by linarith)]
      simp
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    ((integrable_indicator_iff measurableSet_Ioi).2 iG) (ae_of_all _ hle)).trans (le_of_eq ?_)
  · exact smul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)
  · rw [integral_indicator measurableSet_Ioi]
    simp only [G]
    rw [integral_const_mul, integral_add (f := fun x => Real.exp ((2 - k) * (x - a)) -
      2 * Real.exp ((1 - k) * (x - a))) (i1.sub (i2.const_mul 2)) i3,
      integral_sub i1 (i2.const_mul 2), integral_const_mul, j1, j2, j3]
    have hk0 : k ≠ 0 := by linarith
    have hk1 : k - 1 ≠ 0 := by linarith
    have hk2 : k - 2 ≠ 0 := by linarith
    have hk3 : 2 - k ≠ 0 := by linarith
    have hk4 : 1 - k ≠ 0 := by linarith
    congr 1
    field_simp
    ring

theorem gtail {v T : ℝ} (hv : 0 < v) (hT : 0 < T) :
    (gaussianReal 0 v.toNNReal).real (Ioi T) ≤
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-T ^ 2 / (2 * v)) * (v / T) := by
  have hv' : v.toNNReal ≠ 0 := by simpa using hv
  set k := T / v with hkdef
  have hk : 0 < k := by positivity
  rw [← integral_indicator_one measurableSet_Ioi, integral_gaussianReal_eq_integral_smul hv']
  set C := (√(2 * Real.pi * v))⁻¹ * Real.exp (-T ^ 2 / (2 * v)) with hC
  obtain ⟨i4, j4⟩ := int_exp_shift (a := T) (c := -k) (by linarith)
  let G : ℝ → ℝ := fun x => C * Real.exp (-k * (x - T))
  have iG : IntegrableOn G (Ioi T) := i4.const_mul _
  have hle : ∀ x, gaussianPDFReal 0 v.toNNReal x • (Ioi T).indicator (1 : ℝ → ℝ) x ≤
      (Ioi T).indicator G x := by
    intro x
    by_cases hx : T < x
    · rw [indicator_of_mem (show x ∈ Ioi T from hx), indicator_of_mem (show x ∈ Ioi T from hx),
        Pi.one_apply, smul_eq_mul, mul_one]
      have h2 : gaussianPDFReal 0 v.toNNReal x ≤ C * Real.exp (-k * (x - T)) := by
        rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le, hC, mul_assoc (√_)⁻¹, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : -T ^ 2 / (2 * v) + -k * (x - T) - -(x - 0) ^ 2 / (2 * v) = (x - T) ^ 2 / (2 * v) := by
          rw [hkdef]; field_simp; ring
        have h3 : 0 ≤ (x - T) ^ 2 / (2 * v) := by positivity
        linarith
      exact h2
    · rw [indicator_of_notMem (show x ∉ Ioi T from hx), indicator_of_notMem (show x ∉ Ioi T from hx)]
      simp
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    ((integrable_indicator_iff measurableSet_Ioi).2 iG) (ae_of_all _ hle)).trans (le_of_eq ?_)
  · exact smul_nonneg (gaussianPDFReal_nonneg _ _ _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  · rw [integral_indicator measurableSet_Ioi]
    simp only [G]
    rw [integral_const_mul, j4, hkdef]
    field_simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sq_nonneg' (u : ι → ℝ) : 0 ≤ normSq u := sum_nonneg fun _ _ => sq_nonneg _

lemma dot_of_sq_zero {u : ι → ℝ} (h : normSq u = 0) (y : ι → ℝ) : y ⬝ᵥ u = 0 := by
  have : ∀ i, u i = 0 := fun i => by
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 h i (mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simp [dotProduct, this]

lemma psi1_eq (Smax : ℝ) (u y : ι → ℝ) :
    psi1 Smax u y = Real.exp Smax * max (Real.exp (-(y ⬝ᵥ u) - (Smax + normSq u / 2)) - 1) 0 := by
  unfold psi1 wl
  have hc := Real.exp_pos Smax
  have h : Real.exp (-(y ⬝ᵥ u) - normSq u / 2) =
      Real.exp Smax * Real.exp (-(y ⬝ᵥ u) - (Smax + normSq u / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h]
  rcases le_total (Real.exp (-(y ⬝ᵥ u) - (Smax + normSq u / 2))) 1 with h1 | h1
  · rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
  · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring

lemma integral_psi1 (Smax : ℝ) (u : ι → ℝ) :
    ∫ y, psi1 Smax u y ∂(gaussian ι) = Real.exp Smax *
      ∫ x, max (Real.exp (-x - (Smax + normSq u / 2)) - 1) 0 ∂(gaussianReal 0 (normSq u).toNNReal) := by
  simp_rw [psi1_eq]
  rw [integral_const_mul]
  congr 1
  exact Clip.integral_dot u (f := fun x => max (Real.exp (-x - (Smax + normSq u / 2)) - 1) 0)
    (by fun_prop)

lemma integral_psi1_sq (Smax : ℝ) (u : ι → ℝ) :
    ∫ y, psi1 Smax u y ^ 2 ∂(gaussian ι) = Real.exp Smax ^ 2 *
      ∫ x, max (Real.exp (-x - (Smax + normSq u / 2)) - 1) 0 ^ 2 ∂(gaussianReal 0 (normSq u).toNNReal) := by
  simp_rw [psi1_eq, mul_pow]
  rw [integral_const_mul]
  congr 1
  exact Clip.integral_dot u (f := fun x => max (Real.exp (-x - (Smax + normSq u / 2)) - 1) 0 ^ 2)
    (by fun_prop)

theorem psi_mean_le {Smax τ0 s1 : ℝ} {u : ι → ℝ} (hτ : 0 < τ0) (hs1 : 0 < s1)
    (h3 : 3 * s1 ≤ 2 * τ0) (hu : normSq u ≤ s1 ^ 2) (hS0 : 0 ≤ Smax) (hS : τ0 ^ 2 * normSq u ≤ Smax ^ 2) :
    ∫ y, psi1 Smax u y ∂(gaussian ι) ≤
      (√(2 * Real.pi))⁻¹ * (s1 / (τ0 ^ 2 - s1 ^ 2 / 4)) *
        Real.exp (τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) := by
  have hden : 0 < τ0 ^ 2 - s1 ^ 2 / 4 := by nlinarith
  have hR : 0 ≤ (√(2 * Real.pi))⁻¹ * (s1 / (τ0 ^ 2 - s1 ^ 2 / 4)) *
      Real.exp (τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) := by positivity
  rcases (sq_nonneg' u).eq_or_lt with h0 | hv
  · have : ∀ y, psi1 Smax u y = 0 := fun y => by
      unfold psi1 wl
      rw [dot_of_sq_zero h0.symm, ← h0]
      simp only [neg_zero, zero_div, sub_zero, Real.exp_zero]
      exact max_eq_right (by linarith [Real.one_le_exp hS0])
    simp only [this, integral_zero]; exact hR
  set v := normSq u with hvdef
  set s := √v with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s ^ 2 = v := Real.sq_sqrt hv.le
  have hsle : s ≤ s1 := by rw [hsdef]; exact Real.sqrt_le_iff.2 ⟨hs1.le, hu⟩
  have hSs : τ0 * s ≤ Smax := by
    have h2 : (τ0 * s) ^ 2 ≤ Smax ^ 2 := by rw [mul_pow, hss]; exact hS
    by_contra hc
    push_neg at hc
    nlinarith [mul_self_lt_mul_self hS0 hc]
  have hss1 : 3 * s ≤ 2 * τ0 := by linarith
  have hk : 2 ≤ (Smax + v / 2) / v := by
    rw [le_div_iff₀ hv]; nlinarith
  have hm := Clip.mills (a := Smax + v / 2) hv (by linarith)
  rw [integral_psi1]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  have e1 : √(2 * Real.pi * v) = √(2 * Real.pi) * s := Real.sqrt_mul (by positivity) v
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hA : Smax - s ^ 2 / 2 > 0 := by nlinarith
  have e2 : Real.exp Smax * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(Smax + v / 2) ^ 2 / (2 * v)) /
      ((Smax + v / 2) / v * ((Smax + v / 2) / v - 1))) =
      (√(2 * Real.pi))⁻¹ * (s ^ 3 / ((Smax + s ^ 2 / 2) * (Smax - s ^ 2 / 2))) *
        Real.exp (Smax / 2 - Smax ^ 2 / (2 * s ^ 2) - s ^ 2 / 8) := by
    rw [e1, ← hss]
    have h1 : Real.exp (Smax / 2 - Smax ^ 2 / (2 * s ^ 2) - s ^ 2 / 8) =
        Real.exp Smax * Real.exp (-(Smax + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h1]
    have : (Smax + s ^ 2 / 2) / s ^ 2 - 1 = (Smax - s ^ 2 / 2) / s ^ 2 := by field_simp; ring
    rw [this]
    first | (field_simp; done) | (field_simp; ring)
  rw [e2]
  have hden : 0 < τ0 ^ 2 - s1 ^ 2 / 4 := by nlinarith
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpi.le)) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (mul_nonneg (inv_nonneg.2 hpi.le) (div_nonneg hs1.le hden.le))
  · rw [div_le_div_iff₀ (mul_pos (add_pos_of_nonneg_of_pos hS0 (by positivity)) hA) hden]
    have a1 : τ0 ^ 2 * s ^ 2 ≤ Smax ^ 2 := by rw [hss]; exact hS
    have a2 : s ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hs0.le hsle 2
    have a3 : 0 ≤ τ0 ^ 2 * s ^ 2 - s ^ 4 / 4 := by
      have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      have : s ^ 2 ≤ τ0 ^ 2 := pow_le_pow_left₀ hs0.le (by linarith) 2
      nlinarith [sq_nonneg s]
    have c1 : s1 * (τ0 ^ 2 * s ^ 2 - s ^ 4 / 4) ≤ s1 * ((Smax + s ^ 2 / 2) * (Smax - s ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hs1.le
    have c2 : s * (τ0 ^ 2 * s ^ 2 - s ^ 4 / 4) ≤ s1 * (τ0 ^ 2 * s ^ 2 - s ^ 4 / 4) :=
      mul_le_mul_of_nonneg_right hsle a3
    have c3 : s ^ 3 * (τ0 ^ 2 - s1 ^ 2 / 4) ≤ s * (τ0 ^ 2 * s ^ 2 - s ^ 4 / 4) := by
      have : s ^ 3 * s ^ 2 ≤ s ^ 3 * s1 ^ 2 := mul_le_mul_of_nonneg_left a2 (by positivity)
      nlinarith
    linarith
  · have k1 : (Smax - τ0 * s) * (s ^ 2 - Smax - τ0 * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    have k2 : 0 ≤ (s1 - s) * (4 * τ0 - s - s1) := mul_nonneg (by linarith) (by linarith)
    have key : Smax / 2 - Smax ^ 2 / (2 * s ^ 2) - s ^ 2 / 8 - (τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) =
        (Smax - τ0 * s) * (s ^ 2 - Smax - τ0 * s) / (2 * s ^ 2) - (s1 - s) * (4 * τ0 - s - s1) / 8 := by
      field_simp; ring
    have : (Smax - τ0 * s) * (s ^ 2 - Smax - τ0 * s) / (2 * s ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg k1 (by positivity)
    linarith [div_nonneg k2 (by norm_num : (0 : ℝ) ≤ 8)]

theorem psi_sq_le {Smax τ0 s1 : ℝ} {u : ι → ℝ} (hτ : 0 < τ0) (hs1 : 0 < s1)
    (h3 : 2 * s1 ≤ τ0) (hu : normSq u ≤ s1 ^ 2) (hS0 : 0 ≤ Smax) (hS : τ0 ^ 2 * normSq u ≤ Smax ^ 2) :
    ∫ y, psi1 Smax u y ^ 2 ∂(gaussian ι) ≤
      2 * (√(2 * Real.pi))⁻¹ * (s1 ^ 2 / (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2))) *
        Real.exp (3 * τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) := by
  have hd1 : 0 < τ0 - s1 / 2 := by linarith
  have hd2 : 0 < τ0 - 3 * s1 / 2 := by linarith
  have hR : 0 ≤ 2 * (√(2 * Real.pi))⁻¹ * (s1 ^ 2 / (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2))) *
      Real.exp (3 * τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) := by positivity
  rcases (sq_nonneg' u).eq_or_lt with h0 | hv
  · have : ∀ y, psi1 Smax u y = 0 := fun y => by
      unfold psi1 wl
      rw [dot_of_sq_zero h0.symm, ← h0]
      simp only [neg_zero, zero_div, sub_zero, Real.exp_zero]
      exact max_eq_right (by linarith [Real.one_le_exp hS0])
    simp only [this, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact hR
  set v := normSq u with hvdef
  set s := √v with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s ^ 2 = v := Real.sq_sqrt hv.le
  have hsle : s ≤ s1 := by rw [hsdef]; exact Real.sqrt_le_iff.2 ⟨hs1.le, hu⟩
  have hSs : τ0 * s ≤ Smax := by
    have h2 : (τ0 * s) ^ 2 ≤ Smax ^ 2 := by rw [mul_pow, hss]; exact hS
    by_contra hc
    push_neg at hc
    nlinarith [mul_self_lt_mul_self hS0 hc]
  have hk : 2 < (Smax + v / 2) / v := by
    rw [lt_div_iff₀ hv]; nlinarith
  have hm := mills2 (a := Smax + v / 2) hv hk
  rw [integral_psi1_sq]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  have e1 : √(2 * Real.pi * v) = √(2 * Real.pi) * s := Real.sqrt_mul (by positivity) v
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hq1 : s * s ≤ s * s1 := mul_le_mul_of_nonneg_left hsle hs0.le
  have hq2 : s * s1 ≤ s * (τ0 / 2) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hq3 : 0 < τ0 * s := mul_pos hτ hs0
  have hq4 : s ^ 2 = s * s := pow_two s
  have hA : Smax - 3 * s ^ 2 / 2 > 0 := by nlinarith
  have e2 : Real.exp Smax ^ 2 * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(Smax + v / 2) ^ 2 / (2 * v)) *
      (2 / ((Smax + v / 2) / v * ((Smax + v / 2) / v - 1) * ((Smax + v / 2) / v - 2)))) =
      2 * (√(2 * Real.pi))⁻¹ *
        (s ^ 5 / ((Smax + s ^ 2 / 2) * (Smax - s ^ 2 / 2) * (Smax - 3 * s ^ 2 / 2))) *
        Real.exp (3 * Smax / 2 - Smax ^ 2 / (2 * s ^ 2) - s ^ 2 / 8) := by
    rw [e1, ← hss]
    have hsq : Real.exp Smax ^ 2 = Real.exp (2 * Smax) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h1 : Real.exp (3 * Smax / 2 - Smax ^ 2 / (2 * s ^ 2) - s ^ 2 / 8) =
        Real.exp Smax ^ 2 * Real.exp (-(Smax + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) := by
      rw [hsq, ← Real.exp_add]; congr 1; field_simp; ring
    rw [h1]
    have f1 : (Smax + s ^ 2 / 2) / s ^ 2 - 1 = (Smax - s ^ 2 / 2) / s ^ 2 := by field_simp; ring
    have f2 : (Smax + s ^ 2 / 2) / s ^ 2 - 2 = (Smax - 3 * s ^ 2 / 2) / s ^ 2 := by field_simp; ring
    rw [f1, f2]
    have : Smax - s ^ 2 / 2 > 0 := by nlinarith
    first | (field_simp; done) | (field_simp; ring)
  rw [e2]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (by positivity)
  · have hB1 : 0 < Smax + s ^ 2 / 2 := by positivity
    have hB2 : 0 < Smax - s ^ 2 / 2 := by linarith
    rw [div_le_div_iff₀ (mul_pos (mul_pos hB1 hB2) hA) (by positivity)]
    have b1 : τ0 * s ≤ Smax + s ^ 2 / 2 := by linarith [sq_nonneg s]
    have b2 : s * (τ0 - s1 / 2) ≤ Smax - s ^ 2 / 2 := by linarith
    have b3 : s * (τ0 - 3 * s1 / 2) ≤ Smax - 3 * s ^ 2 / 2 := by linarith
    have b4 : (τ0 * s) * (s * (τ0 - s1 / 2)) * (s * (τ0 - 3 * s1 / 2)) ≤
        (Smax + s ^ 2 / 2) * (Smax - s ^ 2 / 2) * (Smax - 3 * s ^ 2 / 2) := by
      have p1 : 0 ≤ τ0 * s := by positivity
      have p2 : 0 ≤ s * (τ0 - s1 / 2) := by positivity
      have p3 : 0 ≤ s * (τ0 - 3 * s1 / 2) := by positivity
      exact mul_le_mul (mul_le_mul b1 b2 p2 hB1.le) b3 p3 (mul_nonneg hB1.le hB2.le)
    have b5 : s ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hs0.le hsle 2
    have e3 : (τ0 * s) * (s * (τ0 - s1 / 2)) * (s * (τ0 - 3 * s1 / 2)) =
        s ^ 3 * (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2)) := by ring
    rw [e3] at b4
    have p4 : 0 < τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2) := by positivity
    calc s ^ 5 * (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2))
        = s ^ 2 * (s ^ 3 * (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2))) := by ring
      _ ≤ s1 ^ 2 * ((Smax + s ^ 2 / 2) * (Smax - s ^ 2 / 2) * (Smax - 3 * s ^ 2 / 2)) :=
          mul_le_mul b5 b4 (by positivity) (by positivity)
  · have k1 : (Smax - τ0 * s) * (3 * s ^ 2 - Smax - τ0 * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    have k2 : 0 ≤ (s1 - s) * (12 * τ0 - s - s1) := mul_nonneg (by linarith) (by linarith)
    have key : 3 * Smax / 2 - Smax ^ 2 / (2 * s ^ 2) - s ^ 2 / 8 -
        (3 * τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) =
        (Smax - τ0 * s) * (3 * s ^ 2 - Smax - τ0 * s) / (2 * s ^ 2) -
          (s1 - s) * (12 * τ0 - s - s1) / 8 := by
      field_simp; ring
    have : (Smax - τ0 * s) * (3 * s ^ 2 - Smax - τ0 * s) / (2 * s ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg k1 (by positivity)
    linarith [div_nonneg k2 (by norm_num : (0 : ℝ) ≤ 8)]

lemma exp_neg_le {x y : ℝ} (m : ℕ) (hy : 0 ≤ y) (hxy : y + m * 0.6931471808 ≤ x) :
    Real.exp (-x) ≤ 1 / (2 ^ m * (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) := by
  have hl := Real.log_two_lt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set z := x - m * Real.log 2 with hz
  have hyz : y ≤ z := by nlinarith
  have hs := Real.sum_le_exp_of_nonneg (hy.trans hyz) 4
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, Nat.factorial] at hs
  norm_num at hs
  have h1 : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp z := by
    have : y ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hy hyz 2
    have : y ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hy hyz 3
    linarith
  have h2 : Real.exp x = 2 ^ m * Real.exp z := by
    rw [hz, Real.exp_sub, Real.exp_nat_mul, Real.exp_log two_pos]
    field_simp
  have hp : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
  rw [Real.exp_neg, h2, one_div]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))

lemma inv_sqrt_two_pi_le : (√(2 * Real.pi))⁻¹ ≤ 39895 / 100000 := by
  have hpi := Real.pi_gt_d6
  have : (100000 / 39895 : ℝ) ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [inv_le_comm₀ (Real.sqrt_pos.2 (by positivity)) (by norm_num)]
  simpa using this

end Mldsa.LawG.Ad.StepP
