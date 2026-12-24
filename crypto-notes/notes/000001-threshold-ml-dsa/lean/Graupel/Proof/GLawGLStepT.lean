import Graupel.Proof.GLawGLStepBase
import Graupel.Proof.GLawGLStepE
import Graupel.Proof.Rejection.AdStepT
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP
open Mldsa.LawG.Ad Mldsa.LawG.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {U : Type} {Y : Layout ι J}

lemma dep_add {T : Finset ι} {f g : (ι → ℝ) → ℝ} (hf : Reads T f) (hg : Reads T g) : Reads T fun y => f y + g y :=
  fun y y' h => by show f y + g y = f y' + g y'; rw [hf y y' h, hg y y' h]

lemma dep_sum {T : Finset ι} {κ : Type} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ} (hf : ∀ i ∈ s, Reads T (f i)) :
    Reads T fun y => ∑ i ∈ s, f i y :=
  fun y y' h => sum_congr rfl fun i hi => hf i hi y y' h

lemma dep_mul {T : Finset ι} {f g : (ι → ℝ) → ℝ} (hf : Reads T f) (hg : Reads T g) : Reads T fun y => f y * g y :=
  fun y y' h => by show f y * g y = f y' * g y'; rw [hf y y' h, hg y y' h]

lemma dep_const {T : Finset ι} (c : ℝ) : Reads T fun _ : ι → ℝ => c := fun _ _ _ => rfl

lemma test_add {j : J} {Φ1 Φ2 : (ι → ℝ) → ℝ} {a1 b1 a2 b2 : ℝ} (h1 : Test Y j Φ1 a1 b1)
    (h2 : Test Y j Φ2 a2 b2) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    Test Y j (fun y => Φ1 y + Φ2 y) (a1 + a2) (b1 + b2) where
  tame := h1.tame.add h2.tame
  nonneg y := add_nonneg (h1.nonneg y) (h2.nonneg y)
  dep := dep_add h1.dep h2.dep
  mean := by
    rw [integral_add h1.tame.integrable h2.tame.integrable]; exact add_le_add h1.mean h2.mean
  m2_nonneg := by linarith
  l2 := l2_add h1.tame h2.tame hb1 hb2 h1.l2 h2.l2

lemma test_mono {j : J} {Φ : (ι → ℝ) → ℝ} {a b a' b' : ℝ} (h : Test Y j Φ a b) (ha : a ≤ a')
    (hb : b ≤ b') : Test Y j Φ a' b' where
  tame := h.tame
  nonneg := h.nonneg
  dep := h.dep
  mean := h.mean.trans ha
  m2_nonneg := h.m2_nonneg.trans hb
  l2 := h.l2.trans (pow_le_pow_left₀ h.m2_nonneg hb 2)

lemma l2_wl {κ : Type} (T : Finset κ) (c θ : κ → ℝ) (hc : ∀ i ∈ T, 0 < c i) (u : ι → ℝ) :
    ∫ y, (∑ i ∈ T, c i * wl (θ i • u) y) ^ 2 ∂(gaussian ι) ≤
      (∑ i ∈ T, c i * Real.exp (θ i ^ 2 * normSq u / 2)) ^ 2 :=
  l2_sum T (fun i _ => (tame_wl _).const_mul _) (fun i hi => by have := hc i hi; positivity)
    fun i hi => by
      have e : (fun y => (c i * wl (θ i • u) y) ^ 2) = fun y => c i ^ 2 * wl (θ i • u) y ^ 2 := by
        funext y; ring
      rw [e, integral_const_mul, int_wl_sq, Clip.sq_smul, mul_pow, ← Real.exp_nat_mul]
      refine le_of_eq ?_
      congr 2; push_cast; ring

variable (B : Acts Y U) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (j : J) (b : U)
include h0 h1

lemma exp_test {κ : Type} (T : Finset κ) (k θ : κ → ℝ) (hk : ∀ i ∈ T, 0 < k i) :
    Test Y j (fun y => ∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
        wl (θ i • B.vt ρ j b) y)
      (∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2))
      (∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
        Real.exp (θ i ^ 2 * normSq (B.vt ρ j b) / 2)) ∧
    ∀ x, ∑ i ∈ T, k i * Real.exp (θ i * B.S ρ j b x) =
      smooth ρ (fun y => ∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
            wl (θ i • B.vt ρ j b) y) x := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  set u := B.vt ρ j b
  have hu : ∀ i, i ∉ Y.I j → u i = 0 := fun i hi => Upd.vt_supp B ρ j b hi
  set C : κ → ℝ := fun i => k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq u) / 2)
  have hC : ∀ i ∈ T, 0 < C i := fun i hi => mul_pos (hk i hi) (Real.exp_pos _)
  have tT : ∀ i ∈ T, Tame fun y => C i * wl (θ i • u) y := fun i _ => (tame_wl _).const_mul _
  refine ⟨⟨Tame.sum T tT, fun y => sum_nonneg fun i hi => (mul_pos (hC i hi) (wl_pos_fn _ _)).le,
    dep_sum T fun i _ => dep_mul (dep_const _) (Upd.dep_wl (supp_smul hu (θ i))), ?_,
    sum_nonneg fun i hi => by have := hC i hi; positivity, ?_⟩, fun x => ?_⟩
  · rw [integral_finset_sum T fun i hi => (tT i hi).integrable]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [integral_const_mul, int_wl, mul_one]
  · have := l2_wl T C θ hC u
    refine this.trans (le_of_eq ?_)
    congr 1
  · rw [sm_sum T tT ρ x]
    refine sum_congr rfl fun i _ => ?_
    rw [sm_const_mul, exp_kS B h0 hρ2 j b (θ i) x]
    ring

lemma poly_test {κ : Type} (T : Finset κ) (hT : T.Nonempty) (k θ : κ → ℝ) (hk : ∀ i ∈ T, 0 < k i)
    {t : ℝ} (ht : 0 < t) :
    Test Y j (fun y => ∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
        (wl (θ i • B.vt ρ j b) y * (-(y ⬝ᵥ B.vt ρ j b) - θ i * (1 - ρ ^ 2) * normSq (B.vt ρ j b)) ^ 2))
      (∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
        ((θ i * ρ ^ 2 * normSq (B.vt ρ j b)) ^ 2 + normSq (B.vt ρ j b)))
      (∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) * 2 / t ^ 2 *
        (Real.exp (-(t * (θ i * (1 - ρ ^ 2) * normSq (B.vt ρ j b))) +
            ((θ i + t) ^ 2 - θ i ^ 2) * normSq (B.vt ρ j b) / 2) *
            Real.exp ((θ i + t) ^ 2 * normSq (B.vt ρ j b) / 2) +
          Real.exp (t * (θ i * (1 - ρ ^ 2) * normSq (B.vt ρ j b)) +
            ((θ i - t) ^ 2 - θ i ^ 2) * normSq (B.vt ρ j b) / 2) *
            Real.exp ((θ i - t) ^ 2 * normSq (B.vt ρ j b) / 2))) ∧
    ∀ x, ∑ i ∈ T, k i * Real.exp (θ i * B.S ρ j b x) * (x ⬝ᵥ B.vt ρ j b) ^ 2 ≤
      smooth ρ (fun y => ∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
            (wl (θ i • B.vt ρ j b) y * (-(y ⬝ᵥ B.vt ρ j b) - θ i * (1 - ρ ^ 2) * normSq (B.vt ρ j b)) ^ 2)) x := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hφ : 0 ≤ 1 - ρ ^ 2 := by linarith
  set u := B.vt ρ j b with hu_def
  have hu : ∀ i, i ∉ Y.I j → u i = 0 := fun i hi => Upd.vt_supp B ρ j b hi
  have hq0 : 0 ≤ normSq u := by unfold normSq; positivity
  have usq : u ⬝ᵥ u = normSq u := by unfold normSq dotProduct; simp [pow_two]
  set C : κ → ℝ := fun i => k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq u) / 2) with hCd
  have hC : ∀ i ∈ T, 0 < C i := fun i hi => mul_pos (hk i hi) (Real.exp_pos _)
  have tL : Tame fun y : ι → ℝ => y ⬝ᵥ u := by
    refine Tame.mk (Clip.cw_meas_dot u) (∑ i, |u i|) 1 fun y => ?_
    have h1 : |y ⬝ᵥ u| ≤ (∑ i, |u i|) * TameP.l1 y := by
      unfold dotProduct TameP.l1
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _)
        (mem_univ i)) (abs_nonneg _)
    have h2 : TameP.l1 y ≤ Real.exp (1 * TameP.l1 y) := by
      rw [one_mul]; linarith [Real.add_one_le_exp (TameP.l1 y)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sum_nonneg fun _ _ => abs_nonneg _))
  have tP : ∀ i, Tame fun y => wl (θ i • u) y * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2 :=
    fun i => (tame_wl _).mul ((tL.neg.sub (Tame.const _)).pow 2)
  have tT : ∀ i ∈ T, Tame fun y => C i * (wl (θ i • u) y * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2) :=
    fun i _ => (tP i).const_mul _
  have hmean : ∀ i, ∫ y, wl (θ i • u) y * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2 ∂(gaussian ι) =
      (θ i * ρ ^ 2 * normSq u) ^ 2 + normSq u := fun i => by
    have hm : Measurable fun z : ι → ℝ => (-(z ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2 :=
      ((Clip.cw_meas_dot u).neg.sub measurable_const).pow_const 2
    rw [int_wl_mul _ hm]
    have e : ∀ z : ι → ℝ, (-((z - θ i • u) ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2 =
        (θ i * ρ ^ 2 * normSq u - 1 * (z ⬝ᵥ u)) ^ 2 := fun z => by
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, usq]; ring
    simp_rw [e]
    rw [Clip.integral_dot u (f := fun t => (θ i * ρ ^ 2 * normSq u - 1 * t) ^ 2) (by fun_prop), gauss_sq,
      Real.coe_toNNReal _ hq0]
    ring
  have hsq : ∀ x : ℝ, x ^ 2 ≤ 2 * (Real.exp (t * x) + Real.exp (-(t * x))) / t ^ 2 := fun x => by
    rw [le_div_iff₀ (by positivity)]
    have key : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ 2 * (Real.exp a + Real.exp (-a)) := fun a ha => by
      have := Real.quadratic_le_exp_of_nonneg ha
      nlinarith [Real.exp_pos (-a)]
    rcases le_total 0 (t * x) with h | h
    · have := key (t * x) h; nlinarith
    · have := key (-(t * x)) (by linarith); rw [neg_neg] at this; nlinarith
  have tilt : ∀ (θ' t' c' : ℝ) (y : ι → ℝ), wl (θ' • u) y * Real.exp (t' * (-(y ⬝ᵥ u) - c')) =
      Real.exp (-(t' * c') + ((θ' + t') ^ 2 - θ' ^ 2) * normSq u / 2) * wl ((θ' + t') • u) y := by
    intro θ' t' c' y
    unfold wl
    rw [← Real.exp_add, ← Real.exp_add, Clip.sq_smul, Clip.sq_smul]
    congr 1
    simp only [dotProduct_smul, smul_eq_mul]
    ring
  set Ap : κ → ℝ := fun i => Real.exp (-(t * (θ i * (1 - ρ ^ 2) * normSq u)) + ((θ i + t) ^ 2 - θ i ^ 2) * normSq u / 2)
  set Am : κ → ℝ := fun i => Real.exp (t * (θ i * (1 - ρ ^ 2) * normSq u) + ((θ i - t) ^ 2 - θ i ^ 2) * normSq u / 2)
  set Φ : (ι → ℝ) → ℝ := fun y => ∑ i ∈ T, C i *
    (wl (θ i • u) y * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2) with hΦd
  set Φe : (ι → ℝ) → ℝ := fun y => (∑ i ∈ T, C i * 2 / t ^ 2 * Ap i * wl ((θ i + t) • u) y) +
    ∑ i ∈ T, C i * 2 / t ^ 2 * Am i * wl ((θ i - t) • u) y with hΦe
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => sum_nonneg fun i hi =>
    mul_nonneg (hC i hi).le (mul_nonneg (wl_pos_fn _ _).le (sq_nonneg _))
  have hΦle : ∀ y, Φ y ≤ Φe y := fun y => by
    simp only [hΦd, hΦe, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h1 := hsq (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u)
    have h2 := mul_le_mul_of_nonneg_left h1 (wl_pos_fn (θ i • u) y).le
    have e1 := tilt (θ i) t (θ i * (1 - ρ ^ 2) * normSq u) y
    have e2 := tilt (θ i) (-t) (θ i * (1 - ρ ^ 2) * normSq u) y
    have e1' : wl (θ i • u) y * Real.exp (t * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u)) =
        Ap i * wl ((θ i + t) • u) y := e1
    have e2' : wl (θ i • u) y * Real.exp (-(t * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u))) =
        Am i * wl ((θ i - t) • u) y := by
      rw [← neg_mul, e2, sub_eq_add_neg (θ i) t]
      congr 1
      simp only [Am]
      congr 1
      ring
    have e3 : wl (θ i • u) y * (2 * (Real.exp (t * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u)) +
        Real.exp (-(t * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u)))) / t ^ 2) =
        2 / t ^ 2 * (Ap i * wl ((θ i + t) • u) y + Am i * wl ((θ i - t) • u) y) := by
      rw [← e1', ← e2']
      ring
    rw [e3] at h2
    have := mul_le_mul_of_nonneg_left h2 (hC i hi).le
    calc C i * (wl (θ i • u) y * (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2) ≤
        C i * (2 / t ^ 2 * (Ap i * wl ((θ i + t) • u) y + Am i * wl ((θ i - t) • u) y)) := this
      _ = _ := by ring
  have tΦ : Tame Φ := Tame.sum T tT
  have tΦe : Tame Φe := (Tame.sum T fun i _ => (tame_wl _).const_mul _).add
    (Tame.sum T fun i _ => (tame_wl _).const_mul _)
  have hp : ∀ i ∈ T, 0 < C i * 2 / t ^ 2 * Ap i := fun i hi => by
    have := hC i hi; positivity
  have hm' : ∀ i ∈ T, 0 < C i * 2 / t ^ 2 * Am i := fun i hi => by
    have := hC i hi; positivity
  have l2a := l2_wl T (fun i => C i * 2 / t ^ 2 * Ap i) (fun i => θ i + t) hp u
  have l2b := l2_wl T (fun i => C i * 2 / t ^ 2 * Am i) (fun i => θ i - t) hm' u
  have pa : 0 < ∑ i ∈ T, C i * 2 / t ^ 2 * Ap i * Real.exp ((θ i + t) ^ 2 * normSq u / 2) :=
    sum_pos (fun i hi => mul_pos (hp i hi) (Real.exp_pos _)) hT
  have pb : 0 < ∑ i ∈ T, C i * 2 / t ^ 2 * Am i * Real.exp ((θ i - t) ^ 2 * normSq u / 2) :=
    sum_pos (fun i hi => mul_pos (hm' i hi) (Real.exp_pos _)) hT
  have l2e := l2_add (Tame.sum T fun i _ => (tame_wl _).const_mul _)
    (Tame.sum T fun i _ => (tame_wl _).const_mul _) pa pb l2a l2b
  refine ⟨⟨tΦ, hΦ0, dep_sum T fun i _ => dep_mul (dep_const _) (dep_mul (Upd.dep_wl (supp_smul hu (θ i)))
      fun y y' h => by
        show (-(y ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2 = (-(y' ⬝ᵥ u) - θ i * (1 - ρ ^ 2) * normSq u) ^ 2
        rw [Upd.dot_eq_of_agree fun a ha => h a (by by_contra hc; exact ha (hu a hc))]), ?_, ?_, ?_⟩,
    fun x => ?_⟩
  · rw [integral_finset_sum T fun i hi => (tT i hi).integrable]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [integral_const_mul, hmean]
  · exact le_of_lt (lt_of_lt_of_le (add_pos pa pb) (le_of_eq (by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; simp only [Ap, Am]; ring)))
  · have i1 : Integrable (fun y => Φ y ^ 2) (gaussian ι) := (tΦ.pow 2).integrable
    have i2 : Integrable (fun y => Φe y ^ 2) (gaussian ι) := (tΦe.pow 2).integrable
    refine (integral_mono i1 i2 fun y => pow_le_pow_left₀ (hΦ0 y) (hΦle y) 2).trans (l2e.trans ?_)
    refine le_of_eq ?_
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Ap, Am]
    ring
  · rw [sm_sum T tT ρ x]
    refine sum_le_sum fun i hi => ?_
    rw [sm_const_mul, sm_wl_poly h0 h1, exp_kS B h0 hρ2 j b (θ i) x]
    have hs := sm_nonneg (fun y => (wl_pos_fn (θ i • u) y).le) ρ x
    have : 0 ≤ (1 - ρ ^ 2) * normSq u := mul_nonneg hφ hq0
    have hk0 := (hk i hi).le
    simp only [C]
    nlinarith [mul_nonneg (mul_nonneg hk0 (Real.exp_pos (θ i * (θ i - 1) * (ρ ^ 2 * normSq u) / 2)).le)
      (mul_nonneg hs this)]

end Mldsa.LawG.Lb.LStepP
