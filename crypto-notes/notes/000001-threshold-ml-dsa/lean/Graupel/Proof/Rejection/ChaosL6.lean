import Graupel.Proof.Rejection.ChaosGrad
import Graupel.Proof.Rejection.ChaosShift
import Graupel.Proof.Rejection.LpShift
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.L6

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma wick_sub (W : WickS ι) (p : MP ι) (v y : ι → ℝ) : wick p (y - v) = wick (transl (-v) p) y := by
  rw [W.transl, ← sub_eq_add_neg]

lemma fis_neg (A : Alg ι) (p : MP ι) : fis (-p) (-p) = fis p p := by
  rw [← neg_one_smul ℝ p, A.smul_left, A.smul_right]; ring

lemma int_sq (W : WickS ι) (p : MP ι) : ∫ y, wick p y ^ 2 ∂(gaussian ι) = fis p p := by
  simp_rw [pow_two]; exact W.inner p p

theorem shift (A : Alg ι) (W : WickS ι) (p : MP ι) (K : ℕ) (v : ι → ℝ) (hp : p.IsHomogeneous K) :
    ∫ y, wick p (y - v) ^ 2 ∂(gaussian ι) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis p p := by
  simp_rw [wick_sub W p v]
  rw [int_sq W]
  have := Shift.fis_transl A hp (-v)
  rwa [sqn_neg] at this

theorem diff (A : Alg ι) (W : WickS ι) (p : MP ι) (K : ℕ) (v : ι → ℝ) (hp : p.IsHomogeneous K) :
    ∫ y, (wick p (y - v) - wick p y) ^ 2 ∂(gaussian ι) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis (dv v p) (dv v p) := by
  have e : ∀ y, wick p (y - v) - wick p y = wick (transl (-v) p - p) y := fun y => by
    rw [W.sub, W.transl, ← sub_eq_add_neg]
  simp_rw [e]
  rw [int_sq W]
  have := Shift.fis_transl_sub A hp (-v)
  rwa [sqn_neg, dv_neg, fis_neg A] at this

theorem main (A : Alg ι) (W : WickS ι) (L : L2S ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ)
    (v : ι → ℝ) (hU : Flat U) :
    ∫ y, (FrK d U 1 k (y - v) - FrK d U 1 k y) ^ 2 ∂(gaussian ι) ≤
      sqn v * (k / Fintype.card ι) *
        min (Real.exp (sqn v * k)) (Real.exp (2 * √(sqn v * k))) * ∫ y, FrK d U 1 k y ^ 2 ∂(gaussian ι) := by
  rw [L.FrK_eq d U 1 k hU.orth, int_sq W]
  have h1 := diff A W (FP d U 1 k) k v (L.FP_hom d U 1 k)
  rw [Grad.grad_eq A L d hU k v] at h1
  refine h1.trans (le_of_eq ?_)
  ring

theorem group (A : Alg ι) (W : WickS ι) (L : L2S ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (R : Finset ℕ)
    (K : ℕ) (v : ι → ℝ) (hU : Uᵀ * U = 1) :
    ∫ y, (∑ r ∈ R, FrK d U r K (y - v)) ^ 2 ∂(gaussian ι) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) *
        ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι) := by
  have e : ∀ y, ∑ r ∈ R, FrK d U r K y = wick (∑ r ∈ R, FP d U r K) y := fun y => by
    rw [W.sum]; exact Finset.sum_congr rfl fun r _ => by rw [L.FrK_eq d U r K hU]
  have hh : (∑ r ∈ R, FP d U r K).IsHomogeneous K :=
    IsHomogeneous.sum R (fun r => FP d U r K) K fun r _ => L.FP_hom d U r K
  simp_rw [e]
  rw [int_sq W]
  exact shift A W _ K v hh

omit [DecidableEq ι] in
lemma meas_dot (v : ι → ℝ) : Measurable fun z : ι → ℝ => v ⬝ᵥ z := by
  unfold dotProduct; fun_prop

lemma tail_dot (u : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hu : 0 < u ⬝ᵥ u) :
    (gaussian ι).real {z | T ≤ u ⬝ᵥ z} ≤ Real.exp (-(T ^ 2 / (2 * (u ⬝ᵥ u)))) := by
  set s := T / (u ⬝ᵥ u) with hs
  have hs0 : 0 ≤ s := div_nonneg hT hu.le
  have e1 : ∀ z : ι → ℝ, (s • u) ⬝ᵥ z = s * (u ⬝ᵥ z) := fun z => by
    rw [smul_dotProduct, smul_eq_mul]
  have hint : Integrable (fun z => Real.exp (s * (u ⬝ᵥ z))) (gaussian ι) := by
    have := LpShift.integrable_exp (ι := ι) (s • u)
    simp_rw [e1] at this
    exact this
  have h := measure_ge_le_exp_mul_mgf (μ := gaussian ι) (X := fun z => u ⬝ᵥ z) T hs0 hint
  have hm : mgf (fun z => u ⬝ᵥ z) (gaussian ι) s = Real.exp (s * (s * (u ⬝ᵥ u)) / 2) := by
    have := LpShift.integral_exp (ι := ι) (s • u)
    simp_rw [e1] at this
    rw [dotProduct_smul, smul_eq_mul] at this
    rw [mgf, this]
  rw [hm, ← Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have hu' := hu.ne'
  rw [hs]; field_simp; ring

theorem mass (B : Set (ι → ℝ)) (v : ι → ℝ) (x : ℝ) (hB : MeasurableSet B) (hx : 0 ≤ x) :
    (gaussian ι).real {y | y - v ∈ B} ≤
             Real.exp (√(sqn v) * √(2 * x) + sqn v / 2) * (gaussian ι).real B + Real.exp (-x) := by
  have hsq : sqn v = v ⬝ᵥ v := by simp [sqn, dotProduct, pow_two]
  have hs0 : 0 ≤ sqn v := sqn_nonneg v
  set T := √(sqn v) * √(2 * x) with hT
  have hT0 : 0 ≤ T := by positivity
  set M := Real.exp (T + sqn v / 2) with hM
  set C : Set (ι → ℝ) := {z | T + sqn v < -(v ⬝ᵥ z)} with hC
  have hCm : MeasurableSet C := measurableSet_lt measurable_const (meas_dot v).neg
  have hlr : Integrable (lr (-v)) (gaussian ι) :=
    memLp_one_iff_integrable.1 (LpShift.allMom_lr (-v) 1 ENNReal.one_ne_top)
  have ind : ∀ (S : Set (ι → ℝ)) (z : ι → ℝ), lr (-v) z * S.indicator 1 z = S.indicator (lr (-v)) z := by
    intro S z; by_cases h : z ∈ S <;> simp [h]
  have e1 : (gaussian ι).real {y | y - v ∈ B} = ∫ z, B.indicator (lr (-v)) z ∂(gaussian ι) := by
    have hpre : {y : ι → ℝ | y - v ∈ B} = (fun z => z + -v) ⁻¹' B := by
      ext y; simp [sub_eq_add_neg]
    rw [hpre, ← integral_indicator_one ((measurable_add_const (-v)) hB)]
    simp_rw [← ind]
    rw [LpShift.integral_lr_mul (-v) (measurable_one.indicator hB)]
    congr 1
  have e2 : ∫ z, C.indicator (lr (-v)) z ∂(gaussian ι) = (gaussian ι).real {z | T < -(v ⬝ᵥ z)} := by
    simp_rw [← ind]
    rw [LpShift.integral_lr_mul (-v) (measurable_one.indicator hCm)]
    have hpre : {z : ι → ℝ | T < -(v ⬝ᵥ z)} = (fun z => z + -v) ⁻¹' C := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hC, dotProduct_add, dotProduct_neg]
      rw [hsq]; constructor <;> intro h <;> linarith
    rw [hpre, ← integral_indicator_one ((measurable_add_const (-v)) hCm)]
    congr 1
  have hpt : ∀ z, B.indicator (lr (-v)) z ≤ M * B.indicator 1 z + C.indicator (lr (-v)) z := by
    intro z
    have hl : 0 ≤ lr (-v) z := (LpShift.lr_pos _ _).le
    by_cases hzC : z ∈ C
    · have h1 : 0 ≤ M * B.indicator 1 z := by
        have : (0 : ℝ) ≤ B.indicator 1 z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
        positivity
      have h2 : B.indicator (lr (-v)) z ≤ lr (-v) z := by
        by_cases hzB : z ∈ B <;> simp [hzB, hl]
      rw [Set.indicator_of_mem hzC]; linarith
    · rw [Set.indicator_of_notMem hzC, add_zero]
      have hle : lr (-v) z ≤ M := by
        rw [hM, lr]
        apply Real.exp_le_exp.mpr
        simp only [hC, Set.mem_setOf_eq, not_lt] at hzC
        rw [neg_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg, ← hsq]
        linarith
      by_cases hzB : z ∈ B <;> simp [hzB, hle]
  have hB1 : Integrable (B.indicator (1 : (ι → ℝ) → ℝ)) (gaussian ι) := (integrable_const 1).indicator hB
  have hint : ∫ z, B.indicator (lr (-v)) z ∂(gaussian ι) ≤
      M * (gaussian ι).real B + ∫ z, C.indicator (lr (-v)) z ∂(gaussian ι) := by
    have hg : Integrable (fun z => M * B.indicator 1 z + C.indicator (lr (-v)) z) (gaussian ι) :=
      (hB1.const_mul M).add (hlr.indicator hCm)
    have e3 : ∫ z, (M * B.indicator 1 z + C.indicator (lr (-v)) z) ∂(gaussian ι) =
        ∫ z, M * B.indicator 1 z ∂(gaussian ι) + ∫ z, C.indicator (lr (-v)) z ∂(gaussian ι) :=
      integral_add (hB1.const_mul M) (hlr.indicator hCm)
    refine (integral_mono (hlr.indicator hB) hg hpt).trans (le_of_eq ?_)
    rw [e3, integral_const_mul, integral_indicator_one hB]
  rw [e1]
  refine hint.trans ?_
  rw [e2]
  gcongr
  by_cases hv : sqn v = 0
  · have hv0 : v = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hv i (mem_univ i)
      simpa using this
    have hT0' : T = 0 := by rw [hT, hv]; simp
    have : {z : ι → ℝ | T < -(v ⬝ᵥ z)} = ∅ := by
      ext z; simp [hv0, hT0']
    rw [this, measureReal_empty]; positivity
  · have hpos : 0 < (-v) ⬝ᵥ (-v) := by
      rw [neg_dotProduct, dotProduct_neg, neg_neg, ← hsq]; exact lt_of_le_of_ne hs0 (Ne.symm hv)
    have hsub : {z : ι → ℝ | T < -(v ⬝ᵥ z)} ⊆ {z | T ≤ (-v) ⬝ᵥ z} := by
      intro z hz; simp only [Set.mem_setOf_eq, neg_dotProduct] at hz ⊢; exact hz.le
    refine (measureReal_mono hsub).trans ((tail_dot (-v) hT0 hpos).trans (le_of_eq ?_))
    congr 1
    rw [neg_dotProduct, dotProduct_neg, neg_neg, ← hsq, hT, mul_pow, Real.sq_sqrt hs0,
      Real.sq_sqrt (by positivity), mul_comm 2 (sqn v), mul_div_mul_left _ _ hv]
    ring

end Mldsa.LawG.L6

namespace Mldsa.LawG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem l6S (A : Alg ι) (W : WickS ι) (L : L2S ι) : L6S ι where
  shift := fun p K v hp => L6.shift A W p K v hp
  diff := fun p K v hp => L6.diff A W p K v hp
  grad := fun d U k v hU => Grad.grad_eq A L d hU k v
  main := fun d U k v hU => L6.main A W L d U k v hU
  group := fun d U R K v hU => L6.group A W L d U R K v hU
  mass := fun B v x hB hx => L6.mass B v x hB hx

end Mldsa.LawG
