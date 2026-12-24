import Mathlib
/-! # Real and discrete Gaussians, and randomized rounding -/

section
open MeasureTheory ProbabilityTheory Matrix
namespace AdaptiveHints.Proof

/-- Real vectors with the Euclidean norm. -/
abbrev E (ι : Type) := EuclideanSpace ℝ ι

/-- The Gaussian with mean `μ` and covariance `S`. -/
noncomputable abbrev N {ι : Type} [Fintype ι] [DecidableEq ι] (μ : E ι) (S : Matrix ι ι ℝ) :
    Measure (E ι) := multivariateGaussian μ S

/-- The product of a matrix and a vector. -/
noncomputable def mv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) : E ι →L[ℝ] E κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

lemma mv_apply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) (i : κ) : mv M x i = ∑ j, M i j * x j := rfl

/-- A map to matrices with measurable entries. -/
def MeasM {H ι κ : Type} [MeasurableSpace H] (S : H → Matrix ι κ ℝ) : Prop :=
  ∀ i j, Measurable fun h => S h i j

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix Real
namespace AdaptiveHints.Proof

/-- `exp(-x² / 2s²)`. -/
noncomputable def rho (s x : ℝ) : ℝ := rexp (-x ^ 2 / (2 * s ^ 2))

/-- The sum of `rho s (j - u)` over all integers `j`. -/
noncomputable def theta (s u : ℝ) : ℝ := ∑' j : ℤ, rho s ((j : ℝ) - u)

lemma rho_pos (s x : ℝ) : 0 < rho s x := Real.exp_pos _

lemma summable_rho {s : ℝ} (hs : 0 < s) (u : ℝ) : Summable fun j : ℤ => rho s ((j : ℝ) - u) := by
  have hc : -(1 / (4 * s ^ 2)) < 0 := by
    have : 0 < 1 / (4 * s ^ 2) := by positivity
    linarith
  have key : ∀ x : ℝ, rho s (x - u) ≤ rexp (u ^ 2 / (2 * s ^ 2)) * rexp (-(1 / (4 * s ^ 2)) * x ^ 2) := by
    intro x
    unfold rho
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 : 0 < 4 * s ^ 2 := by positivity
    have : -(x - u) ^ 2 / (2 * s ^ 2) - (u ^ 2 / (2 * s ^ 2) + -(1 / (4 * s ^ 2)) * x ^ 2)
        = -((x - 2 * u) ^ 2) / (4 * s ^ 2) := by field_simp; ring
    have h5 : -((x - 2 * u) ^ 2) / (4 * s ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 2 * u)]) h4.le
    linarith
  have hN : Summable fun n : ℕ => rexp (-(1 / (4 * s ^ 2)) * (n : ℝ) ^ 2) :=
    Real.summable_exp_nat_mul_of_ge hc (f := fun j : ℕ => (j : ℝ) ^ 2) fun i => by
      have : i ≤ i ^ 2 := Nat.le_self_pow (by norm_num) i
      exact_mod_cast this
  have hZ : Summable fun n : ℤ => rexp (-(1 / (4 * s ^ 2)) * (n : ℝ) ^ 2) := by
    apply Summable.of_nat_of_neg
    · simpa using hN
    · simpa using hN
  exact Summable.of_nonneg_of_le (fun j => (rho_pos _ _).le) (fun j => key j) (hZ.mul_left _)

lemma theta_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < theta s u :=
  (summable_rho hs u).tsum_pos (fun j => (rho_pos _ _).le) 0 (rho_pos _ _)

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mass at `j` of the discrete Gaussian of width `s` and centre `u`. -/
noncomputable def dpm (s u : ℝ) (j : ℤ) : ℝ := rho s ((j : ℝ) - u) / theta s u

/-- The discrete Gaussian on the integers. -/
noncomputable def D1 (s u : ℝ) : Measure ℤ :=
  Measure.count.withDensity fun j => ENNReal.ofReal (dpm s u j)

instance (s u : ℝ) : SigmaFinite (D1 s u) := by unfold D1; infer_instance

lemma theta_nonneg (s u : ℝ) : 0 ≤ theta s u := tsum_nonneg fun _ => (rho_pos _ _).le

lemma dpm_nonneg (s u : ℝ) (j : ℤ) : 0 ≤ dpm s u j :=
  div_nonneg (rho_pos _ _).le (theta_nonneg _ _)

lemma D1_singleton (s u : ℝ) (j : ℤ) : D1 s u {j} = ENNReal.ofReal (dpm s u j) := by
  unfold D1
  rw [withDensity_apply _ (measurableSet_singleton j), lintegral_singleton]
  simp

lemma isProbabilityMeasure_D1 {s : ℝ} (hs : 0 < s) (u : ℝ) : IsProbabilityMeasure (D1 s u) := by
  constructor
  unfold D1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (dpm_nonneg s u) ((summable_rho hs u).div_const _)]
  unfold dpm
  rw [tsum_div_const]
  change ENNReal.ofReal (theta s u / theta s u) = 1
  rw [div_self (theta_pos hs u).ne', ENNReal.ofReal_one]

/-- The discrete Gaussian on integer vectors, with a width for each coefficient. -/
noncomputable def D (s : ι → ℝ) (μ : ι → ℝ) : Measure (ι → ℤ) := Measure.pi fun i => D1 (s i) (μ i)

lemma isProbabilityMeasure_D {s : ι → ℝ} (hs : ∀ i, 0 < s i) (μ : ι → ℝ) :
    IsProbabilityMeasure (D s μ) := by
  have := fun i => isProbabilityMeasure_D1 (hs i) (μ i)
  unfold D; infer_instance

lemma D_singleton (s μ : ι → ℝ) (z : ι → ℤ) :
    D s μ {z} = ENNReal.ofReal (∏ i, dpm (s i) (μ i) (z i)) := by
  unfold D
  rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _]
  simp only [D1_singleton]

lemma measurable_theta (s : ℝ) : Measurable (theta s) := by
  unfold theta rho
  exact Measurable.tsum fun j => by fun_prop

lemma measurable_dpm (s : ℝ) (j : ℤ) : Measurable fun u => dpm s u j := by
  unfold dpm rho
  exact Measurable.div (by fun_prop) (measurable_theta s)

lemma measurable_D (s : ι → ℝ) : Measurable (D s) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp_rw [← Measure.tsum_indicator_apply_singleton _ t ht]
  refine Measurable.tsum fun z => ?_
  by_cases hz : z ∈ t
  · simp only [Set.indicator_of_mem hz, D_singleton]
    exact ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (measurable_pi_apply i))
  · simp only [Set.indicator_of_notMem hz]; exact measurable_const

/-- Randomized rounding: a discrete Gaussian of width `α` around the input. -/
noncomputable def RR (α : ℝ) : Kernel (E ι) (ι → ℤ) where
  toFun u := D (fun _ => α) u.ofLp
  measurable' := (measurable_D _).comp (by fun_prop)

lemma isMarkovKernel_RR {α : ℝ} (hα : 0 < α) : IsMarkovKernel (RR (ι := ι) α) :=
  ⟨fun u => isProbabilityMeasure_D (fun _ => hα) u.ofLp⟩

/-- The variance `s²`. -/
noncomputable def sq0 (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩

/-- Independent real Gaussians with the means `μ` and the widths `s`. -/
noncomputable def Gd (μ s : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (μ i) (sq0 (s i))

instance (μ s : ι → ℝ) : IsProbabilityMeasure (Gd μ s) := by unfold Gd; infer_instance

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
namespace AdaptiveHints.Proof
variable {H H' : Type} [MeasurableSpace H] [MeasurableSpace H'] {ι κ ν : Type}
namespace MeasM

theorem const (M : Matrix ι κ ℝ) : MeasM (fun _ : H => M) := fun _ _ => measurable_const

theorem sub {S T : H → Matrix ι κ ℝ} (hS : MeasM S) (hT : MeasM T) :
    MeasM (fun h => S h - T h) := fun i j => (hS i j).sub (hT i j)

theorem transpose {S : H → Matrix ι κ ℝ} (hS : MeasM S) : MeasM (fun h => (S h)ᵀ) :=
  fun i j => hS j i

theorem mul [Fintype κ] {S : H → Matrix ι κ ℝ} {T : H → Matrix κ ν ℝ} (hS : MeasM S)
    (hT : MeasM T) : MeasM (fun h => S h * T h) := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hS i k).mul (hT k j)

theorem comp {S : H → Matrix ι κ ℝ} (hS : MeasM S) {f : H' → H} (hf : Measurable f) :
    MeasM (fun h => S (f h)) := fun i j => (hS i j).comp hf

theorem measurable_pi {S : H → Matrix ι κ ℝ} (hS : MeasM S) :
    Measurable (fun h => (fun i j => S h i j : ι → κ → ℝ)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => hS i j

theorem measurable_cont [Fintype ι] [Fintype κ] {S : H → Matrix ι κ ℝ} (hS : MeasM S)
    {f : Matrix ι κ ℝ → ℝ} (hf : Continuous f) : Measurable (fun h => f (S h)) := by
  have hf' : Continuous (fun A : ι → κ → ℝ => f (Matrix.of A)) := hf
  exact hf'.measurable.comp hS.measurable_pi

variable [Fintype ι] [DecidableEq ι]

theorem det {S : H → Matrix ι ι ℝ} (hS : MeasM S) : Measurable (fun h => (S h).det) :=
  hS.measurable_cont (continuous_id.matrix_det)

theorem inv {S : H → Matrix ι ι ℝ} (hS : MeasM S) : MeasM (fun h => (S h)⁻¹) := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine hS.det.inv.mul ?_
  exact hS.measurable_cont (f := fun A => A.adjugate i j)
    ((continuous_id.matrix_adjugate).matrix_elem i j)

end MeasM
section
variable [Fintype ι]

theorem isClosed_posSemidef : IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
  have : {A : Matrix ι ι ℝ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : ι → ℝ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_setOf_eq, posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff,
      Set.mem_iInter, IsHermitian]
  rw [this]
  refine (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
open scoped MatrixOrder

open scoped Matrix.Norms.L2Operator in
theorem continuousOn_sqrt_psd [DecidableEq ι] :
    ContinuousOn (fun A : Matrix ι ι ℝ => CFC.sqrt A) {A | A.PosSemidef} := by
  have := CFC.continuousOn_sqrt (A := Matrix ι ι ℝ)
  simpa only [Matrix.nonneg_iff_posSemidef] using this

theorem sqrt_of_not_psd [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ¬ A.PosSemidef) :
    CFC.sqrt A = 0 := by
  rw [CFC.sqrt, cfcₙ_apply_of_not_predicate]
  change ¬ (A - 0).PosSemidef
  simpa

theorem MeasM.sqrt [DecidableEq ι] {S : H → Matrix ι ι ℝ} (hS : MeasM S) :
    MeasM (fun h => CFC.sqrt (S h)) := fun i j => by
  classical
  let K : Set (ι → ι → ℝ) := {A | (Matrix.of A).PosSemidef}
  have hK : IsClosed K := isClosed_posSemidef
  have hc : ContinuousOn (fun A : ι → ι → ℝ => CFC.sqrt (Matrix.of A) i j) K := by
    have h1 : ContinuousOn (fun A : Matrix ι ι ℝ => CFC.sqrt A i j) {A | A.PosSemidef} :=
      (continuous_id.matrix_elem i j).comp_continuousOn continuousOn_sqrt_psd
    exact h1
  have hm : Measurable (K.piecewise (fun A : ι → ι → ℝ => CFC.sqrt (Matrix.of A) i j)
      (fun _ => (0 : ℝ))) :=
    hc.measurable_piecewise continuousOn_const hK.measurableSet
  have heq : (fun h => CFC.sqrt (S h) i j) =
      (K.piecewise (fun A : ι → ι → ℝ => CFC.sqrt (Matrix.of A) i j) (fun _ => (0 : ℝ))) ∘
        (fun h => (fun i j => S h i j : ι → ι → ℝ)) := by
    funext h
    by_cases hh : (S h).PosSemidef
    · have : (fun i j => S h i j : ι → ι → ℝ) ∈ K := hh
      simp only [Function.comp, Set.piecewise_eq_of_mem _ _ _ this]
      rfl
    · have : (fun i j => S h i j : ι → ι → ℝ) ∉ K := hh
      simp only [Function.comp, Set.piecewise_eq_of_notMem _ _ _ this, sqrt_of_not_psd hh,
        Matrix.zero_apply]
  rw [heq]
  exact hm.comp hS.measurable_pi

end

theorem measurable_E_of_coord [Fintype κ] {y : H → E κ} (hy : ∀ i, Measurable fun h => y h i) :
    Measurable y := by
  have : y = (fun v : κ → ℝ => (WithLp.toLp 2 v : E κ)) ∘ fun h i => y h i := rfl
  rw [this]
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval hy)

theorem measurable_coord [Fintype ι] {x : H → E ι} (hx : Measurable x) (j : ι) :
    Measurable fun h => x h j :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hx)

theorem measurable_mv [Fintype ι] [Fintype κ] [DecidableEq ι] {M : H → Matrix κ ι ℝ}
    {x : H → E ι} (hM : MeasM M) (hx : Measurable x) : Measurable fun h => mv (M h) (x h) := by
  refine measurable_E_of_coord fun i => ?_
  simp only [mv_apply]
  exact Finset.measurable_sum _ fun j _ => (hM i j).mul (measurable_coord hx j)

section
variable [Fintype ι] [DecidableEq ι]
open scoped MatrixOrder

theorem N_eq_map (μ : E ι) (S : Matrix ι ι ℝ) :
    N μ S = (stdGaussian (E ι)).map (fun x => μ + mv (CFC.sqrt S) x) := rfl

/-- The Gaussian whose mean and covariance depend on a state. -/
noncomputable def gaussK {H ι : Type} [MeasurableSpace H] [Fintype ι] [DecidableEq ι]
    (m : H → E ι) (S : H → Matrix ι ι ℝ) (hm : Measurable m) (hS : MeasM S) : Kernel H (E ι) where
  toFun h := N (m h) (S h)
  measurable' := by
    have hf : Measurable fun p : H × E ι => m p.1 + mv (CFC.sqrt (S p.1)) p.2 :=
      (hm.comp measurable_fst).add (measurable_mv (hS.sqrt.comp measurable_fst) measurable_snd)
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have : (fun h => N (m h) (S h) s) = fun h => stdGaussian (E ι)
        (Prod.mk h ⁻¹' ((fun p : H × E ι => m p.1 + mv (CFC.sqrt (S p.1)) p.2) ⁻¹' s)) := by
      funext h
      rw [N_eq_map, Measure.map_apply (by fun_prop) hs]
      rfl
    rw [this]
    exact measurable_measure_prodMk_left (hf hs)

@[simp] theorem gaussK_apply (m : H → E ι) (S : H → Matrix ι ι ℝ) (hm : Measurable m)
    (hS : MeasM S) (h : H) : gaussK m S hm hS h = N (m h) (S h) := rfl

instance (m : H → E ι) (S : H → Matrix ι ι ℝ) (hm : Measurable m) (hS : MeasM S) :
    IsMarkovKernel (gaussK m S hm hS) :=
  ⟨fun h => by rw [gaussK_apply]; infer_instance⟩

end
end AdaptiveHints.Proof
end
