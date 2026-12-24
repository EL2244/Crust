import Rime.Proof.Lemmas.Hints.Defs

open MeasureTheory ProbabilityTheory Matrix

namespace Rime.Lemmas.Hints

variable {H H' : Type} [MeasurableSpace H] [MeasurableSpace H'] {ι κ ν : Type}

namespace MeasM

theorem const (M : Matrix ι κ ℝ) : MeasM (fun _ : H => M) := fun _ _ => measurable_const

theorem comp {S : H → Matrix ι κ ℝ} (hS : MeasM S) {f : H' → H} (hf : Measurable f) :
    MeasM (fun h => S (f h)) := fun i j => (hS i j).comp hf

theorem measurable_pi {S : H → Matrix ι κ ℝ} (hS : MeasM S) :
    Measurable (fun h => (fun i j => S h i j : ι → κ → ℝ)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => hS i j

end MeasM

section psd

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

end psd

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

section kernel

variable [Fintype ι] [DecidableEq ι]
open scoped MatrixOrder

theorem N_eq_map (μ : E ι) (S : Matrix ι ι ℝ) :
    N μ S = (stdGaussian (E ι)).map (fun x => μ + mv (CFC.sqrt S) x) := rfl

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

end kernel

end Rime.Lemmas.Hints
