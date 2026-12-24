import Common.HintMlwe.Statement
import Common.Laws
/-! # The map on one part as a countable sum with measurable weights -/
noncomputable section
namespace Common.HintMlwe
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {α β γ ι κ E E' : Type} {n N : ℕ}

theorem measurable_gauss (s : ℝ) (x : ℤ) : Measurable fun u : ℝ => gauss s u x := by
  let w : ℝ → ℤ → ℝ≥0∞ := fun u x => .ofReal (Real.exp (-(x - u) ^ 2 / (2 * s ^ 2)))
  have hw : ∀ x, Measurable fun u => w u x := fun x => by
    simp only [w]; exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have ht : Measurable fun u => tsum (w u) := Measurable.tsum hw
  have : (fun u : ℝ => gauss s u x) = fun u =>
      if tsum (w u) ≠ 0 ∧ tsum (w u) ≠ ⊤ then w u x * (tsum (w u))⁻¹ else (PMF.pure (0 : ℤ)) x := by
    funext u
    unfold gauss
    simp only
    split
    · rw [PMF.normalize_apply]
    · rfl
  rw [this]
  refine Measurable.ite ?_ ((hw x).mul ht.inv) measurable_const
  exact (ht (measurableSet_singleton 0).compl).inter (ht (measurableSet_singleton ⊤).compl)

theorem lintegral_mean [MeasurableSpace E] [Countable α] (μ : Measure E) (p : PMF α) (g : E → α → ℝ≥0∞)
    (hg : ∀ a, Measurable fun e => g e a) : ∫⁻ e, mean p (g e) ∂μ = mean p fun a => ∫⁻ e, g e a ∂μ := by
  unfold mean
  rw [lintegral_tsum fun a => ((hg a).const_mul _).aemeasurable]
  exact tsum_congr fun a => lintegral_const_mul _ (hg a)

theorem measurable_mean [MeasurableSpace E] [Countable α] (p : PMF α) (g : E → α → ℝ≥0∞)
    (hg : ∀ a, Measurable fun e => g e a) : Measurable fun e => mean p (g e) :=
  Measurable.tsum fun a => (hg a).const_mul _

open scoped MatrixOrder in
theorem measurable_lintegral_normal [Fintype ι] (S : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → ℝ≥0∞)
    (hφ : Measurable φ) : Measurable fun μ => ∫⁻ u, φ u ∂multivariateGaussian μ S := by
  have : (fun μ => ∫⁻ u, φ u ∂multivariateGaussian μ S) = fun μ =>
      ∫⁻ y, φ (μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y) ∂stdGaussian (EuclideanSpace ℝ ι) :=
    funext fun μ => lintegral_map hφ (by fun_prop)
  rw [this]
  exact Measurable.lintegral_prod_right' (f := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
    φ (p.1 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) p.2)) (hφ.comp (by fun_prop))

theorem measurable_countable_comp [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (W : E' → ι → ℝ≥0∞) (hW : ∀ i, Measurable fun e => W e i) {f : E → E'} {r : E → ι}
    (hf : Measurable f) (hr : Measurable r) : Measurable fun e => W (f e) (r e) :=
  (measurable_from_prod_countable_left (f := fun p : E' × ι => W p.1 p.2) hW).comp (hf.prodMk hr)

/-- The mass of the rounded hints `z` around `u`. -/
def roundMass (u : EuclideanSpace ℝ (Fin N × Fin (n * 256))) (z : Fin N → Vec n ℤ) : ℝ≥0∞ :=
  (each N fun i => each (n * 256) fun k => gauss 2 (u (i, k)) : PMF (Fin N → Vec n ℤ)) z

theorem measurable_roundMass (z : Fin N → Vec n ℤ) : Measurable fun u => roundMass (n := n) u z := by
  unfold roundMass
  simp only [each_apply]
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun k _ => ?_
  exact (measurable_gauss 2 _).comp (by fun_prop)

/-- The weight of `j` and the hints in the map on one part. -/
def weight (π σ a B : ℝ) (o : Fin N → Out) (f : Vec n ℝ) (x : Vec n ℤ × (Fin N → Vec n ℤ)) : ℝ≥0∞ :=
  (each (n * 256) fun i => gauss √(π ^ 2 - a ^ 2) (f i) : PMF (Vec n ℤ)) x.1 *
    ∫⁻ u, roundMass u x.2 ∂multivariateGaussian
      (WithLp.toLp 2 (stack n o *ᵥ fun k => (x.1 k - f k) * ((σ ^ 2 - 4) / B) / a ^ 2))
      ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ)))

theorem block_eq (π σ a B : ℝ) (o : Fin N → Out) (f : Vec n ℝ) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞) :
    block π σ a B o f g = ∑' x : Vec n ℤ × (Fin N → Vec n ℤ), weight π σ a B o f x * g x.1 x.2 := by
  rw [ENNReal.tsum_prod']
  unfold block mean weight
  refine tsum_congr fun j => ?_
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have := lintegral_tsum (μ := multivariateGaussian
      (WithLp.toLp 2 (stack n o *ᵥ fun k => (j k - f k) * ((σ ^ 2 - 4) / B) / a ^ 2))
      ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ))))
    (f := fun z u => roundMass (n := n) u z * g j z)
    fun z => ((measurable_roundMass z).mul_const _).aemeasurable
  refine this.trans (tsum_congr fun z => ?_)
  exact lintegral_mul_const _ (measurable_roundMass z)

theorem measurable_weight (π σ a B : ℝ) (o : Fin N → Out) (x : Vec n ℤ × (Fin N → Vec n ℤ)) :
    Measurable fun f : Vec n ℝ => weight π σ a B o f x := by
  unfold weight
  refine Measurable.mul ?_ ?_
  · simp only [each_apply]
    exact Finset.measurable_prod _ fun i _ => (measurable_gauss _ _).comp (measurable_pi_apply i)
  · have hm : Measurable fun f : Vec n ℝ => (WithLp.toLp 2
        (stack n o *ᵥ fun k => (x.1 k - f k) * ((σ ^ 2 - 4) / B) / a ^ 2) :
          EuclideanSpace ℝ (Fin N × Fin (n * 256))) := by
      refine Continuous.measurable ?_
      refine (PiLp.continuous_toLp 2 _).comp ?_
      exact Continuous.matrix_mulVec continuous_const (by fun_prop)
    exact (measurable_lintegral_normal _ _ (measurable_roundMass x.2)).comp hm

def rnd (e : Vec n ℝ) : Vec n ℤ := fun i => round (e i)
def frc (e : Vec n ℝ) : Vec n ℝ := fun i => e i - round (e i)

theorem measurable_rnd : Measurable (rnd (n := n)) := by
  unfold rnd
  refine Measurable.of_eval fun i => ?_
  simp only [round_eq]
  exact Int.measurable_floor.comp (by fun_prop)

theorem measurable_frc : Measurable (frc (n := n)) := by
  refine Measurable.of_eval fun i => (measurable_pi_apply i).sub ?_
  exact (measurable_of_countable fun z : ℤ => (z : ℝ)).comp ((measurable_pi_apply i).comp measurable_rnd)

/-- The weight of the secret `round e + j` and the hints, given `e`. -/
def shiftedWeight (π σ a B : ℝ) (o : Fin N → Out) (e : Vec n ℝ) (x : Vec n ℤ × (Fin N → Vec n ℤ)) : ℝ≥0∞ :=
  weight π σ a B o (frc e) (x.1 - rnd e, x.2)

theorem measurable_shiftedWeight (π σ a B : ℝ) (o : Fin N → Out) (x : Vec n ℤ × (Fin N → Vec n ℤ)) :
    Measurable fun e : Vec n ℝ => shiftedWeight π σ a B o e x :=
  measurable_countable_comp (fun f r => weight π σ a B o f (x.1 - r, x.2))
    (fun r => measurable_weight π σ a B o (x.1 - r, x.2)) measurable_frc measurable_rnd

theorem block_shift (π σ a B : ℝ) (o : Fin N → Out) (e : Vec n ℝ) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞) :
    block π σ a B o (frc e) (fun j z => g (rnd e + j) z) =
      ∑' x : Vec n ℤ × (Fin N → Vec n ℤ), shiftedWeight π σ a B o e x * g x.1 x.2 := by
  rw [block_eq]
  refine Eq.trans (tsum_congr fun x => ?_)
    (((Equiv.addLeft (rnd e)).prodCongr (Equiv.refl (Fin N → Vec n ℤ))).tsum_eq _)
  simp [shiftedWeight]

theorem block_le_one (π σ a B : ℝ) (o : Fin N → Out) (f : Vec n ℝ) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞)
    (hg : ∀ j z, g j z ≤ 1) : block π σ a B o f g ≤ 1 := by
  unfold block
  refine mean_le _ fun j _ => ?_
  refine (lintegral_mono fun u => mean_le _ fun z _ => hg j z).trans ?_
  simp

/-- A double sum with weights that read one coordinate each, integrated over a product. -/
theorem lintegral_double [MeasurableSpace E] [MeasurableSpace E'] [Countable ι] [Countable κ] (μ : Measure E)
    (ν : Measure E') [SFinite μ] [SFinite ν] (W : E → ι → ℝ≥0∞) (W' : E' → κ → ℝ≥0∞) (Q : ι → κ → ℝ≥0∞)
    (hW : ∀ i, Measurable fun e => W e i) (hW' : ∀ k, Measurable fun e => W' e k) :
    (Measurable fun e : E × E' => ∑' i, W e.1 i * ∑' k, W' e.2 k * Q i k) ∧
    ∫⁻ e, (∑' i, W e.1 i * ∑' k, W' e.2 k * Q i k) ∂μ.prod ν =
      ∫⁻ e, (∑' i, W e i * ∫⁻ e', (∑' k, W' e' k * Q i k) ∂ν) ∂μ := by
  have h2 : ∀ i, Measurable fun e' => ∑' k, W' e' k * Q i k := fun i =>
    Measurable.tsum fun k => (hW' k).mul_const _
  have h : Measurable fun e : E × E' => ∑' i, W e.1 i * ∑' k, W' e.2 k * Q i k :=
    Measurable.tsum fun i => ((hW i).comp measurable_fst).mul ((h2 i).comp measurable_snd)
  refine ⟨h, ?_⟩
  rw [lintegral_prod _ h.aemeasurable]
  refine lintegral_congr fun e => ?_
  refine (lintegral_tsum fun i => ((h2 i).const_mul (W e i)).aemeasurable).trans ?_
  exact tsum_congr fun i => lintegral_const_mul _ (h2 i)

end Common.HintMlwe
