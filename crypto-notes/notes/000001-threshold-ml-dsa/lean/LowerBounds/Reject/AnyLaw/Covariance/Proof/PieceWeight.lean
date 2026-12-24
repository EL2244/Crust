import LowerBounds.Reject.AnyLaw.Covariance.Proof.Defs
import LowerBounds.Reject.AnyLaw.Covariance.Proof.EventTail
import LowerBounds.Reject.Gauss.Proof.Vector
/-! # Half-spaces as weights

One over the tail, on a half-space at distance `K` from the origin, is a weight on a standard normal vector with one more
coordinate. A key part is such a vector, scaled, and the further coordinate is a coin. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Matrix Finset
open LowerBounds.Reject.Gauss (Vec)
open scoped ENNReal NNReal

instance prob_normal (κ : Type) [Fintype κ] : IsProbabilityMeasure (normal κ) := by
  unfold normal; infer_instance

/-- The half-space that points against `(a, a₀)`. -/
def halfSpace {κ : Type} [Fintype κ] (K a₀ : ℝ) (a : κ → ℝ) : Set ((κ → ℝ) × ℝ) :=
  {p | K * √(a ⬝ᵥ a + a₀ ^ 2) < -(a ⬝ᵥ p.1 + a₀ * p.2)}

theorem measurableSet_half {κ : Type} [Fintype κ] (K a₀ : ℝ) :
    MeasurableSet {q : (κ → ℝ) × (κ → ℝ) × ℝ | q.2 ∈ halfSpace K a₀ q.1} := by
  simp only [halfSpace, dotProduct, Set.mem_ofPred_eq]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem half_real {κ : Type} [Fintype κ] (K : ℝ) {a₀ : ℝ} (h : 0 < a₀) (a : κ → ℝ) :
    ((normal κ).prod (gaussianReal 0 1)).real (halfSpace K a₀ a) = tail K := by
  have haa : 0 ≤ a ⬝ᵥ a := sum_nonneg fun i _ => mul_self_nonneg _
  set A := √(a ⬝ᵥ a + a₀ ^ 2) with hA
  have hA0 : 0 < A := sqrt_pos.2 (by positivity)
  have hA2 : A ^ 2 = a ⬝ᵥ a + a₀ ^ 2 := sq_sqrt (by positivity)
  have m1 := Gauss.map_linear (fun _ : κ => 1) fun i => -a i / A
  have m2 := gaussianReal_map_const_mul (μ := 0) (v := 1) (-a₀ / A)
  have m3 : ((normal κ).prod (gaussianReal 0 1)).map
      (fun p => (∑ i, -a i / A * p.1 i) + -a₀ / A * p.2) = gaussianReal 0 1 := by
    have hX : Measurable fun u : κ → ℝ => ∑ i, -a i / A * u i := by fun_prop
    have hY : Measurable fun y : ℝ => -a₀ / A * y := by fun_prop
    have e := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := -a₀ / A * 0)
      (v₁ := (∑ i, (-a i / A) ^ 2 * ((1 : ℝ≥0) : ℝ)).toNNReal) (v₂ := NNReal.mk ((-a₀ / A) ^ 2) (sq_nonneg _) * 1)
    rw [← m1, ← m2, Measure.conv, Measure.map_prod_map _ _ hX hY,
      Measure.map_map measurable_add (hX.prodMap hY)] at e
    refine e.trans ?_
    congr 1
    · simp
    · ext
      have : ∑ i, (-a i / A) ^ 2 = a ⬝ᵥ a / A ^ 2 := by
        rw [dotProduct, sum_div]; exact sum_congr rfl fun i _ => by ring
      simp only [NNReal.coe_one, mul_one, NNReal.coe_add, NNReal.coe_mk, this]
      rw [Real.coe_toNNReal _ (by positivity), div_pow, neg_sq, ← add_div, ← hA2, div_self (by positivity)]
  have m4 := map_measureReal_apply (μ := (normal κ).prod (gaussianReal 0 1))
    (f := fun p => (∑ i, -a i / A * p.1 i) + -a₀ / A * p.2) (by fun_prop) (measurableSet_Ioi (a := K))
  rw [m3] at m4
  rw [tail, m4]
  refine congrArg _ (Set.ext fun p => ?_)
  have : (∑ i, -a i / A * p.1 i) + -a₀ / A * p.2 = -(a ⬝ᵥ p.1 + a₀ * p.2) / A := by
    rw [dotProduct, neg_add, add_div, ← sum_neg_distrib, sum_div]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  simp only [halfSpace, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, this, ← hA]
  exact (lt_div_iff₀ hA0).symm

/-- One over the tail on a set of that chance is a weight. -/
theorem weight_indicator {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] {S : Set V}
    (hS : MeasurableSet S) {δ : ℝ} (hδ : 0 < δ) (h : μ.real S = δ) :
    Weight μ δ (S.indicator fun _ => (1 / δ).toNNReal) := by
  refine ⟨measurable_const.indicator hS, fun u => ?_, ?_⟩
  · by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu, Real.coe_toNNReal _ (by positivity)]
    · rw [Set.indicator_of_notMem hu]; positivity
  · have e : ∀ u, ((S.indicator (fun _ => (1 / δ).toNNReal) u : ℝ≥0) : ℝ≥0∞) =
        S.indicator (fun _ => ENNReal.ofReal (1 / δ)) u := fun u => by
      by_cases hu : u ∈ S <;> simp [hu, ENNReal.ofReal]
    simp_rw [e]
    rw [lintegral_indicator_const hS, ← ofReal_measureReal, h, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hδ.ne', ENNReal.ofReal_one]

/-- A weight on `(g, coin)` bounds the envelope over the image `s g`, if `g` can be read back from it. -/
theorem envelope_le_of_map (h : Coins) {U V Ω : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Ω]
    (μ : Measure V) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν] {s : V → U} {s' : U → V}
    (hs : Measurable s) (hs' : Measurable s') (hss : ∀ g, s' (s g) = g) {F : U → ℝ≥0} (hF : Measurable F) {δ : ℝ}
    {w : V × Ω → ℝ≥0} (hw : Weight (μ.prod ν) δ w) :
    envelope (μ.map s) δ F ≤ ∫⁻ p, w p * F (s p.1) ∂μ.prod ν := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hs.aemeasurable).2 inferInstance
  have e : (μ.map s).prod ν = (μ.prod ν).map (Prod.map s id) := by
    rw [← Measure.map_prod_map _ _ hs measurable_id, Measure.map_id]
  have hm : Measurable fun p : U × Ω => w (s' p.1, p.2) := hw.1.comp (hs'.prodMap measurable_id)
  rw [← h U Ω (μ.map s) ν F δ hF]
  refine iInf₂_le_of_le (fun p => w (s' p.1, p.2)) ⟨hm, fun p => hw.2.1 _, ?_⟩ (le_of_eq ?_)
  · rw [e, lintegral_map hm.coe_nnreal_ennreal (hs.prodMap measurable_id)]
    simpa only [Prod.map_fst, Prod.map_snd, id, hss] using hw.2.2
  · have hp : Measurable fun p : U × Ω => (w (s' p.1, p.2) : ℝ≥0∞) * F p.1 :=
      hm.coe_nnreal_ennreal.mul (hF.comp measurable_fst).coe_nnreal_ennreal
    rw [e, lintegral_map hp (hs.prodMap measurable_id)]
    simp only [Prod.map_fst, Prod.map_snd, id, hss]

/-- A key part is a standard normal vector, scaled. -/
theorem keyDist_eq {R n : ℕ} (ρ : Fin R → ℝ) :
    keyDist n ρ = (normal (Fin R × Fin n)).map fun g rk => ρ rk.1 * g rk := by
  rw [normal, Measure.pi_map_pi (f := fun (rk : Fin R × Fin n) (x : ℝ) => ρ rk.1 * x) fun i => by fun_prop, keyDist]
  congr 1
  ext1 rk
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [sq_nonneg]

/-- The constant 1 is a weight of each height `1 / δ ≥ 1`, so the envelope lies under the mean. -/
theorem envelope_le_mean {U : Type} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1) (F : U → ℝ≥0) : envelope μ δ F ≤ ∫⁻ u, F u ∂μ :=
  iInf₂_le_of_le (fun _ => 1) ⟨measurable_const, fun _ => by simpa using one_le_inv₀ h0 |>.2 h1, by simp⟩ (by simp)

end LowerBounds.Reject.AnyLaw.Covariance
