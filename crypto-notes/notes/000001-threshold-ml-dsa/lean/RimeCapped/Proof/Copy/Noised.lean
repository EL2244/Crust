import RimeCapped.Proof.Books
import Flurry.Proof.HintStep
/-! # Normal vectors with mean S x and covariance S, read from standard normal vectors -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Row
open scoped ENNReal MatrixOrder
variable {n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ
/-- The vector S x + √S ξ. -/
def noised (S : Square n) (x ξ : Vec n ℝ) : Vec n ℝ := S *ᵥ x + CFC.sqrt S *ᵥ ξ
theorem measurable_noised (S : Square n) (x : Vec n ℝ) : Measurable (noised S x) :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable.const_add _
instance (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
instance : IsProbabilityMeasure standard := by unfold standard; infer_instance
instance (ρ : Row) : IsProbabilityMeasure (tapes ρ) := by unfold tapes; infer_instance
theorem normal_one : normal n 1 = Measure.pi fun _ => gaussianReal 0 1 := by simp [normal]
/-- A mean over μ + √S ξ is a mean over the normal law of mean μ and covariance S. -/
theorem lintegral_normal (μ : Vec n ℝ) (S : Square n) {F : Vec n ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F (μ + CFC.sqrt S *ᵥ ξ) ∂normal n 1 = ∫⁻ u, F u.ofLp ∂Gauss.N (WithLp.toLp 2 μ) S := by
  rw [Gauss.lintegral_N _ _ (F := fun u => F u.ofLp) (hF.comp (by fun_prop)), ← map_pi_eq_stdGaussian,
    lintegral_map (f := fun u : Gauss.E _ => F (WithLp.toLp 2 μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u).ofLp)
      (hF.comp (by fun_prop)) (by fun_prop), normal_one]
  rfl
theorem lintegral_noised (S : Square n) (x : Vec n ℝ) {F : Vec n ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F (noised S x ξ) ∂normal n 1 = ∫⁻ u, F u.ofLp ∂Gauss.N (Flurry.Bridged.app S (WithLp.toLp 2 x)) S :=
  lintegral_normal _ S hF
theorem sqrt_smul_one {a : ℝ} (ha : 0 ≤ a) : CFC.sqrt (a • (1 : Square n)) = √a • 1 := by
  refine CFC.sqrt_unique ?_ (PosSemidef.one.smul (Real.sqrt_nonneg a)).nonneg
  rw [smul_mul_smul_comm, Real.mul_self_sqrt ha, mul_one]
theorem noised_smul_one {a : ℝ} (ha : 0 ≤ a) (x ξ : Vec n ℝ) : noised (a • 1) x ξ = a • x + √a • ξ := by
  rw [noised, sqrt_smul_one ha, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
end RimeCapped
