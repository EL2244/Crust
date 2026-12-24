import Common.Tools.GaussTheta
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common
noncomputable section
namespace Shared.Gauss.Numbers
open Classical Real MeasureTheory ProbabilityTheory
open Common.Gauss (rho theta)
open scoped ENNReal NNReal

def nv (B : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, f (B * z) ∂gaussianReal 0 1
def dens (B y : ℝ) : ℝ := rho B y / (B * √(2 * π))

theorem nv_const (B : ℝ) (c : ℝ≥0∞) : nv B (fun _ => c) = c := by simp [nv]
theorem nv_map (B : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    nv B f = ∫⁻ y, f y ∂gaussianReal 0 (NNReal.mk (B ^ 2) (sq_nonneg B)) := by
  have := gaussianReal_map_const_mul (μ := 0) (v := 1) B
  rw [mul_zero, mul_one] at this
  rw [← this, lintegral_map hf (measurable_const_mul B)]; rfl
theorem dens_pos {B : ℝ} (hB : 0 < B) (y : ℝ) : 0 < dens B y :=
  div_pos (Gauss.rho_pos _ _) (by positivity)
theorem measurable_dens (B : ℝ) : Measurable (dens B) := by unfold dens rho; fun_prop
theorem nv_dens {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    nv B f = ∫⁻ y, .ofReal (dens B y) * f y := by
  have hv : ((NNReal.mk (B ^ 2) (sq_nonneg B)) : ℝ≥0) ≠ 0 := fun h => (pow_pos hB 2).ne' (congrArg NNReal.toReal h)
  rw [nv_map B hf, gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, dens, rho, NNReal.coe_mk, sub_zero]
  congr 2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB.le]; field_simp
theorem nv_shift {B : ℝ} (hB : 0 < B) (l : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    nv B (fun u => f (l + u)) = ∫⁻ y, .ofReal (dens B (y - l)) * f y := by
  rw [nv_dens hB (f := fun u => f (l + u)) (hf.comp (measurable_const_add l)), ← lintegral_sub_right_eq_self _ l]
  simp only [add_sub_cancel]

end Shared.Gauss.Numbers
