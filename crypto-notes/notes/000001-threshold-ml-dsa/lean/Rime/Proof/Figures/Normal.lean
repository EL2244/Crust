import Common.Tools.GaussTheta
import Rime.Proof.Figures.Spec
open Common
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real MeasureTheory ProbabilityTheory
open Common.Gauss (rho theta)
open scoped ENNReal NNReal

def nv (B : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, f (B * z) ∂gaussianReal 0 1
def dens (B y : ℝ) : ℝ := rho B y / (B * √(2 * π))

theorem nv_mono (B : ℝ) {f g : ℝ → ℝ≥0∞} (h : ∀ y, f y ≤ g y) : nv B f ≤ nv B g := lintegral_mono fun _ => h _
theorem nv_const (B : ℝ) (c : ℝ≥0∞) : nv B (fun _ => c) = c := by simp [nv]
theorem nv_add (B : ℝ) {f : ℝ → ℝ≥0∞} (g : ℝ → ℝ≥0∞) (hf : Measurable f) :
    nv B (fun y => f y + g y) = nv B f + nv B g := lintegral_add_left (hf.comp (measurable_const_mul B)) _
theorem nv_mul (B : ℝ) (c : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : nv B (fun y => c * f y) = c * nv B f :=
  lintegral_const_mul c (hf.comp (measurable_const_mul B))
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
theorem measurable_nv (T : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable fun y => nv T fun u => f (y + u) :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => f (p.1 + T * p.2)) (hf.comp (by fun_prop))
theorem nv_nv (B T : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    nv B (fun y => nv T fun u => f (y + u)) = nv √(B ^ 2 + T ^ 2) f := by
  rw [nv_map B (measurable_nv T hf), nv_map _ hf]
  have e : NNReal.mk (√(B ^ 2 + T ^ 2) ^ 2) (sq_nonneg _) = (NNReal.mk (B ^ 2) (sq_nonneg B)) + (NNReal.mk (T ^ 2) (sq_nonneg T)) :=
    NNReal.eq (Real.sq_sqrt (by positivity))
  have c := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := (NNReal.mk (B ^ 2) (sq_nonneg B))) (v₂ := (NNReal.mk (T ^ 2) (sq_nonneg T)))
  rw [add_zero] at c
  rw [e, ← c, Measure.lintegral_conv hf]
  exact lintegral_congr fun y => nv_map T (hf.comp (measurable_const_add y))
theorem nv_exp (B a : ℝ) : nv B (fun y => .ofReal (exp (a - y))) = .ofReal (exp (a + B ^ 2 / 2)) := by
  have i := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-B)
  have m := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-B)
  have e : ∀ z, exp (a - B * z) = exp a * exp (-B * z) := fun z => by rw [← exp_add]; ring_nf
  simp only [nv, e]
  rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (ae_of_all _ fun z => by positivity), integral_const_mul]
  simp only [mgf] at m
  rw [m, ← exp_add]; congr 2; simp

theorem sub_le_of {φ W : ℝ} {P m : ℝ≥0∞} (hW : 0 ≤ W) (h : .ofReal φ ≤ P + m) (hm : m ≤ .ofReal W) :
    .ofReal (φ - W) ≤ P := by
  rw [ENNReal.ofReal_sub _ hW]; exact tsub_le_iff_right.2 (h.trans (by gcongr))
theorem split_le (φ : ℝ) {w : ℝ} (hw : 0 ≤ w) : ENNReal.ofReal φ ≤ .ofReal (φ - w) + .ofReal w := by
  rw [ENNReal.ofReal_sub _ hw]; exact le_tsub_add
theorem put_noise (φ a T : ℝ) :
    ENNReal.ofReal (φ - exp a) ≤ nv T fun u => .ofReal (φ - exp (a - T ^ 2 / 2 - u)) := by
  refine sub_le_of (exp_pos a).le (m := nv T fun u => .ofReal (exp (a - T ^ 2 / 2 - u))) ?_ (by rw [nv_exp]; simp)
  rw [← nv_add _ _ (by fun_prop), ← nv_const T (.ofReal φ)]
  exact nv_mono T fun u => split_le φ (exp_pos _).le
theorem call_noise {φ : ℝ} (hφ : 0 ≤ φ) (a T : ℝ) :
    ENNReal.ofReal (φ * exp a - 1) ≤ nv T fun u => .ofReal (φ * exp (a - T ^ 2 / 2 - u) - 1) := by
  refine sub_le_of zero_le_one (m := nv T fun _ => .ofReal 1) ?_ (nv_const _ _).le
  rw [← nv_add _ _ (by fun_prop), ENNReal.ofReal_mul hφ]
  have e : ENNReal.ofReal (exp a) = nv T fun u => .ofReal (exp (a - T ^ 2 / 2 - u)) := by rw [nv_exp]; simp
  rw [e, ← nv_mul _ _ (by fun_prop)]
  exact nv_mono T fun u => by rw [← ENNReal.ofReal_mul hφ]; exact split_le _ zero_le_one

theorem integrable_put {φ : ℝ} (hφ : 0 ≤ φ) (μ B : ℝ) :
    Integrable (fun z => max (φ - exp (μ - B * z)) 0) (gaussianReal 0 1) :=
  (integrable_const φ).mono' (by fun_prop) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [exp_pos (μ - B * z)]) hφ)
theorem integrable_exp (μ B : ℝ) : Integrable (fun z => exp (μ - B * z)) (gaussianReal 0 1) := by
  have e : ∀ z, exp (μ - B * z) = exp μ * exp (-B * z) := fun z => by rw [← exp_add]; ring_nf
  simp only [e]; exact (integrable_exp_mul_gaussianReal (-B)).const_mul _
theorem integrable_call (φ μ B : ℝ) : Integrable (fun z => max (φ * exp (μ - B * z) - 1) 0) (gaussianReal 0 1) :=
  (((integrable_exp μ B).const_mul φ).sub (integrable_const 1)).pos_part
theorem put_nonneg (φ μ B : ℝ) : 0 ≤ put φ μ B := integral_nonneg fun _ => le_max_right _ _
theorem call_nonneg (φ μ B : ℝ) : 0 ≤ call φ μ B := integral_nonneg fun _ => le_max_right _ _
theorem ofReal_put {φ : ℝ} (hφ : 0 ≤ φ) (μ B : ℝ) :
    ENNReal.ofReal (put φ μ B) = nv B fun y => .ofReal (φ - exp (μ - y)) := by
  rw [put, ofReal_integral_eq_lintegral_ofReal (integrable_put hφ μ B) (ae_of_all _ fun _ => le_max_right _ _)]
  simp only [nv, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]
theorem ofReal_call (φ μ B : ℝ) :
    ENNReal.ofReal (call φ μ B) = nv B fun y => .ofReal (φ * exp (μ - y) - 1) := by
  rw [call, ofReal_integral_eq_lintegral_ofReal (integrable_call φ μ B) (ae_of_all _ fun _ => le_max_right _ _)]
  simp only [nv, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem mix_eq {α : Type} [Countable α] (p : α → ℝ≥0∞) (l : α → ℝ) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∑' x, p x * nv T (fun u => f (l x + u)) = ∫⁻ y, (∑' x, p x * .ofReal (dens T (y - l x))) * f y := by
  have m : ∀ x, Measurable fun y => ENNReal.ofReal (dens T (y - l x)) * f y := fun x =>
    (((measurable_dens T).comp (measurable_sub_const _)).ennreal_ofReal).mul hf
  simp only [nv_shift hT _ hf, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [lintegral_tsum fun x => ((m x).const_mul _).aemeasurable]
  exact tsum_congr fun x => (lintegral_const_mul _ (m x)).symm
theorem mix_le {α : Type} [Countable α] (p : α → ℝ≥0∞) (l : α → ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 < B) {e : ℝ≥0∞}
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∀ y, ∑' x, p x * .ofReal (dens T (y - l x)) ≤ e * .ofReal (dens B y)) :
    ∑' x, p x * nv T (fun u => f (l x + u)) ≤ e * nv B f := by
  rw [mix_eq p l hT hf, nv_dens hB hf, ← lintegral_const_mul _ (f := fun y => .ofReal (dens B y) * f y)
    (((measurable_dens B).ennreal_ofReal).mul hf)]
  exact lintegral_mono fun y => by rw [← mul_assoc]; gcongr; exact h y
theorem le_mix {α : Type} [Countable α] (p : α → ℝ≥0∞) (l : α → ℝ) {T B : ℝ} (hT : 0 < T) (hB : 0 < B) {e : ℝ≥0∞}
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∀ y, e * .ofReal (dens B y) ≤ ∑' x, p x * .ofReal (dens T (y - l x))) :
    e * nv B f ≤ ∑' x, p x * nv T (fun u => f (l x + u)) := by
  rw [mix_eq p l hT hf, nv_dens hB hf, ← lintegral_const_mul _ (f := fun y => .ofReal (dens B y) * f y)
    (((measurable_dens B).ennreal_ofReal).mul hf)]
  exact lintegral_mono fun y => by rw [← mul_assoc]; gcongr; exact h y
end Rime.Constants
