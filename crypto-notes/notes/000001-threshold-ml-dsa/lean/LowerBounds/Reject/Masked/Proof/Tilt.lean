import LowerBounds.Reject.Masked.Proof.Defs
import LowerBounds.Reject.Masked.Proof.TiltLine
import LowerBounds.Reject.Masked.Proof.TiltSchur
import LowerBounds.Reject.Gauss.Proof.Step
/-! # A smoothed function under the shifted density

A Gaussian test function along the axes of the shift is reproduced by two smoothings and the shifted density. Its factor
bounds the mean square of every smoothed function. -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

namespace Tilt
variable {α β : Type} [Fintype α] [Fintype β]

/-- A product of Gaussian functions along the axes `b`. -/
def bell (b : OrthonormalBasis α ℝ (Euc α)) (a c : α → ℝ) (x : Euc α) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (exp (a i * ⟪b i, x⟫_ℝ - c i * ⟪b i, x⟫_ℝ ^ 2 / 2))

theorem measurable_bell (b : OrthonormalBasis α ℝ (Euc α)) (a c : α → ℝ) : Measurable (bell b a c) := by
  unfold bell; fun_prop

theorem bell_ne_zero (b : OrthonormalBasis α ℝ (Euc α)) (a c : α → ℝ) (x : Euc α) : bell b a c x ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => (ENNReal.ofReal_pos.2 (exp_pos _)).ne'

theorem bell_ne_top (b : OrthonormalBasis α ℝ (Euc α)) (a c : α → ℝ) (x : Euc α) : bell b a c x ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem bell_mul (b : OrthonormalBasis α ℝ (Euc α)) (a c a' c' : α → ℝ) (x : Euc α) :
    bell b a c x * bell b a' c' x = bell b (fun i => a' i + a i) (fun i => c' i + c i) x := by
  rw [bell, bell, bell, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

theorem smooth_const (ρ : ℝ) (a : ℝ≥0∞) {F : Euc α → ℝ≥0∞} (hF : Measurable F) (x : Euc α) :
    smooth ρ (fun g => a * F g) x = a * smooth ρ F x :=
  lintegral_const_mul (f := fun y => F (ρ • x + √(1 - ρ ^ 2) • y)) a (by fun_prop)

/-- The mean of a product of functions of orthogonal forms. -/
theorem mean_prod {ι : Type} [Fintype ι] (v : ι → Euc α) (h : Pairwise fun i j => ⟪v i, v j⟫_ℝ = 0) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ g, ∏ i, f i ⟪v i, g⟫_ℝ ∂normal α =
      ∏ i, ∫⁻ y, f i y ∂gaussianReal 0 (‖v i‖ ^ 2).toNNReal := by
  rw [← Gauss.lintegral_pi_prod _ hf, ← map_inners v h, lintegral_map (by fun_prop) (by fun_prop)]

/-- Smoothing keeps the form of a bell. -/
theorem smooth_bell (b : OrthonormalBasis α ℝ (Euc α)) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (a c u : α → ℝ)
    (hu : ∀ i, u i = 1 + c i * (1 - ρ ^ 2)) (h0 : ∀ i, 0 < u i) (x : Euc α) :
    smooth ρ (bell b a c) x = (∏ i, ENNReal.ofReal ((√(u i))⁻¹ * exp ((1 - ρ ^ 2) * a i ^ 2 / u i / 2))) *
      bell b (fun i => a i * ρ / u i) (fun i => c i * ρ ^ 2 / u i) x := by
  set σ := √(1 - ρ ^ 2) with hσ
  have hs : σ ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by linarith)
  have e := mean_prod b (fun i j hij => b.orthonormal.2 hij) (f := fun i y => ENNReal.ofReal
    (exp (a i * (ρ * ⟪b i, x⟫_ℝ + σ * y) - c i * (ρ * ⟪b i, x⟫_ℝ + σ * y) ^ 2 / 2))) fun i => by fun_prop
  rw [smooth, bell, ← prod_mul_distrib]
  simp only [bell, inner_add_right, inner_smul_right]
  refine e.trans (prod_congr rfl fun i _ => ?_)
  set t := ⟪b i, x⟫_ℝ
  have h1 : 0 < 1 + c i * σ ^ 2 := by rw [hs, ← hu]; exact h0 i
  have split : ∀ y, ENNReal.ofReal (exp (a i * (ρ * t + σ * y) - c i * (ρ * t + σ * y) ^ 2 / 2)) =
      ENNReal.ofReal (exp (a i * ρ * t - c i * ρ ^ 2 * t ^ 2 / 2)) *
        ENNReal.ofReal (exp (σ * (a i - c i * ρ * t) * y - c i * σ ^ 2 * y ^ 2 / 2)) := fun y => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  simp_rw [split]
  rw [b.orthonormal.1 i, one_pow, Real.toNNReal_one, lintegral_const_mul _ (by fun_prop), mean_one _ h1,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_pow, hs, ← hu, mul_left_comm,
    mul_assoc (√(u i))⁻¹, ← exp_add, ← exp_add]
  congr 3
  have := (h0 i).ne'
  have hc : c i * (1 - ρ ^ 2) = u i - 1 := by rw [hu]; ring
  field_simp
  linear_combination (c i * ρ ^ 2 * t ^ 2 - 2 * a i * ρ * t) * hc

theorem ratio_eq (B : Euc β →L[ℝ] Euc α) (b : OrthonormalBasis α ℝ (Euc α))
    (h : Pairwise fun i j => ⟪B.adjoint (b i), B.adjoint (b j)⟫_ℝ = 0) (z : Euc β) (g : Euc α) :
    ENNReal.ofReal (ratio B z g) = bell b (fun i => ⟪B.adjoint (b i), z⟫_ℝ) (fun i => ‖B.adjoint (b i)‖ ^ 2) g := by
  have e1 : ⟪B z, g⟫_ℝ = ∑ i, ⟪B.adjoint (b i), z⟫_ℝ * ⟪b i, g⟫_ℝ := by
    rw [← b.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have e2 : ‖B.adjoint g‖ ^ 2 = ∑ i, ‖B.adjoint (b i)‖ ^ 2 * ⟪b i, g⟫_ℝ ^ 2 := by
    conv_lhs => rw [← b.sum_repr' g, map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_eq_single i (fun j _ hj => by simp [inner_smul_left, inner_smul_right, h hj.symm]) (by simp)]
    rw [map_smul, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; ring
  rw [ratio, e1, e2, sum_div, ← sum_sub_distrib, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, bell]

end Tilt
open LowerBounds.Reject.Masked.Tilt

theorem tiltBound_holds : TiltBound := by
  intro α β _ _ B s ρ hs _ hρ
  have hr1 : ρ ^ 2 < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  have hsr : 2 * ρ ^ 2 / (1 - ρ ^ 2) = s - 1 := by
    have : s + 1 ≠ 0 := by linarith
    rw [hρ]; field_simp; ring
  obtain ⟨b, hb, hsum⟩ := exists_axes B.adjoint
  choose c k κ u w hu hw hu0 hw0 hc hk hκ hκ1 hbig using
    fun i => fixed (sq_nonneg ρ) hr1 (sq_nonneg ‖B.adjoint (b i)‖)
  refine ⟨fun z => ∏ i, ENNReal.ofReal ((√(u i * w i))⁻¹) * ENNReal.ofReal (exp (κ i * ⟪B.adjoint (b i), z⟫_ℝ ^ 2 / 2)),
    by fun_prop, ?_, fun U z F hF => ?_⟩
  · rw [mean_prod _ hb (f := fun i y => ENNReal.ofReal ((√(u i * w i))⁻¹) * ENNReal.ofReal (exp (κ i * y ^ 2 / 2)))
      fun i => by fun_prop, ← frob_adjoint, ← hsum, mul_sum, sum_div, exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    refine prod_le_prod' fun i _ => ?_
    rw [lintegral_const_mul _ (by fun_prop), mean_sq (hκ1 i), ← ENNReal.ofReal_mul (by positivity), ← mul_inv,
      ← sqrt_mul (mul_pos (hu0 i) (hw0 i)).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 < u i * w i * (1 - κ i * ‖B.adjoint (b i)‖ ^ 2) := mul_pos (mul_pos (hu0 i) (hw0 i)) (sub_pos.2 (hκ1 i))
    rw [exp_half, ← sqrt_inv]
    refine sqrt_le_sqrt ((inv_le_iff_one_le_mul₀' h1).2 ((hbig i).trans (mul_le_mul_of_nonneg_left ?_ h1.le)))
    rw [hsr, add_comm]; exact add_one_le_exp _
  · simp_rw [ratio_eq B b hb z]
    generalize hζ : (fun i => ⟪B.adjoint (b i), z⟫_ℝ) = ζ
    simp only [congrFun hζ]
    refine schur hr1.le U hF (measurable_bell b (fun i => k i * ρ * ζ i) c) (measurable_bell _ _ _) (bell_ne_zero _ _ _)
      (bell_ne_top _ _ _) fun x => le_of_eq ?_
    simp_rw [smooth_bell b hr1.le _ c u hu hu0, mul_left_comm (bell _ _ _ _), bell_mul]
    rw [smooth_const _ _ (measurable_bell _ _ _), smooth_bell b hr1.le _ _ w hw hw0 x, ← mul_assoc, ← prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), sqrt_mul (hu0 i).le, mul_inv,
        mul_mul_mul_comm, ← exp_add, ← hκ i]
      congr 3; ring
    · congr 1
      · funext i
        calc _ = (k i * ρ ^ 2 / u i + 1) / w i * ρ * ζ i := by ring
          _ = _ := by rw [hk]
      · funext i; exact hc i

end LowerBounds.Reject.Masked
