import Glaze.Proof.Sphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # A linear map that draws directions toward a unit vector -/
noncomputable section
namespace Glaze.Game.Fixed.Dir
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal RealInnerProductSpace

def dirn (x : Vec 257) : Vec 257 := ‖x‖⁻¹ • x
@[fun_prop] theorem measurable_dirn : Measurable dirn := by unfold dirn; fun_prop
theorem norm_dirn {x : Vec 257} (h : x ≠ 0) : ‖dirn x‖ = 1 := by
  rw [dirn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
theorem smul_dirn (x : Vec 257) : ‖x‖ • dirn x = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [dirn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
theorem dirn_smul {c : ℝ} (hc : 0 < c) (x : Vec 257) : dirn (c • x) = dirn x := by
  rw [dirn, dirn, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
theorem dirn_sub {x y : Vec 257} (hx : x ≠ 0) (hy : y ≠ 0) : ‖dirn x - dirn y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have px := norm_pos_iff.2 hx
  have py := norm_pos_iff.2 hy
  have e : dirn x - dirn y = ‖y‖⁻¹ • (x - y) + (‖y‖⁻¹ * (‖y‖ - ‖x‖)) • dirn x := by
    rw [mul_sub, inv_mul_cancel₀ py.ne', sub_smul, one_smul, mul_smul, smul_dirn, smul_sub, dirn.eq_1 y]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_dirn hx, norm_mul, norm_inv, norm_norm, mul_one, ← mul_add, div_eq_inv_mul, two_mul]
  have := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at this
  gcongr; exact this
theorem norm_sq_le {v : Vec 257} {b : ℝ} (h : ∀ t, |v t| ≤ b) : ‖v‖ ^ 2 ≤ 257 * b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _t : Fin 257, b ^ 2 := Finset.sum_le_sum fun t _ => sq_le_sq' (neg_le_of_abs_le (h t)) (le_of_abs_le (h t))
    _ = _ := by simp

/-- `x ↦ (1 - e) x + e ⟨p, x⟩ p`. -/
def shrinkL {n : ℕ} (e : ℝ) (p : Vec n) : Vec n →L[ℝ] Vec n :=
  (1 - e) • ContinuousLinearMap.id ℝ _ + e • (innerSL ℝ p).smulRight p
theorem shrinkL_apply {n : ℕ} (e : ℝ) (p x : Vec n) : shrinkL e p x = (1 - e) • x + (e * ⟪p, x⟫) • p := by
  simp [shrinkL, mul_smul]
theorem det_shrinkL {n : ℕ} {e : ℝ} (he : e ≠ 1) {p : Vec (n + 1)} (hp : ‖p‖ = 1) : (shrinkL e p).det = (1 - e) ^ n := by
  have h : 1 - e ≠ 0 := sub_ne_zero.2 he.symm
  have m : LinearMap.toMatrix (PiLp.basisFun 2 ℝ _) (PiLp.basisFun 2 ℝ _) (shrinkL e p : Vec (n + 1) →ₗ[ℝ] Vec (n + 1)) =
      (1 - e) • (1 + Matrix.replicateCol Unit ((e / (1 - e)) • p.ofLp) * Matrix.replicateRow Unit p.ofLp) := by
    ext i j
    simp [LinearMap.toMatrix_apply, shrinkL_apply, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply]
    split_ifs <;> field_simp
    ring
  have d : p.ofLp ⬝ᵥ p.ofLp = 1 := by
    have := EuclideanSpace.real_norm_sq_eq p
    rw [hp] at this
    simp only [dotProduct, ← sq, ← this, one_pow]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ _), m, Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, d, Fintype.card_fin, pow_succ, smul_eq_mul]
  field_simp; ring

def shrink {e : ℝ} (he : e ≠ 1) {p : Vec 257} (hp : ‖p‖ = 1) : Vec 257 ≃ᵐ Vec 257 where
  toFun := shrinkL e p
  invFun y := (1 - e)⁻¹ • (y - (e * ⟪p, y⟫) • p)
  left_inv x := by
    have h : 1 - e ≠ 0 := sub_ne_zero.2 he.symm
    have i : ⟪p, shrinkL e p x⟫ = ⟪p, x⟫ := by
      rw [shrinkL_apply, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
    simp only [i]
    rw [shrinkL_apply, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h, one_smul]
  right_inv y := by
    have h : 1 - e ≠ 0 := sub_ne_zero.2 he.symm
    have i : ⟪p, (1 - e)⁻¹ • (y - (e * ⟪p, y⟫) • p)⟫ = ⟪p, y⟫ := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]; field_simp
    simp only [shrinkL_apply, i]
    rw [smul_smul, mul_inv_cancel₀ h, one_smul, sub_add_cancel]
  measurable_toFun := (shrinkL e p).continuous.measurable
  measurable_invFun := by
    show Measurable fun y : Vec 257 => (1 - e)⁻¹ • (y - (e * ⟪p, y⟫) • p)
    fun_prop

theorem norm_shrinkL {n : ℕ} (e : ℝ) {p : Vec n} (hp : ‖p‖ = 1) (x : Vec n) :
    ‖shrinkL e p x‖ ^ 2 = ‖x‖ ^ 2 - e * (2 - e) * (‖x‖ ^ 2 - ⟪p, x⟫ ^ 2) := by
  rw [shrinkL_apply, norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, hp, real_inner_comm p x,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]; ring

/-- The normal measure of the image, where the map shortens a vector by little. -/
theorem gauss_shrink {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) {p : Vec 257} (hp : ‖p‖ = 1) {E : Set (Vec 257)} (hE : MeasurableSet E)
    (near : ∀ x ∈ E, ‖x‖ ^ 2 - ⟪p, x⟫ ^ 2 ≤ 1) :
    .ofReal ((1 - e) ^ 256) * stdGaussian (Vec 257) E ≤ stdGaussian (Vec 257) (shrink h1.ne hp '' E) ∧
      stdGaussian (Vec 257) (shrink h1.ne hp '' E) ≤ stdGaussian (Vec 257) E := by
  have hc := (gaussC_pos 257).le
  have h2 : 0 ≤ 1 - e := sub_nonneg.2 h1.le
  rw [stdGaussian_eq_withDensity, withDensity_apply _ hE,
    withDensity_apply _ ((shrink h1.ne hp).measurableEmbedding.measurableSet_image.2 hE),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE (f := shrink h1.ne hp) (f' := fun _ => shrinkL e p)
      (fun x _ => (shrinkL e p).hasFDerivWithinAt) (shrink h1.ne hp).injective.injOn,
    det_shrinkL h1.ne hp, abs_of_nonneg (pow_nonneg h2 _), ← lintegral_const_mul _ (by fun_prop)]
  have key (x) : ‖shrink h1.ne hp x‖ ^ 2 = _ := norm_shrinkL e hp x
  have pos (x : Vec 257) : 0 ≤ ‖x‖ ^ 2 - ⟪p, x⟫ ^ 2 := by
    have := abs_real_inner_le_norm p x
    rw [hp, one_mul] at this
    exact sub_nonneg.2 (sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this))
  have h3 : 0 ≤ e * (2 - e) := mul_nonneg h0 (by linarith)
  refine ⟨setLIntegral_mono' hE fun x _ => ?_, setLIntegral_mono' hE fun x hx => ?_⟩
  · refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc)) _
    rw [key]; linarith [mul_nonneg h3 (pos x)]
  · rw [← ENNReal.ofReal_mul (pow_nonneg h2 _), mul_left_comm]
    gcongr
    have a : (1 - e) ^ 256 ≤ Real.exp (-e) :=
      (pow_le_of_le_one h2 (by linarith) (by norm_num)).trans (by linarith [Real.add_one_le_exp (-e)])
    refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, key]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left (near x hx) h3, sq_nonneg e]

/-- A unit vector near the cube around `a` moves toward the point `p`, which lies well inside. -/
theorem shrink_unit {e s : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) {u p : Vec 257} (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) {a : Fin 257 → ℤ}
    (s0 : 1 / 2 ≤ s) (s1 : s ≤ 0.5001) (ua : ∀ t, |2 ^ 12 * u t - a t| ≤ s) (pa : ∀ t, |2 ^ 12 * p t - a t| ≤ 3 / 8) :
    1 - ⟪p, u⟫ ^ 2 ≤ 197 / 2 ^ 24 ∧ shrinkL e p u ≠ 0 ∧ (∀ t, |2 ^ 12 * dirn (shrinkL e p u) t - a t| ≤ s - e / 10) ∧
      ‖dirn (shrinkL e p u) - u‖ ≤ 14.1 / 2 ^ 12 * e := by
  have hd (t) : |(u - p) t| ≤ 0.8751 / 2 ^ 12 := by
    have a₁ := abs_le.1 (ua t); have a₂ := abs_le.1 (pa t)
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]
  have hd₂ := norm_sq_le hd
  rw [norm_sub_sq_real, hu, hp, real_inner_comm] at hd₂
  have hN := norm_shrinkL e hp u
  have hc : ⟪p, u⟫ ≤ 1 := by simpa [hu, hp] using real_inner_le_norm p u
  have hw : ‖u - ⟪p, u⟫ • p‖ ^ 2 = 1 - ⟪p, u⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu, hp, real_inner_comm p u, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have ev := shrinkL_apply e p u
  rw [hu] at hN
  generalize shrinkL e p u = v at hN ev ⊢
  obtain ⟨D, hD⟩ : ∃ D, ⟪p, u⟫ = 1 - D := ⟨1 - ⟪p, u⟫, by ring⟩
  rw [hD] at hd₂ hN hc hw ev ⊢
  have D0 : 0 ≤ D := by linarith
  have D1 : D ≤ 98.5 / 2 ^ 24 := by norm_num at hd₂ ⊢; linarith
  have c2 : 1 - (1 - D) ^ 2 ≤ 197 / 2 ^ 24 := by nlinarith [sq_nonneg D]
  obtain ⟨y, hy⟩ : ∃ y, y = e * D := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ mul_nonneg h0 D0
  have y1 : y ≤ 98.5 / 2 ^ 24 * e := by rw [hy, mul_comm]; gcongr
  have y2 : y ≤ 0.00001 := by linarith
  have hN' : ‖v‖ ^ 2 = 1 - y * ((2 - e) * (2 - D)) := by rw [hN, hy]; ring
  have q0 : 0 ≤ (2 - e) * (2 - D) := mul_nonneg (by linarith) (by linarith)
  have q1 : (2 - e) * (2 - D) ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have N1 : ‖v‖ ≤ 1 := le_of_abs_le (abs_le_of_sq_le_sq (by nlinarith [mul_nonneg y0 q0]) zero_le_one)
  have N0 : 1 - 2.0001 * y ≤ ‖v‖ := le_of_abs_le (abs_le_of_sq_le_sq (by
    nlinarith [mul_le_mul_of_nonneg_left q1 y0, mul_le_mul_of_nonneg_left y2 y0]) (norm_nonneg _))
  have Np : 0 < ‖v‖ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, ‖v‖⁻¹ = 1 + l := ⟨‖v‖⁻¹ - 1, by ring⟩
  have l0 : 0 ≤ l := by linarith [(one_le_inv₀ Np).2 N1]
  have l1 : l ≤ 2.001 * y := by
    have : ‖v‖⁻¹ ≤ 1 + 2.001 * y := by
      rw [inv_le_iff_one_le_mul₀ Np]
      nlinarith [mul_le_mul_of_nonneg_left N0 (by linarith : 0 ≤ 1 + 2.001 * y), mul_le_mul_of_nonneg_left y2 y0]
    linarith
  refine ⟨c2, norm_pos_iff.1 Np, fun t => ?_, ?_⟩
  · have p1 : |p t| ≤ 1 := hp ▸ PiLp.norm_apply_le p t
    have eq : 2 ^ 12 * dirn v t - a t = (1 - e) * (2 ^ 12 * u t - a t) + e * (2 ^ 12 * p t - a t) +
        2 ^ 12 * (p t * (l - y) + l * ((1 - e) * (u - p) t - y * p t)) := by
      rw [dirn, hl, ev, hy]; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have b₁ : |(1 - e) * (2 ^ 12 * u t - a t)| ≤ (1 - e) * s := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_left (ua t) (by linarith)
    have b₂ : |e * (2 ^ 12 * p t - a t)| ≤ e * (3 / 8) := by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left (pa t) h0
    have b₃ : |p t * (l - y)| ≤ 1 * (1.001 * y) := by
      rw [abs_mul]; exact mul_le_mul p1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
    have b₄ : |(1 - e) * (u - p) t| ≤ 1 * (0.8751 / 2 ^ 12) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hd t) (abs_nonneg _) zero_le_one
    have b₅ : |y * p t| ≤ y * 1 := by rw [abs_mul, abs_of_nonneg y0]; exact mul_le_mul_of_nonneg_left p1 y0
    have b₆ : |l * ((1 - e) * (u - p) t - y * p t)| ≤ 2.001 * y * 0.0003 := by
      rw [abs_mul, abs_of_nonneg l0]
      exact mul_le_mul l1 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by linarith)
    have b₇ := mul_le_mul_of_nonneg_left s0 h0
    rw [eq, abs_le]
    obtain ⟨_, _⟩ := abs_le.1 b₁; obtain ⟨_, _⟩ := abs_le.1 b₂; obtain ⟨_, _⟩ := abs_le.1 b₃; obtain ⟨_, _⟩ := abs_le.1 b₆
    constructor <;> linarith
  · have eq : dirn v - u = l • v - e • (u - (1 - D) • p) := by
      rw [dirn, hl, add_smul, one_smul, add_comm v, add_sub_assoc, sub_eq_add_neg (l • v)]
      congr 1; rw [ev]; module
    have w : ‖u - (1 - D) • p‖ ≤ 14.04 / 2 ^ 12 := le_of_abs_le (abs_le_of_sq_le_sq (by rw [hw]; linarith) (by norm_num))
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg l0, Real.norm_of_nonneg h0]
    linarith [mul_le_mul_of_nonneg_left N1 l0, mul_le_mul_of_nonneg_left w h0]

end Glaze.Game.Fixed.Dir
