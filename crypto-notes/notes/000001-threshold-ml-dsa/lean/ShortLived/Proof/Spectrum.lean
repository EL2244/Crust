import ShortLived.Statement.Bound
import Common.Tools.ChallengePsd
import Common.HintMlwe.Proof.Covariance
/-! # A bound at the roots makes the covariance of the hints positive semidefinite

If the values `|c_i(ζ)|²` of any integer polynomials sum to at most `B` at each root of `X^256 + 1`, then `|C v|² ≤ B |v|²` for
the matrix `C` that stacks the products by them, and so `B - CᵀC` and `ω (1 - C Cᵀ/B)` are positive semidefinite. -/
noncomputable section
namespace ShortLived
open Common Common.Challenge Matrix Finset
variable {m n : ℕ}

theorem stack_mulVec (cs : Fin n → Fin 256 → ℤ) (y : Vec m ℝ) (i : Fin n × Fin (m * 256)) :
    (stack m cs *ᵥ y) i = scale (cs i.1) y i.2 := by
  simp only [stack, mulVec, dotProduct, of_apply]
  exact Gauss.scale_single _ y i.2

/-- The sums of `|c_i(ζ_j)|²` stay under `B` at all 256 roots. -/
def Under (B : ℝ) (cs : Fin n → Fin 256 → ℤ) : Prop := ∀ j : Fin 256, ∑ i, spec (cs i) (zeta j) ≤ B

theorem conv_bound {B : ℝ} {cs : Fin n → Fin 256 → ℤ} (h : Under B cs) (x : Fin 256 → ℝ) :
    ∑ i, ∑ e, conv (cs i) x e ^ 2 ≤ B * ∑ e, x e ^ 2 := by
  have hconv : ∀ c : Fin 256 → ℤ, ∑ e, conv c x e ^ 2 = (1 / 256) * ∑ j, spec c (zeta j) * ‖ev x j‖ ^ 2 := by
    intro c
    have := parseval (conv c x)
    simp_rw [ev_conv, norm_mul, mul_pow] at this
    simp only [spec]
    rw [this]; ring
  simp_rw [hconv]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hp := parseval x
  calc (1 / 256) * ∑ j, (∑ i, spec (cs i) (zeta j)) * ‖ev x j‖ ^ 2
      ≤ (1 / 256) * ∑ j, B * ‖ev x j‖ ^ 2 := by
        gcongr with j
        exact h j
    _ = B * ∑ e, x e ^ 2 := by rw [← Finset.mul_sum, hp]; ring

/-- `|C v|² ≤ B |v|²`. -/
theorem stack_bound {B : ℝ} {cs : Fin n → Fin 256 → ℤ} (h : Under B cs) (v : Vec m ℝ) :
    (stack m cs *ᵥ v) ⬝ᵥ (stack m cs *ᵥ v) ≤ B * (v ⬝ᵥ v) := by
  have hsplit : (stack m cs *ᵥ v) ⬝ᵥ (stack m cs *ᵥ v) =
      ∑ p : Fin m, ∑ i : Fin n, ∑ r : Fin 256, scale (cs i) v (finProdFinEquiv (p, r)) ^ 2 := by
    simp only [dotProduct, stack_mulVec, Fintype.sum_prod_type, ← sq]
    conv_lhs => enter [2, i]; rw [Gauss.sum_fpe (fun a => scale (cs i) v a ^ 2)]
    rw [Finset.sum_comm]
  rw [hsplit, dotProduct, Gauss.sum_fpe, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have e : ∀ i r, scale (cs i) v (finProdFinEquiv (p, r)) = conv (cs i) (fun e => v (finProdFinEquiv (p, e))) r :=
    fun i r => by simp only [scale, ringMul, Challenge.conv, Gauss.fpe_div, Gauss.fpe_mod]
  simp only [e, ← sq]
  exact conv_bound h _

/-- `B - CᵀC` is positive semidefinite. -/
theorem gram_psd {B : ℝ} {cs : Fin n → Fin 256 → ℤ} (h : Under B cs) :
    (B • 1 - (stack m cs)ᵀ * stack m cs).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    rw [transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_transpose]
  · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_mulVec, vecMul_transpose, smul_eq_mul, sub_nonneg]
    exact stack_bound h x

/-- `|Cᵀ x|² ≤ B |x|²`. -/
theorem stack_transpose_bound {B : ℝ} (hB : 0 ≤ B) {cs : Fin n → Fin 256 → ℤ} (h : Under B cs)
    (x : Fin n × Fin (m * 256) → ℝ) : ((stack m cs)ᵀ *ᵥ x) ⬝ᵥ ((stack m cs)ᵀ *ᵥ x) ≤ B * (x ⬝ᵥ x) := by
  set w := (stack m cs)ᵀ *ᵥ x
  have e : w ⬝ᵥ w = x ⬝ᵥ (stack m cs *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have cs' : (x ⬝ᵥ (stack m cs *ᵥ w)) ^ 2 ≤ (x ⬝ᵥ x) * ((stack m cs *ᵥ w) ⬝ᵥ (stack m cs *ᵥ w)) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hb := stack_bound h w
  have hx : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hw : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← e] at cs'
  have h2 : (w ⬝ᵥ w) ^ 2 ≤ (x ⬝ᵥ x) * (B * (w ⬝ᵥ w)) := cs'.trans (mul_le_mul_of_nonneg_left hb hx)
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- The covariance `ω (1 - C Cᵀ/B)` of `hintMeasure` is positive semidefinite. -/
theorem cov_psd {B ω : ℝ} (hB : 0 < B) (hω : 0 ≤ ω) {cs : Fin n → Fin 256 → ℤ} (h : Under B cs) :
    (ω • (1 - B⁻¹ • (stack m cs * (stack m cs)ᵀ))).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    rw [transpose_smul, transpose_sub, transpose_one, transpose_smul, transpose_mul, transpose_transpose]
  · rw [star_trivial, Gauss.quad_cov]
    have hb := stack_transpose_bound hB.le h x
    have : B⁻¹ * (((stack m cs)ᵀ *ᵥ x) ⬝ᵥ ((stack m cs)ᵀ *ᵥ x)) ≤ x ⬝ᵥ x := by
      rw [inv_mul_le_iff₀ hB]; exact hb
    exact mul_nonneg hω (by linarith)
end ShortLived
