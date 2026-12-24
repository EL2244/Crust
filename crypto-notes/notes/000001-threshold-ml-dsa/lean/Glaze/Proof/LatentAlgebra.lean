import Glaze.Statement.Latent

/-! # Glaze, lemma 2: the linear algebra of the padded latent -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace Matrix

lemma inner_vec {n : ℕ} (x y : Vec n) : ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma toEuclideanLin_vec {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (v : Vec n) :
    WithLp.ofLp (Matrix.toEuclideanLin M v) = M *ᵥ WithLp.ofLp v := rfl

/-- `⟨x, M v⟩ = ⟨Mᵀ x, v⟩`. -/
lemma inner_toEuclideanLin {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (x : Vec k) (v : Vec n) :
    ⟪x, Matrix.toEuclideanLin M v⟫ = ⟪Matrix.toEuclideanLin Mᵀ x, v⟫ := by
  rw [inner_vec, inner_vec, toEuclideanLin_vec, toEuclideanLin_vec, dotProduct_mulVec, ← mulVec_transpose]

namespace Party
variable {d m : ℕ} (P : Party d m)

/-- The vector `(v, 0)` of the latent space. -/
def ext (v : Vec m) : Vec (m + 1) := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0)

lemma inner_ext (v : Vec m) (g : Vec (m + 1)) : ⟪ext v, g⟫ = ⟪v, head g⟫ := by
  rw [inner_vec, inner_vec]
  simp only [ext, head, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]

lemma inner_ext_ext (u v : Vec m) : ⟪ext u, ext v⟫ = ⟪u, v⟫ := by
  rw [inner_ext]; congr 1; ext i; simp [ext, head]

lemma inner_key_ext (v : Vec m) : ⟪P.key, ext v⟫ = ⟪P.kc, v⟫ := by
  rw [real_inner_comm, inner_ext, real_inner_comm]; congr 1; ext i; simp [key, head]

lemma norm_key_sq (h : P.Ok) : ‖P.key‖ ^ 2 = P.len ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec]
  simp only [key, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hkc : ‖P.kc‖ ^ 2 = ∑ i, WithLp.ofLp P.kc i * WithLp.ofLp P.kc i := by
    rw [← real_inner_self_eq_norm_sq, inner_vec]; rfl
  have hpad : P.pad * P.pad = P.len ^ 2 - ‖P.kc‖ ^ 2 := by
    rw [pad, Real.mul_self_sqrt]
    have := h.2.2.1
    nlinarith [norm_nonneg P.kc]
  rw [hpad, ← hkc]; ring

/-- `X κ⁻¹ (κ c) = X c`. -/
lemma lift_kc (h : P.Ok) : Matrix.toEuclideanLin P.lift P.kc = P.shift := by
  ext i
  simp only [toEuclideanLin_vec, lift, kc, shift, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ h.2.1, Matrix.mul_one]

end Party


end Glaze
