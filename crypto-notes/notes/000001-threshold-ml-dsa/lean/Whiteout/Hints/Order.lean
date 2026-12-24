import Whiteout.Hints.Defs
/-! # Order facts on covariances -/

open Matrix
namespace AdaptiveHints.Proof
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem bridge_cov_psd_iff {P : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (C : Matrix κ ι ℝ)
    (hP : P.PosDef) (hΓ : Γ.PosDef) :
    (P - Cᵀ * Γ⁻¹ * C).PosSemidef ↔ (Γ - C * P⁻¹ * Cᵀ).PosSemidef := by
  letI := hP.isUnit.invertible
  letI := hΓ.isUnit.invertible
  have h1 := Matrix.PosDef.fromBlocks₁₁ (Cᵀ) Γ hP
  have h2 := Matrix.PosDef.fromBlocks₂₂ P (Cᵀ) hΓ
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h1 h2
  exact h2.symm.trans h1

theorem bridge_cov_psd {P : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} {C : Matrix κ ι ℝ}
    (hP : P.PosDef) (hΓ : Γ.PosDef) (h : (P - Cᵀ * Γ⁻¹ * C).PosSemidef) :
    (Γ - C * P⁻¹ * Cᵀ).PosSemidef :=
  (bridge_cov_psd_iff C hP hΓ).1 h

theorem delta_psd {Γ : Matrix κ κ ℝ} (C : Matrix κ ι ℝ) (hΓ : Γ.PosDef) :
    (Cᵀ * Γ⁻¹ * C).PosSemidef := by
  have := hΓ.inv.posSemidef.conjTranspose_mul_mul_same C
  simpa only [conjTranspose_eq_transpose_of_trivial] using this

omit [DecidableEq ι] in
theorem neg_quad_psd_iff {G : Matrix κ κ ℝ} (C : Matrix κ ι ℝ) (hG : G.PosDef) :
    (-(Cᵀ * G * C)).PosSemidef ↔ C = 0 := by
  classical
  constructor
  · intro h
    have key : ∀ v : ι → ℝ, C *ᵥ v = 0 := by
      intro v
      by_contra hv
      have h1 := hG.dotProduct_mulVec_pos hv
      have h2 := h.dotProduct_mulVec_nonneg v
      simp only [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec] at h1 h2
      rw [dotProduct_mulVec, vecMul_transpose] at h2
      linarith
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    simpa using this
  · rintro rfl
    simpa using PosSemidef.zero

theorem bridge_order_iff {P : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (C : Matrix κ ι ℝ)
    (hP : P.PosDef) (hΓ : Γ.PosDef) {x : ℝ} (hx : 0 ≤ x) :
    (x • P - Cᵀ * Γ⁻¹ * C).PosSemidef ↔ (x • Γ - C * P⁻¹ * Cᵀ).PosSemidef := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_smul, zero_sub]
    rw [neg_quad_psd_iff C hΓ.inv]
    have := neg_quad_psd_iff (Cᵀ) hP.inv
    rw [transpose_transpose] at this
    rw [this]
    exact (transpose_eq_zero).symm
  · have hxP : (x • P).PosDef := hP.smul hx
    rw [bridge_cov_psd_iff C hxP hΓ]
    have hinv : (x • P)⁻¹ = x⁻¹ • P⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hx.ne',
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hP.isUnit), one_smul]
    have e1 : x • Γ - C * P⁻¹ * Cᵀ = x • (Γ - C * (x • P)⁻¹ * Cᵀ) := by
      rw [hinv, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hx.ne',
        one_smul]
    have e2 : Γ - C * (x • P)⁻¹ * Cᵀ = x⁻¹ • (x • Γ - C * P⁻¹ * Cᵀ) := by
      rw [e1, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
    constructor
    · intro h; rw [e1]; exact h.smul hx.le
    · intro h; rw [e2]; exact h.smul (inv_nonneg.2 hx.le)

theorem bridge_cov_ge_eta {P : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} {C : Matrix κ ι ℝ}
    (hP : P.PosDef) (hΓ : Γ.PosDef) {η : ℝ} (hη : η ≤ 1)
    (h : ((1 - η) • P - Cᵀ * Γ⁻¹ * C).PosSemidef) :
    (Γ - C * P⁻¹ * Cᵀ - η • Γ).PosSemidef := by
  have := (bridge_order_iff C hP hΓ (sub_nonneg.2 hη)).1 h
  convert this using 1
  rw [sub_smul, one_smul]; abel

theorem delta_le_of_kappa {P D : Matrix ι ι ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : (P - D - k • D).PosSemidef) : ((1 - k / (k + 1)) • P - D).PosSemidef := by
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have := h.smul (inv_nonneg.2 hk1.le)
  convert this using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end AdaptiveHints.Proof
