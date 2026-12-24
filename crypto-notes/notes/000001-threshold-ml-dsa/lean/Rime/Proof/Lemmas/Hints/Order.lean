import Rime.Proof.Lemmas.Hints.Defs

open Matrix

namespace Rime.Lemmas.Hints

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

end Rime.Lemmas.Hints
