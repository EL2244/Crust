import LatticeFold.Agreement
/-! The classical part of the lemma on the planted key. -/
open Finset Matrix
noncomputable section
namespace LatticeFold
open Classical
namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t : ℕ} {γ : ℝ}

/-- A half that is independent of the opening is seldom loud. -/
theorem loud_le (P : Par p h Q t γ) (χ : Noise γ) (μ2 : Idx m n t → R) (o : (Idx m n t → R) × R) :
    mean (roww χ) (fun σ : Fin t → Row χ h m n => if c.Loud χ μ2 P.ϱ1 σ o then 1 else 0) ≤ Real.exp (-P.u) := by
  convert c.loud_le' P χ (cen μ2 o.1 o.2) using 3
  congr

/-- Unless Δ is bad, openings on which both halves are quiet agree on the planted function. -/
theorem agree (P : Par p h Q t γ) (hl : c.Short P.lam) (s : Fin f) : ∃ Bad : (Fin t → c.F s) → Prop,
    unif (fun Δ => if Bad Δ then 1 else 0) ≤ P.δ ∧
    ∀ (χ : Noise γ) (μ2 : Idx m n t → R) (A : Matrix (Fin n) (Fin m) Rp) (σ0 σ1 : Fin t → Row χ h m n) Δ l U o o',
      ¬ Bad Δ → c.Opens μ2 P.τ P.β (key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l)) U o →
      c.Opens μ2 P.τ P.β (key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l)) U o' →
      ¬ c.Loud χ μ2 P.ϱ1 σ0 o → ¬ c.Loud χ μ2 P.ϱ1 σ1 o → ¬ c.Loud χ μ2 P.ϱ1 σ0 o' → ¬ c.Loud χ μ2 P.ϱ1 σ1 o' →
      c.dot s l (c.view o) = c.dot s l (c.view o') := c.agree' P hl s
end Cyc
end LatticeFold
