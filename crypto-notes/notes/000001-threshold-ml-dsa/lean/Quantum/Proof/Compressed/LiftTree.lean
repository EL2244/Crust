import Quantum.Proof.Compressed.LiftCall
import Quantum.Proof.Compressed.LiftReal

/-! # Signs and monotonicity

Norms, chances and potentials are not negative, and `Thin` is monotone in its bound. -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

theorem nrm_nonneg (Ψ : B → (C → V) → ℂ) : 0 ≤ nrm Ψ := by unfold nrm; positivity

theorem rho_nonneg (θ : C → ℝ) (Ψ : B → (C → V) → ℂ) (D : DB C V) : 0 ≤ rho θ Ψ D := by
  unfold rho; positivity

theorem rough_nonneg (j : C) (f : (C → V) → ℂ) : 0 ≤ rough j f := by unfold rough; positivity

theorem pot_nonneg {om : DB C V → ℝ} (h : ∀ D, 0 ≤ om D) (Rc : DB C V) (Ψ : B → (C → V) → ℂ) :
    0 ≤ pot om Rc Ψ := sum_nonneg fun D _ => mul_nonneg (h D) (rho_nonneg _ _ _)

theorem Thin.mono {Rc : DB C V} {m m' : ℕ} {Ψ : B → (C → V) → ℂ} (h : Thin Rc m Ψ) (hm : m ≤ m') :
    Thin Rc m' Ψ := fun D hD => (h D hD).trans (by exact_mod_cast hm)

end Compressed
