import Model.Lighter.Ana
import Model.Lighter.BrWide
import Model.Lighter.Sm2E
/-! Smoothing for the rows of parameters. -/
namespace Lighter
open Skel Sig E2E Sm
/-- The matrices for which w is not flat at the widths σ₁, σ₂. -/
noncomputable def Level.bad (Λ : Level) (σ₁ σ₂ : Nat) : Mat → Bool := Sm2.badL Λ.k Λ.l σ₁ σ₂
def Row.Flat (R : Row) (bad : Mat → Bool) : Prop :=
  ∀ A, bad A = false → ∀ f, 1 ≤ f → f ≤ 63 → ∀ x xa, Dom (1 + 1 / 2 ^ 81) ((R.rounded f x xa).map (R.abar A)) R.flat
theorem rare44 : level44.matLaw.Pr (level44.bad 14000 5000) ≤ 1 / 2 ^ 1000 := Sm2.rare _ _ _ Sm2.share44
end Lighter
