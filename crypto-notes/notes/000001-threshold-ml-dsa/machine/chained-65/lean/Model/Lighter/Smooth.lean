import Model.Lighter.Ana
import Model.Lighter.Wide
import Model.Lighter.Sm2E
/-! Smoothing for the rows of parameters. -/
namespace Lighter
open Skel Sig E2E Sm
/-- The matrices for which w is not flat at the widths σ₁, σ₂. -/
noncomputable def Level.bad (Λ : Level) (σ₁ σ₂ : Nat) : Mat → Bool := Sm2.badL Λ.k Λ.l σ₁ σ₂
def Row.Flat (R : Row) (bad : Mat → Bool) : Prop :=
  ∀ A, bad A = false → ∀ f, 1 ≤ f → f ≤ 63 → ∀ x xa, Dom (1 + 1 / 2 ^ 81) ((R.rounded f x xa).map (R.abar A)) R.flat
theorem smooth65 : level65.matLaw.Pr (level65.bad 70000 7800) ≤ 1 / 2 ^ 1000 ∧ row65.Flat (level65.bad 70000 7800) ∧ row65p.Flat (level65.bad 70000 7800) :=
  ⟨Sm2.rare _ _ _ Sm2.share65, Sm2.flat_of wide65 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
   Sm2.flat_of wide65p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
theorem smooth87 : level87.matLaw.Pr (level87.bad 69000 7000) ≤ 1 / 2 ^ 1000 ∧ row87.Flat (level87.bad 69000 7000) :=
  ⟨Sm2.rare _ _ _ Sm2.share87, Sm2.flat_of wide87 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
end Lighter
