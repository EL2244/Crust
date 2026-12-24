import Model.Smooth.Widths3
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def MeanLe (σ₁ σ₂ X : Nat) : Prop :=
  (Noise.avgVec 𝐪ₙ 14336 (fun v => kap 3840 2048 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v))) - 1)
    * ((2 ^ X : Nat) : ℝ) ≤ 1

end Sm
