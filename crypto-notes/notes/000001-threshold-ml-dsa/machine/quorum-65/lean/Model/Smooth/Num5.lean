import Model.Smooth.Widths3
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def MeanLe (σ₁ σ₂ X : Nat) : Prop :=
  (Noise.avgVec 𝐪ₙ 7680 (fun v => kap 2816 1536 (tv ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phi (matOf v))) - 1)
    * ((2 ^ X : Nat) : ℝ) ≤ 1

theorem meanLe_of_chk {σ₁ m₁ σ₂ m₂ X : Nat} (h1 : 200 ≤ σ₁) (h2 : 200 ≤ σ₂) (hX : X ≤ 5000)
    (h : ∀ i, i < 256 → W.chk σ₁ m₁ σ₂ m₂ X (i + 1) = true) : MeanLe σ₁ σ₂ X := W.mean_of_chk h1 h2 hX h

theorem mean_small_whole : MeanLe 11432 1809 2283 :=
  meanLe_of_chk (by decide) (by decide) (by decide) W.chk_whole

end Sm
