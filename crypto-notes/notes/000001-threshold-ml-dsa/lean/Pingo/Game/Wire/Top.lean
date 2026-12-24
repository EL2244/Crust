import Pingo.Game.Wire.Assemble
import Pingo.Game.Wire.Step.Oracle
import Pingo.Game.Wire.Step.Ideal
import Pingo.Game.Wire.Step.Roots
import Pingo.Game.Wire.Step.Toss
import Pingo.Game.Wire.Step.Commit
import Pingo.Game.Wire.Step.Score
import Pingo.Game.Wire.Step.Reveal
import Pingo.Game.Wire.Step.Prove
import Pingo.Game.Wire.Step.Answer
import Pingo.Game.Wire.Minted
import Pingo.Game.Wire.Joins
import Pingo.Game.Wire.Rare
import Pingo.Game.Wire.MirrorCounts
import Pingo.Game.Wire.CostWire
import Pingo.Game.Wire.CostReduction

/-! # Pingo: from the protocol to the outer layer over the true inner game -/
namespace Pingo.Game
open Common Common.Threshold

theorem keeps_all (h₁ : KeepsOracle) (h₂ : KeepsIdeal) (h₃ : KeepsCommand) (h₄ : KeepsCoins) (h₅ : KeepsRoots) (h₆ : KeepsToss)
    (h₇ : KeepsReady) (h₈ : KeepsCommit) (h₉ : KeepsReveal) (h₁₀ : KeepsScore) (h₁₁ : KeepsProve) (h₁₂ : KeepsAnswer)
    (Γ : Family) (X : Ctx Γ) : ∀ x, X.Keeps x
  | .oracle z => h₁ Γ X z
  | .ideal who x => (h₂ Γ X).1 who x
  | .corrupt i => (h₂ Γ X).2 i
  | .step i n (.inl t) => h₃ Γ X i n t
  | .step i n (.inr (.coins y)) => h₄ Γ X i n y
  | .step i n (.inr .roots) => h₅ Γ X i n
  | .step i n (.inr (.toss m)) => h₆ Γ X i n m
  | .step i n (.inr (.ready a)) => h₇ Γ X i n a
  | .step i n (.inr (.commit b)) => h₈ Γ X i n b
  | .step i n (.inr (.reveal m b cm x)) => h₉ Γ X i n m b cm x
  | .step i n (.inr (.score b sd)) => h₁₀ Γ X i n b sd
  | .step i n (.inr (.prove b k o)) => h₁₁ Γ X i n b k o
  | .step i n (.inr (.answer b k c o π)) => h₁₂ Γ X i n b k c o π

theorem follows : Follows := assembles stays (keeps_all keepsOracle keepsIdeal keepsCommand keepsCoins keepsRoots keepsToss keepsReady
  keepsCommit keepsReveal keepsScore keepsProve keepsAnswer)

theorem wireHop : WireHop := joins follows minted (rare mirrorCounts)
end Pingo.Game
