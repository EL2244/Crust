import MoulinMajority.Sealed.OnBytes.Statement
/-! # The sealed game on bytes: corrupt parties and forked signers, counted together

The bounds of `OnBytes/Statement` ask that each session of each key keeps an honest signer whose steps lie on one line. This file gives the count that
meets this budget in the game on bytes: with f fixed at (T - 1)/2, the bound on corrupt parties in a committee, and at most e honest signers whose steps fork in each
session, f + e below the threshold suffices. The count ranges over all sessions of all keys, as the budget does, and a copy that only drops is a fork once it and another
process have taken that step under one identifier. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Common Common.Threshold
open MoulinMajority.Sessions (types)
variable {G : Setup} {V α : Type} (N : Setting G V)

/-- The chance of reaching a goal with at most e forked honest signers in each session. -/
def reachForked (e : ℕ → ℕ) (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ Forked N.form (asRead g).log e)) A
/-- Where f + e is below the threshold of each committee, a forgery or a right secret with at most e forked signers in each session lies within the budget. -/
def BytesBorne : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (e : ℕ → ℕ), G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ level A, reachForked N e ((model N.form).unapproved level) A ≤ forgeryOnBytes N level A) ∧ ∀ A, reachForked N e found A ≤ exposureOnBytes N A
end MoulinMajority.Sealed.OnBytes
