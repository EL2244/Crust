import MoulinHelped.Sealed.OnBytes.Statement
/-! # The sealed game of helped Moulin on bytes: corrupt parties and forked signers, counted together

The bounds of `OnBytes/Statement` ask that each session of each key keeps an honest signer whose steps lie on one line. A batch has T signers, so this budget is a count: in each
session the corrupt signers and the honest signers whose steps fork are together fewer than T (`BytesFew`). Helpers count for nothing. The count of Corollary D
of proofs/resets-moulin-majority.md, taken session by session, does not read
who is corrupt: with f the bound on corrupt parties of the committee and at most e forked honest signers in each session, f + e below the threshold suffices (`BytesBorne`). At
f = T - 1 this leaves e = 0. Both counts range over all sessions of all keys, as the budget does, and no clock is modelled. A copy that only drops is a fork once it and another
process have taken that step under one identifier. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Common Common.Threshold
open MoulinHelped.Sessions (types)
variable {G : Setup} {V α : Type} (N : Setting G V)

/-- The chance of reaching a goal with at most e forked honest signers in each session. -/
def reachForked (e : ℕ → ℕ) (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ Forked N.form (asRead g).log e)) A
/-- Where f + e is below the threshold of each committee, a forgery or a right secret with at most e forked signers in each session lies within the budget. -/
def BytesBorne : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (e : ℕ → ℕ), G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ level A, reachForked N e ((model N.form).unapproved level) A ≤ forgeryOnBytes N level A) ∧ ∀ A, reachForked N e found A ≤ exposureOnBytes N A
/-- The chance of reaching a goal while, in each session, the corrupt signers and the forked honest signers are together fewer than the threshold. -/
def reachFew (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ FewForks N.form (asRead g).log)) A
/-- This count is the budget. -/
def BytesFew : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Ok →
  (∀ level A, reachFew N ((model N.form).unapproved level) A = forgeryOnBytes N level A) ∧ ∀ A, reachFew N found A = exposureOnBytes N A
end MoulinHelped.Sealed.OnBytes
