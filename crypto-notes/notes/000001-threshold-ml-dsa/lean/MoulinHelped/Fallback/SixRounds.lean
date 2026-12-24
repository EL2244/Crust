import MoulinHelped.Fallback.Statement
/-! # The fallback: accepted attempts of six rounds are true

The claim ties the coordinator's own lists to Model/Correct, in plain and packed batches, between four-round phases. It speaks of
accepted attempts alone. That an attempt is short is not claimed: a corrupt rounding party can spoil it before the commit point,
and only the audit guards against this. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- The lists accept the attempt of v, and v is not a complete phase of a ready batch whose response is y plus the offset plus
c s1 under the one valid key, with a valid signature if the attempt is short. -/
def untrue (z : GameState G) (v : Phase G) : Box.X Bool := do
  let A ← call (Box.Ora.a v.key.rho); let pk := v.key.pk A; let mu ← digest hash pk v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  let (some p, some wt) := (pick v.τ, v.digits A v.τ) | pure false
  let σ := assemble pk wt p (v.z pick p); let ok ← KeyOnly.accepts hash 55 pk v.msg σ
  pure (decide (v.τ ∈ v.taken pick ∧ ¬ ∃ no a o, let u := { v with no := no }; u.Completed z A pick a o ∧ u.Signs z A a o p σ ok))
/-- Under a reported key, each accepted attempt of a six-round phase that ended with no
finding has the true response. -/
def SixRoundsTrue : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y z => do
  let l ← y.2.ended.mapM fun v => each 32 fun τ => untrue z (v.1 τ)
  pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n L) ≤ Tight.blameError G
end MoulinHelped.Fallback
