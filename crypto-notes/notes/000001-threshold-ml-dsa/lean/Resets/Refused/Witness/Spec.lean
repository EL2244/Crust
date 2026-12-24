import Resets.Refused.Statement
import Resets.Witness.Copy
/-! # A witness and a control on the guarded form

The toy has one party, a verifier that accepts all, and steps that ignore each input. -/
noncomputable section
namespace Resets.Refused.Witness
open Classical Finset Function Common Common.Threshold Resets.Toy

abbrev idle : Sessions τ Empty fun _ => Unit where
  In := Unit
  Out := Unit
  Store := Unit
  Mem := Unit
  Coins := Unit
  setup := pure ((), fun _ => ())
  card _ i := i
  given _ _ := True
  coins := .pure ()
  fresh := ()
  next _ _ _ _ _ _ := .ret (((), []), ())
  tossed _ _ _ _ _ _ := trivial
  verify _ _ _ _ := pure True
  echo _ _ := none
abbrev model : Model (idle.guarded U) := .static fun _ => 0
/-- The command to move the key to a committee with no party and threshold 0. -/
def leave : Command τ := .reshare hold ⟨0, ∅, 0⟩ ()
def tell (x : Command τ ⊕ idle.Order U) : Prog (Move (idle.guarded U)) Move.Reply Unit := do
  let _ ← call (R := Move.Reply) (Move.step (S := idle.guarded U) () 0 x)
/-- One command, then a forgery. -/
def spoil : Adversary (idle.guarded U) (Forgery τ) := fun _ => do tell (.inl leave); pure ⟨hold, (), ()⟩
/-- The same command, run by a copied process in a session that does nothing else. -/
def copied : Adversary (idle.guarded U) (Forgery τ) := fun _ => do
  tell (.inl leave); tell (.inr (.start 0 head)); tell (.inr (.copy 0 1)); tell (.inr (.offer 0 fun _ => (0, .inl leave)))
  tell (.inr (.go 0)); pure ⟨hold, (), ()⟩
/-- The toy meets Unread, and its guarded form does not meet the condition of the swap. With nobody corrupt, at level 0, one
command before a forgery has chance 0 in the claim as it stands and 1 on the log with voided commands. If a copied process
runs the command, the budget ends the count, and the chance is 0 again. -/
def Won : Prop := Unread idle ∧ ¬ model.Deaf ∧ model.adv .closed ∅ (within (model.unapproved 0)) spoil = 0 ∧
  model.adv .closed ∅ (within (model.unapproved 0).voided) spoil = 1 ∧
  model.adv .closed ∅ (within (model.unapproved 0).voided) copied = 0
end Resets.Refused.Witness
