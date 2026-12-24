import Common.Threshold.Refused.Statement.Bearing
/-! # The win that counts consent in the old role alone

A command to reshare starts a run as an old party or as a new one, and the game counts both as the consent of a member of
the old committee. If the rest of the command names the role, a claim can count the commands in the old role alone. A move
then counts as agreed once the members that were told to deal and the corrupt ones reach the threshold, and the key counts
as lost if such a move leads to a committee that the model does not bear.

If old marks each command that starts a dealer, this contains the loss that a protocol has on real steps, and it is larger. A command in the old role counts also if the
party refuses it or holds no share, so one such command beside T - 1 corrupt members still forces the loss. Members of a
committee that never took the key count as well, where specs/definitions.md counts holders. The line and the excused
messages are those of the game as it stands. So commands to join still count as consent on the line, and a holding of the
line with T corrupt parties excuses each message, which no claim here rules out. A consent counts for good. The file covers the levels above 0,
and no strong or one-more form. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (old : τ.Aux → Prop) (w : Log S)

/-- The holdings to which the key of h₀ was agreed to move by commands that old marks, step by step. -/
inductive Model.Dealt (h₀ : Holding τ) : Holding τ → Prop
  | first : Dealt h₀ h₀
  | next {h new aux} : Dealt h₀ h → old aux →
      M.Enough w h (w.Party · fun i => ∃ run, w.Started i run (.reshare h new aux)) → Dealt h₀ ⟨h.key, new⟩
/-- The key was born, and each of these holdings stays within the model's bound. -/
def Model.Keeps (h₀ : Holding τ) : Prop := w.Born h₀ ∧ ∀ h, M.Dealt old w h₀ h → M.Fit w h
/-- A valid signature under a key that is kept in this sense, where P holds. -/
def Model.forgedBy (P : Log S → Forgery τ → Prop) : Goal S (Forgery τ) := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ M.Keeps old g.log f.origin ∧ P g.log f)

namespace Refused
/-- **This win lies between the game as it stands and the model that bears all corrupt parties**, at each level above 0. -/
def Between : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (old : τ.Aux → Prop)
  (E : Env O RO) C level P A, level ≠ 0 →
  M.adv E C (M.forged level P) A ≤ M.adv E C (M.forgedBy old P) A ∧
  M.adv E C (M.forgedBy old P) A ≤ M.adv E C (M.bearing.forged level P) A
/-- **What still loses the key, and what does not.** Commands in the old role lose it, if the members that got them and
the corrupt ones reach the threshold and the model does not bear the new committee. If no command in the old role was
given and no committee bears T corrupt parties, the key is kept exactly if it was born and its committee is borne. In
each log, if corruption is not mobile, one more command that old does not mark keeps a kept key. -/
def RolesLeft : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (old : τ.Aux → Prop)
  (w : Log S) (h : Holding τ),
  (∀ new aux, old aux → M.Enough w h (w.Party · fun i => ∃ run, w.Started i run (.reshare h new aux)) →
    ¬ M.Fit w ⟨h.key, new⟩ → ¬ M.Keeps old w h) ∧
  ((∀ c B, M.tolerates c B → #B < c.T) → (∀ i run h' new aux, w.Started i run (.reshare h' new aux) → ¬ old aux) →
    (M.Keeps old w h ↔ w.Born h ∧ M.Fit w h)) ∧
  (¬ M.mobile → ∀ i run h' new aux o n, ¬ old aux → M.Keeps old w h →
    M.Keeps old (w.add (.step i run (.inl (.reshare h' new aux)) o n)) h)
end Refused
end Common.Threshold
