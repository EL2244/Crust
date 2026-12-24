import Common.Threshold
/-! # The win in which protection reads only the birth of the key

In some schemes a party may accept a command to reshare in silence, so that neither the sieve (Refused/Statement) nor the
swap (Refused/Statement/Deaf) applies. If an ideal resource or a fixed list of committees rules out each move to a
committee with too many corrupt parties, a bound can be stated for the goal of the model that bears all corrupt parties.
There a key is protected from its birth on. The play does not read what a model bears, so it is the same.

This model bounds no corruption, at level 0 or above, so each use names the resource or the premise that does. Above level
0, T corrupt parties in a holding of the line still excuse each message, and so does an agreed move to such a committee
that one honest new party ends with the key. So a design is free of the loss only if its line stays below T, which no
claim here states. Refused commands still count as consent on the line. No bound carries over to this win by itself
(Bearing/Spec): each use needs a proof for its scheme. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The model with the same rules of play, in which each committee bears any set of corrupt parties. -/
def Model.bearing (M : Model S) : Model S := { M with tolerates _ _ := True }

namespace Refused
/-- **Protection is never lost.** The play is the same. A key is protected exactly if it was born. The line of a key and the
messages that it excuses are the same, so a refused command still counts as consent there, and a move joins the line only
if an honest new party ends it with the key. Each adversary wins these forms of the three counts of unforgeability and
of the strong form at least as often as the forms themselves. -/
def BearingPlain : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S),
  (∀ α C (A : Adversary S α), M.bearing.play C A = M.play C A) ∧
  (∀ w strict h, (M.bearing.Protects w strict h ↔ w.Born h) ∧ ∀ h', M.bearing.Line w strict h h' ↔ M.Line w strict h h') ∧
  (∀ w did exact level f, M.bearing.New w did exact level f ↔ M.New w did exact level f) ∧
  ∀ (E : Env O RO) C level,
    (∀ A, M.adv E C (M.unapproved level) A ≤ M.adv E C (M.bearing.unapproved level) A ∧
      M.adv E C (M.unanswered level) A ≤ M.adv E C (M.bearing.unanswered level) A ∧
      M.adv E C (M.unreleased level) A ≤ M.adv E C (M.bearing.unreleased level) A) ∧
    ∀ K A, M.adv E C (M.strong K level) A ≤ M.adv E C (M.bearing.strong K level) A
end Refused
end Common.Threshold
