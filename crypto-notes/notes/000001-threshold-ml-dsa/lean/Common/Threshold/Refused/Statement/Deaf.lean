import Common.Threshold.Refused.Statement
/-! # Commands to reshare that a scheme does not read

Many schemes have no resharing. Their steps do not read the threshold or the parties of the old committee that a command
to reshare names, but a step may still change the state, for example by adding to a history, so that it is no refusal in
the sense of Refused/Statement. For such a scheme the stricter win lets each command to reshare count for nothing. It
reads the goal on the log in which each of them names a void committee, with no party and threshold 1, from which no move
is ever agreed. A named program, the swap, writes the void committee into each such command and passes all moves on. It
keeps no state and reads no rule. A step may read the key, the label, the new committee and the rest of the command.
SwapExact speaks of Model.adv, and SwapOneMove of one move from any state. The game counts members in
either role, where specs/definitions.md counts holders. In this win no command to reshare counts. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- A command to reshare with its old committee replaced by one with no party and threshold 1. Other inputs stay. -/
def voided : Command τ ⊕ S.In → Command τ ⊕ S.In
  | .inl (.reshare h new aux) => .inl (.reshare ⟨h.key, 1, ∅, h.com.label⟩ new aux)
  | x => x
def Log.voided (w : Log S) : Log S := ⟨w.pub, w.events.map fun
  | .step i run x out notes => .step i run (Threshold.voided x) out notes
  | e => e⟩
/-- The stricter win: the goal, read on that log and on the same states. -/
def Goal.voided (win : Goal S α) : Goal S α := fun a g => win a { g with log := g.log.voided }
/-- The condition: neither the steps nor the model's rules read the threshold or the parties of the old committee. -/
structure Model.Deaf (M : Model S) : Prop where
  step : ∀ i run x, S.step i run (voided x) = S.step i run x
  allows : ∀ w i run x, M.allows w.voided i run (voided x) ↔ M.allows w i run x
  corruptible : ∀ w i, M.corruptible w.voided i ↔ M.corruptible w i
variable (S) in
/-- The swap runs the adversary once and makes one move for each of its moves. -/
def Scheme.swap : Quantum.Code (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α
    (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α where
  σ := Unit
  first y := pure (y, ())
  host
    | .step i run x, _ => (·, ()) <$> call (Move.step i run (voided x))
    | x, _ => (·, ()) <$> call x
  last a _ := pure a

namespace Refused
/-- **The stricter chance is the chance of the adversary behind the swap in the game as it stands.** -/
def SwapExact : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S), M.Deaf →
  ∀ (E : Env O RO) C (win : Goal S α) (A : Adversary S α), M.adv E C win.voided A = M.adv E C win (S.swap.run A)
/-- **The same for one move**, as an equation of programs. -/
def SwapOneMove : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S), M.Deaf →
  ∀ (g : Config S) (x : Move S), ((S.swap (α := α)).host x ()).serve M.answer { g with log := g.log.voided } =
    (fun r => ((r.1, ()), { r.2 with log := r.2.log.voided })) <$> M.answer x g
/-- **The swap keeps the adversary's counts**, for each kind of move that does not read the old committee, and as a
quantum program, as in Counts. -/
def SwapCounts : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO), let c := S.swap (α := α)
  (∀ (A : Adversary S α) x, (∀ kind n, (∀ i run y, kind (.step i run (voided y)) = kind (.step i run y)) →
      (Law.Calls kind (A x) n → Law.Calls kind (c.run A x) n) ∧ ((A x).Calls kind n → (c.run A x).Calls kind n)) ∧
    ∀ P, Leaves P (A x) → Leaves P (c.run A x)) ∧
  ∀ (B : Quantum.Attacker _ (Move S) Move.Reply α) j q d h, B.Caps Move.isOracle j q d h →
    (B.inside c).Caps Move.isOracle j q d h ∧ (∀ x, Alike (c.run B.shadow x) ((B.inside c).shadow x)) ∧
    ∀ P, (∀ x, Leaves P (B.shadow x)) → ∀ x, Leaves P ((B.inside c).shadow x)
/-- **Both programs leave the routines of a quantum adversary as they are.** So they keep each form of the counts whose
routines draw nothing and call oracles alone, at most j times for one j, such as the usual model with one call for each
routine. -/
def Routines : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (R : Refusal S) C
  (B : Quantum.Attacker _ (Move S) Move.Reply α) ok j q d h, (∀ f, ok f → Law.Plain Move.isOracle f j) →
  B.Meets Move.isOracle ok q d h →
  (B.inside (M.sieve R C)).Meets Move.isOracle ok q d h ∧ (B.inside S.swap).Meets Move.isOracle ok q d h
/-- **This win has no loss by commands, and it is stricter.** On each log with voided commands the line of a key is its
first committee alone. A key that was protected stays protected. If no committee bears T corrupt parties, a key is
protected exactly if it was born and the model bears the corrupt parties of that committee. Each adversary wins the
stricter forms of the three counts of unforgeability and of the strong form at least as often as the forms themselves.
This asks nothing of the scheme. -/
def SwapPlain : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S),
  (∀ (w : Log S) strict h, (∀ h', M.Line w.voided strict h h' ↔ h' = h) ∧
    (M.Protects w strict h → M.Protects w.voided strict h) ∧
    ((∀ c B, M.tolerates c B → #B < c.T) → (M.Protects w.voided strict h ↔ w.Born h ∧ M.Fit w h))) ∧
  ∀ (E : Env O RO) C level,
    (∀ win ∈ [M.unapproved level, M.unanswered level, M.unreleased level], ∀ A, M.adv E C win A ≤ M.adv E C win.voided A) ∧
    ∀ K A, M.adv E C (M.strong K level) A ≤ M.adv E C (M.strong K level).voided A
end Refused
end Common.Threshold
