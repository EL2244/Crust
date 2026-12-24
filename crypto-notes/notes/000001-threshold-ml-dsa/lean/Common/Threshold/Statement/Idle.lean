import Common.Threshold.Abort
/-! # Schemes that do nothing reach nothing: statements

A scheme with no given key that never notes a key meets every notion of unforgeability, since no key is protected. So
does one with no given key that asks an ideal resource whether any machine is corrupt and then stops, once a machine is
corrupt from the start. Each fails the positive goal that a claim states beside unforgeability. A last claim checks that
a blame of a corrupt machine is no win.

The positive goal does not by itself enforce the rule on ideal resources. A resource that records the corrupt set at its
first call, and stops all steps once the set grows, would pass `Model.Reaches` at each static set and still stop the
scheme after the first adaptive corruption. One that tells whether a given machine is corrupt would pass it at each static
set without that machine. Neither case is shown here. `Discreet` in `Statement/Machines` would bar both, and no claim takes
it as a premise. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

/-- The scheme `S` with a first call at each step to a resource that tells whether any machine is corrupt. If one is,
the step does nothing. The rule on ideal resources forbids such a resource. -/
def wary {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) : Scheme τ O RO := { S with
  Out := Option S.Out
  Ask := S.Ask ⊕ Unit
  Ans := Two S.Ans fun _ => Prop
  step := fun i run x c s => .ask (.inr (.inr ())) fun (v : Prop) => if v then .ret ((none, []), s) else
    (fun r => ((some r.1.1, r.1.2), r.2)) <$> (S.step i run x c s).via fun
      | .inl o => call (R := Two RO (Two S.Ans fun _ : Unit => Prop)) (.inl o)
      | .inr a => call (R := Two RO (Two S.Ans fun _ : Unit => Prop)) (.inr (.inl a))
  ideal := fun bad c x z => match x with
    | .inl a => S.ideal bad c a z
    | .inr _ => pure (∃ i, bad i, z) }

/-- **A scheme that does nothing reaches no signature.** No network reaches one with a chance above 0 if the steps never
note a signature, or if no key is given and the steps never note a key, or if the scheme is `wary S` and a machine is
corrupt from the start. -/
def IdleReachesNothing : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (E : Env O RO)
  (C : Finset τ.Id) (ε : ℝ), ε < 1 →
  ((∀ i run x c s, Leaves (fun r => ∀ y, Note.signature y ∉ r.1.2) (S.step i run x c s)) →
    ∀ (M : Model S) A, ¬ M.Reaches E C A ε) ∧
  ((∀ pub h, ¬ S.given pub h) → (∀ i run x c s, Leaves (fun r => ∀ k, Note.key k ∉ r.1.2) (S.step i run x c s)) →
    ∀ (M : Model S) A, ¬ M.Reaches E C A ε) ∧
  (C.Nonempty → ∀ (M : Model (wary S)) A, ¬ M.Reaches E C A ε)

/-- **Blaming a corrupt machine frames nobody.** Under mobile corruption a machine counts as honest for a holding that it
erased, but a blame of its card, by a coordinator or before a judge, is no win. -/
def BlameOfCorruptIsFair : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (J : Judge S)
  (g : Config S) (i : τ.Id) (p : Session τ) (r : Request τ) (e : τ.Proof), g.log.Corrupt i →
  Leaves (fun v => ¬ v) (M.framed ((p, r), S.card g.log.pub i, e) g) ∧
  Leaves (fun v => ¬ v) (M.slandered J (r, S.card g.log.pub i, e) g)
end Common.Threshold.Witness
