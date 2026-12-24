import Common.Threshold.Faults
import Common.Threshold.Statement.Adaptive
/-! # History shows nothing to a static adversary

A machine that never erases shows its whole history when it is corrupted. An adversary that corrupts at the start finds
no history there. So a claim against static corruption holds with no erasure too, and the theorems of
`Statement/Adaptive`, read for the scheme with no erasure, carry it to adaptive corruption that shows the history.

**Scope and losses.** The claims take `Scheme.Tossed`: each step draws only the coins that the game hands it, so that
the history holds them. A signer that draws its own nonces is not tossed, and the list of ML-DSA signatures, as
`Common.Hardness` models it with at least one pass of the signer, is not, so no claim here reaches it. The history
holds the states, coins and answers of the steps, and not the coins of the set-up, where long-term keys are made.
`AdaptiveHistory` inherits the scope of `AdaptiveOne` (no ideal resource, the rule `noResharing`, cards that are
indices, no mobile corruption or quantum adversary) and its anchors. It gives level 1 alone, from level 0 against
`T - 1` static corruptions by a sum of `N.choose (T - 1)` terms; there is no form for level 0 or for fewer corruptions.
The reduction `forget` has no stated cost. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The reduction passes each move on, and refuses a corruption, as the static game does. -/
def forgetMove (h : S.Tossed) : (x : Move (S.keeping h)) → Prog (Move S) Move.Reply x.Reply
  | .oracle x => call (R := Move.Reply) (Move.oracle x)
  | .step i run x => call (R := Move.Reply) (Move.step (S := S) i run x)
  | .corrupt _ => pure none
  | .ideal c x => call (R := Move.Reply) (Move.ideal (S := S) c x)
/-- The reduction gives the adversary the first states of the corrupt machines, with no history. -/
def forget (h : S.Tossed) (A : Adversary (S.keeping h) α) : Adversary S α := fun (pub, st) =>
  (A (pub, fun i => (st i).map (·, []))).via (forgetMove h)

/-- Static corruption with no erasure is static corruption, for each bound on corrupt parties, each rule on steps that
reads the step alone, each level and each way of counting. -/
def KeepingStatic : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (h : S.Tossed)
  (bears : Committee τ → Finset τ.Card → Prop) (ok : Command τ ⊕ S.In → Prop) (E : Env O RO) (C : Finset τ.Id)
  (A : Adversary (S.keeping h) (Forgery τ)) (l : Fin 5),
  let Mk : Model (S.keeping h) := { tolerates := bears, allows _ _ _ x := ok x }
  let M : Model S := { tolerates := bears, allows _ _ _ x := ok x }
  Mk.adv E C (Mk.unapproved l) A ≤ M.adv E C (M.unapproved l) (forget h A) ∧
  Mk.adv E C (Mk.unanswered l) A ≤ M.adv E C (M.unanswered l) (forget h A) ∧
  Mk.adv E C (Mk.unreleased l) A ≤ M.adv E C (M.unreleased l) (forget h A)
instance (h : S.Tossed) [I : IsEmpty S.Ask] : IsEmpty (S.keeping h).Ask := I
/-- The two together, for one committee of `N` parties whose cards are indices: level 1 against adaptive corruption
that shows each machine's whole history follows from level 0 against `T - 1` static corruptions, by a sum of
`N.choose (T - 1)` terms. Counted at approval, it covers keys that are dealt or that a machine announced which is never
corrupted and never approves the message; counted at release, keys that are dealt or that a machine announced which is
never corrupted and never releases for the message. -/
def AdaptiveHistory : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Fintype τ.Id] [IsEmpty S.Ask]
  (h : S.Tossed) (c₀ : Committee τ) (f : ℕ) (E : Env O RO) (A : Adversary (S.keeping h) (Forgery τ)),
  (∀ p, Function.Injective (S.card p)) → (∀ p, univ.image (S.card p) = c₀.parties) → f < c₀.T → c₀.T ≤ #c₀.parties →
  let Ma : Model (S.keeping h) := .one c₀ f True; let Ms : Model S := .one c₀ (c₀.T - 1) False
  let static (win : Goal S (Forgery τ)) := ∑ G ∈ univ.powersetCard (c₀.T - 1),
    Ms.adv E G win (forget h (guess true Model.noResharing ∅ G A))
  Ma.adv E ∅ ((Ma.unapproved 1).anchored Log.Bystander) A ≤ static (Ms.unapproved 0) ∧
  Ma.adv E ∅ ((Ma.unanswered 1).anchored Log.Silent) A ≤ static (Ms.unanswered 0)
end Common.Threshold
