import Flurry.Proof.MaskHost
import Common.Prog
import Common.Oracle
/-! # Guessed tags and repeated draws

Guess bounds the probability that a test of a tag passes at a point whose value no step has shown. It serves the tag at Enter
and the tags at Check and Take, once the pair keys are hidden. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {Q X Y Z α : Type} {R : Q → Type} {W : Z → Type}
namespace Guess
/-- read shows the value at a point, and test says whether a given value is the one at a point. -/
inductive Call (X Y : Type) | read (x : X) | test (x : X) (y : Y)
abbrev Call.Reply : Call X Y → Type | read _ => Y | test .. => Prop
def Call.isTest : Z ⊕ Call X Y → Bool | .inr (.test ..) => true | _ => false
/-- The state lists the points shown. The ideal world answers a test at any other point with false. -/
def world (ideal : Prop) : (c : Call X Y) → List X → Prog X (fun _ => Y) (c.Reply × List X)
  | .read x, l => (·, x :: l) <$> call x
  | .test x y, l => if ideal ∧ x ∉ l then pure (False, l) else (fun v => (v = y, l)) <$> call x
variable [Fintype Y] [Nonempty Y]
/-- The probability of an event of the result and the points shown, for uniform values and any other oracles beside them. -/
def chance (ideal : Prop) (ν : (z : Z) → PMF (W z)) (p : Prog (Z ⊕ Call X Y) (Two W Call.Reply) α) (E : α → List X → Prop) :
    ℝ≥0∞ := lazy (laws ν fun _ => unif Y) ((fun r => E r.1 r.2) <$> p.serve (hosting (world ideal)) []) (fun _ => none) True
def Bound : Prop := ∀ (X Y Z α : Type) [Fintype Y] [Nonempty Y] (W : Z → Type) (ν : (z : Z) → PMF (W z))
  (p : Prog (Z ⊕ Call X Y) (Two W Call.Reply) α) E (m : ℕ), Law.Calls Call.isTest p m →
  chance False ν p E ≤ chance True ν p E + m / Fintype.card Y
/-- One blind test passes with probability 1/|Y| in the real world and never in the ideal one, so the term is needed and is
met. A test of a shown value passes in both worlds. -/
def Tight : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (x : X) (y : Y),
  let ν : (z : Empty) → PMF Unit := fun _ => pure ()
  let blind : Prog (Empty ⊕ Call X Y) (Two (fun _ => Unit) Call.Reply) Prop := call (Sum.inr (Call.test x y))
  let shown : Prog (Empty ⊕ Call X Y) (Two (fun _ => Unit) Call.Reply) Prop :=
    .ask (.inr (.read x)) fun v => call (Sum.inr (Call.test x v))
  Law.Calls Call.isTest blind 1 ∧ chance False ν blind (fun a _ => a) = 1 / Fintype.card Y ∧
    chance True ν blind (fun a _ => a) = 0 ∧ ∀ ideal, chance ideal ν shown (fun a _ => a) = 1
end Guess

end Flurry
