import Quantum.Statement.Rules
/-! # A witness and controls for the rule SmallRange on quantum adversaries

The oracle has two points of one stem, first parts in ZMod 32 and second parts in ZMod 2. So M = 32. -/
noncomputable section
namespace Quantum.Range
open Classical Common
abbrev Pair := ZMod 32 × ZMod 2
abbrev Toy := Attacker Unit (Probe Bool) (fun _ => Pair) Bool
/-- The gap of the adversary itself in the game with one stem. -/
def toyGap (A : Toy) : ℝ := SmallRange.gap (Y := ZMod 32) (Z := fun _ : Unit => ZMod 2) (fun _ : Bool => ()) (A.shadow ())
/-- One quantum call on both points has the gap 1/128, under the rule's bound, which is below 1. A program with one call
has the gap 0 (SmallRange.Counted), so the classical value of the rule fails for this adversary, and the term in q is needed. -/
def Lives : Prop := ∃ (A : Toy) (enc : _), A.Usual (· matches .ask _) enc 1 1 0 ∧ toyGap A = 1 / 128 ∧
  Real.pi ^ 2 * (2 * 1 * 1 * 1 + (0 + 1 * 0)) ^ 3 / (3 * 32) < 1 ∧
  ¬ SmallRange.Resists (· matches .ask _) (A.shadow ()) 1 0 32 0 0
/-- With no layer and two classical calls of the oracle, the bound 0 fails, so the term in h is needed. -/
def NeedsCalls : Prop := ∃ A : Toy, A.Caps (· matches .ask _) 1 0 0 2 ∧
  ¬ SmallRange.Resists (· matches .ask _) (A.shadow ()) 1 0 32 0 0
/-- With no call of an oracle and two calls of the relay's own, the bound 0 fails, so the term in n is needed. -/
def NeedsOwn : Prop := ∃ A : Toy, A.Caps (fun _ => false) 1 0 0 0 ∧
  ¬ SmallRange.Resists (fun _ => false) (A.shadow ()) 1 2 32 0 0
end Quantum.Range
