import Quantum.Statement.SmallRangeDepth
/-! # A witness and controls for the rule SmallRange with depth

The oracle has two points of one stem, first parts in ZMod 16384 and second parts in ZMod 2. So M = 2^14. -/
noncomputable section
namespace Quantum.Deep
open Classical Common
abbrev Toy := Attacker Unit (Probe Bool) (fun _ => ZMod 16384 × ZMod 2) Bool
/-- The chance of the adversary itself in world b of the game with one stem. -/
def toyChance (A : Toy) (b : Bool) : ℝ :=
  SmallRange.chance (Y := ZMod 16384) (Z := fun _ : Unit => ZMod 2) (fun _ : Bool => ()) b (A.shadow ())
/-- One quantum call on both points tells the worlds apart. SmallRangeDepthRule's x at j = k = q = d = 1 and n = h = 0 keeps the
right side of Near under 1 in both directions, so the rule bounds this adversary by less than the trivial bound. At q = 0
the value is x = 0, which fails for this adversary, so the terms in q and d are needed. -/
def Lives : Prop := ∃ (A : Toy) (enc : _), A.Usual (· matches .ask _) enc 1 1 0 ∧
  toyChance A false = 1 / 2 + 1 / 2 ^ 16 ∧ toyChance A true = 1 / 2 + 1 / 2 ^ 15 ∧
  (∀ b, √(toyChance A b + 0) + 2 * Real.pi * √(3 * (2 * 1 * 1 * 1 + 0) / 16384) * (2 * 1 * 1 * √(1 * 1) + 0) < 1) ∧
  ¬ SmallRange.Resists (· matches .ask _) (A.shadow ()) 1 0 16384 0 0
/-- With no layer and two classical calls of the oracle, x = 0 fails, so the term in h is needed. -/
def NeedsCalls : Prop := ∃ A : Toy, A.Caps (· matches .ask _) 1 0 0 2 ∧
  ¬ SmallRange.Resists (· matches .ask _) (A.shadow ()) 1 0 16384 0 0
/-- With no call of an oracle and two calls of the relay's own, x = 0 fails, so the term in n is needed. -/
def NeedsOwn : Prop := ∃ A : Toy, A.Caps (fun _ => false) 1 0 0 0 ∧
  ¬ SmallRange.Resists (fun _ => false) (A.shadow ()) 1 2 16384 0 0
end Quantum.Deep
