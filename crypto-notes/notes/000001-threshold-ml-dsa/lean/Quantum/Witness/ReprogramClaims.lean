import Quantum.Statement.Rules
import Common.Prog
import Common.Oracle
/-! # Witnesses and controls for ReprogramRule and ReprogramManyRule

One adversary calls 101 points in superposition, with the answer register in the state that turns a bit into a phase.
It asks for a uniform point to be set, calls again, and measures along a vector that the drawn point fixes. -/
noncomputable section
namespace Quantum.ReprogramWit
open Classical Common
/-- The relay that passes each call on. -/
def through {Q : Type} (R : Q → Type) : Relay R R :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun x _ => .ask (.inl x) fun r => .ret (r, ())⟩
/-- With two slots in two layers and one set of mass 1/101, the gap under the relay through is 10/101. The rule Reprogram fails
for this adversary at the classical value 2/101, and at 0, which is the rule's value if slots are not counted. The form
with m at m = 0 is under the gap. The rule's value at s = 2 lies above the gap and under 1. -/
def Gains : Prop := ∃ A : Attacker Unit (Reprogram.Call (Fin 101) Unit) (Reprogram.Call.Reply (ZMod 2)) Bool,
  let o : Reprogram.Call (Fin 101) Unit → Bool := (· matches .ask _); let p := A.shadow (); let W := through (Reprogram.Call.Reply (ZMod 2))
  A.Caps o 1 2 2 0 ∧ W.Fits o o o p 1 0 ∧ Law.Calls (· matches .set _) (W.run p) 1 ∧
  Reprogram.masses (W.run p) (fun _ => none) = .ofReal (1 / 101) ∧ Reprogram.gap (W.run p) = 10 / 101 ∧
  ¬ Reprogram.Resists o p 1 0 1 (1 / 101) (2 * (1 / 101)) ∧ ¬ Reprogram.Resists o p 1 0 1 (1 / 101) 0 ∧
  √(0 * 2 * (1 / 101)) + 2 * (1 / 101) / 2 < Reprogram.gap (W.run p) ∧
  Reprogram.gap (W.run p) ≤ √(1 * 2 * (1 / 101)) + 2 * (1 / 101) / 2 ∧ √(1 * 2 * (1 / 101 : ℝ)) + 2 * (1 / 101) / 2 < 1
/-- The same adversary in ReprogramMany has the chances 1/2 + 10/101 and 1/2. The rule ReprogramMany fails for it at the classical value,
x = 0 and e = 2/101. At the rule's values, the bound on the first chance lies above that chance and under 1. -/
def GainsFresh : Prop := ∃ A : Attacker Unit (ReprogramMany.Call (Fin 101) Unit) (ReprogramMany.Call.Reply (ZMod 2)) Bool,
  let o : ReprogramMany.Call (Fin 101) Unit → Bool := (· matches .ask _); let p := A.shadow (); let W := through (ReprogramMany.Call.Reply (ZMod 2))
  A.Caps o 1 2 2 0 ∧ W.Fits o o o p 1 0 ∧ ReprogramMany.Sets (.ofReal (1 / 101)) (W.run p) 1 ∧
  ReprogramMany.chance false (W.run p) = 1 / 2 + 10 / 101 ∧ ReprogramMany.chance true (W.run p) = 1 / 2 ∧
  ¬ ReprogramMany.Resists o p 1 0 1 (1 / 101) 0 (2 * 1 * (1 / 101)) ∧
  Near (1 / 2 + 10 / 101) (1 / 2) √(2 * 1 * (1 / 101)) (2 * 1 * (1 / 101)) ∧
  √(1 / 2 + 2 * 1 * (1 / 101 : ℝ)) + √(2 * 1 * (1 / 101)) < 1
/-- The adversary's classical calls must count. An adversary with no layer and two classical calls has a positive gap, so
the value at h = 0, which is 0, fails for it. -/
def NeedsClassical : Prop := ∃ A : Attacker Unit (Reprogram.Call Bool Unit) (Reprogram.Call.Reply Bool) Bool,
  let o : Reprogram.Call Bool Unit → Bool := (· matches .ask _)
  A.Caps o 0 0 0 2 ∧ ¬ Reprogram.Resists o (A.shadow ()) 1 0 1 1 0
/-- The depth of routines must count. With one slot in each of two layers and routines of M calls, an adversary reads all
M = 64 points, so its gap 1/2 passes the value at j = 1. -/
def NeedsDepth : Prop := ∃ A : Attacker Unit (Reprogram.Call (Fin 64) Unit) (Reprogram.Call.Reply Bool) Bool,
  let o : Reprogram.Call (Fin 64) Unit → Bool := (· matches .ask _)
  A.Caps o 64 2 2 0 ∧ ¬ Reprogram.Resists o (A.shadow ()) 1 0 1 (1 / 64) (√(1 * 2 * (1 / 64)) + 2 * (1 / 64) / 2)
end Quantum.ReprogramWit
