import Quantum.Witness.Examples
import Quantum.Statement.HashChainRules
import Common.Prog
import Common.Oracle
/-! # A witness of a true quantum gain for the rule HashChain

Grover's step on four points (Quantum.Witness.Examples) plays a game of HashChain with one part, whose witnesses are single entries with
a rare value. A value is rare with share 1/4, and values lie in a set of 2^26 numbers, each its own head. The adversary
has one slot in one layer and names one point, at which the relay looks. It wins with chance 17/32, while each program
with one call of the oracle meets HashChain's rule at 1/2 + 2^-24 by HashChain.Counted. So that value fails for a quantum
adversary with the same count of calls. The value link is above 1 at these sizes, so this shows a gain and not a tight bound. -/
noncomputable section
namespace Quantum.ChainGrover
open Classical Common Matrix

abbrev Val := Fin (4 * 2 ^ 24)
def Rare (y : Val) : Prop := y.val < 2 ^ 24
/-- inl x calls the oracle at x, and inr x is a message that names x. -/
abbrev Reply : Fin 4 ⊕ Fin 4 → Type | .inl _ => Val | .inr _ => Unit
/-- The bit that says whether a value is rare. -/
def bit : (c : Fin 4 ⊕ Fin 4) → Reply c → ZMod 2 | .inl _, y => if Rare y then 1 else 0 | .inr _, _ => 0
/-- The adversary of Quantum.Witness.Examples, with the bit of rare values. -/
def grover : Attacker Unit (Fin 4 ⊕ Fin 4) Reply Unit := ⟨Wit.one 4, Wit.first 4, fun _ =>
  .layer {0} (fun x => .ask (.inl x) fun r => .ret (bit (.inl x) r)) (.act 3 Wit.reflect fun i => .ask (.inr i) .ret)⟩
/-- One part that holds all points, no names, and a witness for each single entry with a rare value. -/
def game : HashChain.Game Unit (Fin 4) Val Val :=
  ⟨.pure (), id, fun _ _ => some 0, fun _ _ => ∅, fun _ D x => ∃ y, D = {(x, y)} ∧ Rare y⟩
def sizes : HashChain.Sizes := ⟨1, 0, 0, 1 / (4 * 2 ^ 24), fun _ => 1 / 4⟩
/-- The relay passes a call on as an ask, and looks at the point that a message names. -/
def looks : Relay Reply fun _ : Probe (Fin 4) => Val := ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .inl x, _ => .ask (.inl (.ask x)) fun r => .ret (r, ())
    | .inr x, _ => .ask (.inl (.look x)) fun _ => .ret ((), ())⟩
/-- The adversary's chance in the game. -/
def wins : ℝ := HashChain.chance game fun _ => (fun _ => ()) <$> looks.run (grover.shadow ())
/-- The premises of HashChainRule hold with one slot in one layer and one look, the adversary wins with chance 17/32, and so it
fails the rule at 1/2 + 2^-24, the value that HashChain.Counted gives each program with one call of the oracle. -/
def Gain : Prop := grover.Meets (fun x => Sum.isLeft x && Sum.isLeft x) (Marked Sum.isLeft Sum.isLeft) 1 1 0 ∧
  game.Ok sizes ∧ (∀ c, looks.Fits Sum.isLeft (· matches .ask _) c (grover.shadow ()) 1 1) ∧ wins = 17 / 32 ∧
  ¬ HashChain.Resists Sum.isLeft Sum.isLeft (grover.shadow ()) sizes 1 1 (1 / 2 + 1 / 2 ^ 24) ∧
  ∀ p : Prog (Fin 4 ⊕ Fin 4) Reply Unit, Law.Calls (fun x => Sum.isLeft x && Sum.isLeft x) p 1 →
    HashChain.Resists Sum.isLeft Sum.isLeft p sizes 1 1 (1 / 2 + 1 / 2 ^ 24)
end Quantum.ChainGrover
