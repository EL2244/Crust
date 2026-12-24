import Quantum.Statement.HashChainRules
import Common.Prog
import Common.Oracle
/-! # Witnesses and a control for the rules HashChain and HashChain with a closed part

Each adversary here has one slot and one layer. The layer reads one value of the oracle, and a measurement of the slot
picks the point that a message names. The relay then looks at points. Values are uniform on 2^26 numbers, each value is
its own head, and a share 1/64 of the values is rare. -/
noncomputable section
namespace Quantum.ChainWit
open Classical Common Matrix
variable {X : Type}

abbrev Val := Fin (67108863 + 1)
def Rare (y : Val) : Prop := y.val < 2 ^ 20
/-- hash and other are calls of oracles, and only hash has the second mark. name is a message. -/
inductive Call (X : Type) | hash | other | name (x : X)
abbrev Call.Reply : Call X → Type | .hash => Val | _ => Unit
def oracle (c : Call X) : Bool := !c matches .name _
def hashed (c : Call X) : Bool := c matches .hash
abbrev slot : Regs := { X := Unit, V := Val, W := Unit, K := 1 }
/-- The measurement of c at the slot's answer. -/
def measure {m : ℕ} (c : Val → Fin (m + 1)) (o : Fin (m + 1)) : Matrix slot.Basis slot.Basis ℂ :=
  .of fun z z' => if z = z' ∧ c (z.2.1 0) = o then 1 else 0
/-- The routine calls hash and then other, and the adversary names the point pt o at the outcome o. -/
def reader {m : ℕ} (c : Val → Fin (m + 1)) (pt : Fin (m + 1) → X) : Attacker Unit (Call X) Call.Reply Unit :=
  ⟨slot, fun z => if z.2.1 0 = 0 then 1 else 0, fun _ =>
    .layer {0} (fun _ => .ask .hash fun y => .ask .other fun _ => .ret y) (.act m (measure c) fun o => .ask (.name (pt o)) .ret)⟩
/-- One part, no entry off the part but ν, and ν heads named by a point. -/
def sizes (ν : ℕ) : HashChain.Sizes := ⟨1, ν, ν, 1 / 2 ^ 26, fun _ => 1 / 64⟩

/-- It names the point false, whose value it read, if that value is rare, and else the point true. -/
def picks : Attacker Unit (Call Bool) Call.Reply Unit := reader (fun y => if Rare y then (0 : Fin 2) else 1) (· = 1)
/-- The premises of HashChainRule hold, with a routine that also makes a call without the second mark, and the rule's value is
under 1. The rule fails at 1/64 + 1/2^26, which each program meets that makes no call with both marks. -/
def Picks : Prop := picks.Meets (fun x => oracle x && hashed x) (Marked oracle hashed) 1 1 0 ∧
  chainBound (sizes 0) (1 / 64) 1 1 1 1 < 1 ∧
  ¬ HashChain.Resists oracle hashed (picks.shadow ()) (sizes 0) 1 1 (1 / 64 + 1 / 2 ^ 26) ∧
  ∀ p : Prog (Call Bool) Call.Reply Unit, Law.Calls (fun x => oracle x && hashed x) p 0 →
    HashChain.Resists oracle hashed p (sizes 0) 1 1 (1 / 64 + 1 / 2 ^ 26)
/-- A control. Where a layer may read the part, the value closed is no bound. -/
def NeedsClosed : Prop :=
  ¬ HashChain.Resists oracle hashed (picks.shadow ()) (sizes 0) 1 1 (closedChainBound 0 (1 / 2 ^ 26) (1 / 64) 1 1 1 1)

/-- It names the point some y, where y is the value that it read. -/
def follows : Attacker Unit (Call (Option Val)) Call.Reply Unit := reader id some
/-- The premises of ClosedChainRule hold at ν = 1, n = 2 and m = 1, and the rule's value is under 1/32. The rule fails at each
value under 1/64, in a game where the point some y lies in the part and names the head y. This shows the term m ε alone,
since a program with no call of hash also fails the rule under 1/64. NeedsLayer of Quantum.Witness.CollideClaims shows a term in δ. -/
def Follows : Prop := follows.Meets (fun x => oracle x && hashed x) (Marked oracle hashed) 1 1 0 ∧
  closedChainBound 1 (1 / 2 ^ 26) (1 / 64) 1 1 2 1 < 1 / 32 ∧
  ∀ e < 1 / 64, ¬ HashChain.Closed.Resists oracle hashed (follows.shadow ()) 1 2 1 (1 / 2 ^ 26) (1 / 64) e
end Quantum.ChainWit
