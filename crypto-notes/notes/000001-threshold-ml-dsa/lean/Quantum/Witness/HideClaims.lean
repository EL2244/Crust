import Quantum.Statement.Rules
import Common.Prog
/-! # Witnesses and controls for Hide and Search against quantum adversaries

A case gives an adversary, a host and the two chances. In the quantum cases a host may hide one point among M, which world
true marks, and the adversary may test whether a uniform superposition has moved. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common
/-- An adversary that meets ok with the counts q, d and h, and a host hidden at μ on which it has the chances a in world
true and b in world false. If whole holds, the host's set holds whole stems. -/
def Case (j q d h : ℕ) (μ a b : ℝ) (whole : Prop) : Prop := ∃ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R Bool)
  (o : Q → Bool) (stem : Q → Q) (Z : Type) (V : Z → Type) (C : Hide.Host R R V),
  A.Meets o (Stems o stem · [] j) q d h ∧ C.Ok ∧ Hide.Hidden C μ ∧ (whole → ∀ s p, C.hit s (stem p) = C.hit s p) ∧
  let D := Hide.playerLaw o (A.shadow ())
  Hide.chance C true D (fun r _ => pure r) = a ∧ Hide.chance C false D (fun r _ => pure r) = b
/-- One slot in one layer gains 7/16. The bound of HideOn is 1/2, and the bound for one classical call is 1/8. -/
def Gains : Prop := Case 1 1 1 0 (1 / 8) (7 / 16) 0 True ∧ Near (7 / 16) 0 (2 * √(1 * 1 * 1 * (1 / 8))) 0 ∧
  (2 * √(1 * 1 * 1 * (1 / 8 : ℝ))) ^ 2 < 1 ∧ ¬ Near (7 / 16) 0 0 (1 / 8) ∧ ¬ Near (7 / 16) 0 (9 / 5 * √(1 / 8)) 0
/-- The way back: world false is above world true by more than the bound for one classical call. -/
def GainsBack : Prop := Case 1 1 1 0 (1 / 8) (9 / 16) 1 True ∧ ¬ Near 1 (9 / 16) 0 (1 / 8)
/-- Two layers of one slot pass the bound that leaves out the factor d. The bound of HideOn is 1/2. -/
def NeedsDepth : Prop := Case 1 2 2 0 (1 / 32) (6975 / 16384) 0 True ∧ ¬ Near (6975 / 16384) 0 (2 * √(2 * (1 / 32))) 0
/-- One classical call passes the bound that leaves out the term e, both ways. -/
def NeedsTerm : Prop := Case 0 0 0 1 (1 / 8) (1 / 8) 0 True ∧ Case 0 0 0 1 (1 / 8) 0 (1 / 8) True ∧ ¬ Near (1 / 8) 0 0 0
/-- A routine with two stems passes the bound for one stem, and so does one stem on a set that splits stems. -/
def NeedsStems : Prop := Case 2 1 1 0 (1 / 8) (3 / 4) 0 True ∧ Case 1 1 1 0 (1 / 8) (3 / 4) 0 False ∧
  ¬ Near (3 / 4) 0 (2 * √(1 / 8)) 0
/-- Under relays: an adversary in the usual model fails the rule at the value for one classical call, at the value for
k = 1 under relays with k = 2, and with no term e under relays with one call of their own. -/
def NeedsRelays : Prop := ∃ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R Bool) (o : Q → Bool) (enc : _), A.Usual o enc 1 1 0 ∧
  ¬ Hide.ResistsBy o (A.shadow ()) 1 0 (1 / 8) 0 (1 / 8) ∧ ¬ Hide.ResistsBy o (A.shadow ()) 2 0 (1 / 8) (2 * √(1 / 8)) 0 ∧
  ∃ (B : Attacker Unit Q R Bool), B.Caps o 0 0 0 0 ∧ ¬ Hide.ResistsBy o (B.shadow ()) 1 1 (1 / 8) 0 0
/-- Grover's step on four points of share 1/16, with one look. It fails the rule at the value 1/8 for two classical calls,
and the value of SearchRule is 9/16. -/
def SearchGains : Prop := ∃ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R Unit) (o : Q → Bool) (enc : _), A.Usual o enc 1 1 0 ∧
  ¬ Search.Resists o (A.shadow ()) 1 1 (1 / 16) (1 / 8) ∧ (√(1 * (1 / 16)) + 2 * √(1 * (1 / 16 : ℝ))) ^ 2 = 9 / 16
end Quantum.Hiding
