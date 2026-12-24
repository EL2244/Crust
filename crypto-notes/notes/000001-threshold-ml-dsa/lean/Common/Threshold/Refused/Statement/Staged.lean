import Common.Threshold.Refused.Statement.Deaf
/-! # The swap in games with further calls

Some games give the adversary further calls beside its moves, such as a change of the dealt values or a choice in key
generation. There the swap of Refused/Statement/Deaf passes these calls on as they are. It keeps no state. This file holds
definitions alone, and each game that uses them states its own claims. -/
noncomputable section
namespace Common.Threshold.Refused
open Classical Function
variable {τ : Types} {O Q D I α : Type} {RO : O → Type} {R : Q → Type} {R' : D → Type} {S : Scheme τ O RO}
/-- Makes the move. A command to reshare gets an old committee with no party and threshold 1. -/
def voidMove : (x : Move S) → Prog (Move S) Move.Reply x.Reply
  | .step i run x => call (Move.step i run (voided x))
  | x => call x
/-- Answers calls of the first kind by pass, and passes calls of the second kind on. -/
def swapBeside (pass : (x : Q) → Prog Q R (R x)) : (x : Q ⊕ D) → Prog (Q ⊕ D) (Two R R') (Two R R' x)
  | .inl x => (pass x).via fun y => call (R := Two R R') (.inl y)
  | .inr d => call (R := Two R R') (.inr d)
/-- The code that runs a program once and answers each of its calls by pass. -/
def swapBy (pass : (x : Q) → Prog Q R (R x)) : Quantum.Code I R α I R α :=
  ⟨Unit, fun y => pure (y, ()), fun x _ => (·, ()) <$> pass x, fun a _ => pure a⟩
end Common.Threshold.Refused
