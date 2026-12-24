import Common.Basic
import Common.Oracle
/-! # Programs with uniform coins

The same trees as `Prog`, with every draw a uniform coin on a finite range. A theorem on such programs reaches programs that draw
from any distribution in the limit (`Dense`). -/
noncomputable section
namespace Common.Coin
open Classical Finset

/-! ## Programs with coins and calls -/
/-- A program that draws coins and makes calls x : Q, each answered by a value of R x. -/
inductive Prog (Q : Type) (R : Q → Type) (α : Type) : Type
  | ret (a : α)
  | coin (n : ℕ) (k : Fin (n + 1) → Prog Q R α)
  | ask (x : Q) (k : R x → Prog Q R α)
variable {Q Q' α β σ S : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}
def Prog.bind : Prog Q R α → (α → Prog Q R β) → Prog Q R β
  | ret a, f => f a
  | coin n k, f => coin n fun i => (k i).bind f
  | ask x k, f => ask x fun r => (k r).bind f
instance : Monad (Prog Q R) := { pure := .ret, bind := Prog.bind }
def call (x : Q) : Prog Q R (R x) := .ask x .ret
/-- A uniform value of a finite type. -/
def unif (β : Type) [Fintype β] [Nonempty β] : Prog Q R β := .coin (Fintype.card β - 1) fun i =>
  .ret ((Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm i)
/-- On every path the program makes at most m calls that p marks. -/
def Prog.Calls (p : Q → Bool) : Prog Q R α → ℕ → Prop
  | ret _, _ => True
  | coin _ k, m => ∀ i, (k i).Calls p m
  | ask x k, m => (p x).toNat ≤ m ∧ ∀ r, (k r).Calls p (m - (p x).toNat)
/-- Runs a program with its calls answered by h, which keeps a state. -/
def Prog.serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : Prog Q R α → σ → Prog Q' R' (α × σ)
  | ret a, s => ret (a, s)
  | coin n k, s => coin n fun i => (k i).serve h s
  | ask x k, s => (h x s).bind fun r => (k r.1).serve h r.2
/-- A program whose calls go to the hash H of FIPS 204. -/
abbrev P := Prog Bytes fun _ => Out
/-- The law of the result when H is a random oracle: a new input gets a uniform answer, which the table keeps. -/
def law : P α → (Bytes → Option Out) → PMF α
  | .ret a, _ => .pure a
  | .coin n k, T => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => law (k i) T
  | .ask x k, T => match T x with
    | some o => law (k o) T
    | none => (PMF.uniformOfFintype Out).bind fun o => law (k o) (Function.update T x (some o))
def Pr (p : P Bool) : ℝ := (law p (fun _ => none) true).toReal

end Common.Coin
