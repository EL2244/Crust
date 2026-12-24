import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! # One lazily sampled function, programs that call it, the log. Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
variable {C V α β : Type}

/-- A caller: it returns, refuses, or calls a cell and goes on with the answer. -/
inductive Prog (C V α : Type) | ret (a : α) | fail | call (c : C) (k : V → Prog C V α)

/-- The log: cells with their values, newest first. -/
abbrev Log (C V : Type) := List (C × V)

def Prog.bind : Prog C V α → (α → Prog C V β) → Prog C V β
  | .ret a, f => f a
  | .fail, _ => .fail
  | .call c k, f => .call c fun v => (k v).bind f
instance : Monad (Prog C V) where
  pure := .ret
  bind := .bind
/-- refuse unless p -/
def test (p : Prop) : Prog C V Unit := if p then .ret () else .fail
/-- run f on each item in order; stop at the first refusal -/
def each (f : α → Prog C V Unit) : List α → Prog C V Unit
  | [] => .ret ()
  | a :: l => (f a).bind fun _ => each f l
/-- run P and report whether it refused -/
def Prog.try : Prog C V α → Prog C V (Option α)
  | .ret a => .ret (some a)
  | .fail => .ret none
  | .call c k => .call c fun v => (k v).try

/-- The result of a run whose calls are all answered by the partial function B. -/
def run (B : C → Option V) : Prog C V α → Option α
  | .ret a => some a
  | .fail => none
  | .call c k => (B c).bind fun v => run B (k v)

/-- the value of a cell in the log -/
def get : Log C V → C → Option V
  | [], _ => none
  | (c, v) :: D, x => if c = x then some v else get D x
/-- the log before the first call of x -/
def older : Log C V → C → Log C V
  | [], _ => []
  | (c, _) :: D, x => if c = x then D else older D x

/-- the share of values with property E -/
def dens [Fintype V] (E : V → Prop) : ℝ := (Finset.univ.filter E).card / Fintype.card V

/-- Lazy sampling. The mean of φ(result, final log) when P starts on the log D: a called cell is
answered from the log, a new one gets a uniform value and is logged. -/
def ex [Fintype V] (φ : Option α → Log C V → ℝ) : Prog C V α → Log C V → ℝ
  | .ret a, D => φ (some a) D
  | .fail, D => φ none D
  | .call c k, D => match get D c with
    | some v => ex φ (k v) D
    | none => (∑ v, ex φ (k v) ((c, v) :: D)) / Fintype.card V
/-- the chance that the final log has property E -/
def pr [Fintype V] (P : Prog C V α) (D : Log C V) (E : Log C V → Prop) : ℝ :=
  ex (fun _ L => if E L then 1 else 0) P D
/-- the possible ends of a run of P from D -/
inductive Ends : Prog C V α → Log C V → Option α → Log C V → Prop
  | ret {a D} : Ends (.ret a) D (some a) D
  | fail {D} : Ends .fail D none D
  | old {c k v D r L} : get D c = some v → Ends (k v) D r L → Ends (.call c k) D r L
  | new {c k v D r L} : get D c = none → Ends (k v) ((c, v) :: D) r L → Ends (.call c k) D r L

/-- Cells are distinct and the event ev (older log, cell, value) happened at no first call. -/
def Free (ev : Log C V → C → V → Prop) : Log C V → Prop
  | [] => True
  | (c, v) :: D => get D c = none ∧ ¬ ev D c v ∧ Free ev D
end LazyTwins
