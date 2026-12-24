import Mathlib
/-!
Oracle programs and the lazily sampled random oracle.

A `Comp Q R α` asks queries `q : Q`, receives answers in `R q`, may toss coins from any
`PMF`, and returns an `α`. Adversaries, honest parties and reductions are all such programs.
-/
open PMF ENNReal
namespace Sylvanite

/-- Probability of an event. -/
noncomputable abbrev Pr {α} (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {a | E a}

/-- Expectation of a non-negative function. -/
noncomputable def Ex {α} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

/-- `p` and `p'` are within statistical distance `ε`: no event gains more than `ε`, either way. -/
def Close {α} (ε : ℝ≥0∞) (p p' : PMF α) : Prop :=
  ∀ E : α → Prop, Pr p E ≤ Pr p' E + ε ∧ Pr p' E ≤ Pr p E + ε

/-- Distinguishing advantage `|Pr[p = true] - Pr[p' = true]|`. -/
noncomputable def adv (p p' : PMF Bool) : ℝ≥0∞ := (p true - p' true) ⊔ (p' true - p true)

/-- Oracle programs. -/
inductive Comp (Q : Type) (R : Q → Type) (α : Type) : Type 1
  | pure (a : α) : Comp Q R α
  | query (q : Q) (k : R q → Comp Q R α) : Comp Q R α
  | sample {β : Type} (p : PMF β) (k : β → Comp Q R α) : Comp Q R α

namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

def bind : Comp Q R α → (α → Comp Q R β) → Comp Q R β
  | pure a, f => f a
  | query q k, f => query q fun r => (k r).bind f
  | sample p k, f => sample p fun b => (k b).bind f

instance : Monad (Comp Q R) where
  pure := Comp.pure
  bind := Comp.bind

/-- One query. -/
def ask (q : Q) : Comp Q R (R q) := query q pure

/-- One coin toss. -/
def coin (p : PMF α) : Comp Q R α := sample p pure

/-- Runs a program against a stateful, randomised oracle. -/
noncomputable def run (h : ∀ q, σ → PMF (R q × σ)) : Comp Q R α → σ → PMF (α × σ)
  | pure a, s => PMF.pure (a, s)
  | query q k, s => (h q s).bind fun o => (k o.1).run h o.2
  | sample p k, s => p.bind fun b => (k b).run h s

/-- Answers each query of a program with a stateful program over another oracle. -/
def sim (h : ∀ q, σ → Comp Q' R' (R q × σ)) : Comp Q R α → σ → Comp Q' R' (α × σ)
  | pure a, s => pure (a, s)
  | query q k, s => (h q s).bind fun o => (k o.1).sim h o.2
  | sample p k, s => sample p fun b => (k b).sim h s

/-- Answers each query of a program with a stateless program over another oracle. -/
def subst (h : ∀ q, Comp Q' R' (R q)) : Comp Q R α → Comp Q' R' α
  | pure a => pure a
  | query q k => (h q).bind fun r => (k r).subst h
  | sample p k => sample p fun b => (k b).subst h

/-- Runs a program against a fixed function. This is the semantics that code refines. -/
noncomputable def eval (H : ∀ q, R q) : Comp Q R α → PMF α
  | pure a => PMF.pure a
  | query q k => (k (H q)).eval H
  | sample p k => p.bind fun b => (k b).eval H

/-- On every path, the weights of the queries asked add up to at most `n`. -/
inductive Cost (w : Q → ℕ) : Comp Q R α → ℕ → Prop
  | pure (a n) : Cost w (pure a) n
  | query (q k n) : (∀ r, Cost w (k r) n) → Cost w (query q k) (w q + n)
  | sample {β : Type} (p : PMF β) (k n) : (∀ b, Cost w (k b) n) → Cost w (sample p k) n

/-- At most `n` queries on every path. -/
abbrev QBound (c : Comp Q R α) (n : ℕ) : Prop := Cost (fun _ => 1) c n

/-- The program tosses no coins. -/
inductive Det : Comp Q R α → Prop
  | pure (a) : Det (pure a)
  | query (q k) : (∀ r, Det (k r)) → Det (query q k)

end Comp

/-- Answers to a sum of two oracles. -/
abbrev SumR {Q Q' : Type} (R : Q → Type) (R' : Q' → Type) : Q ⊕ Q' → Type
  | .inl q => R q
  | .inr q => R' q

/-- The random oracle's table: queries with their answers, newest first. -/
abbrev Log (Q : Type) (R : Q → Type) := List (Σ q, R q)

namespace Log
variable {Q : Type} {R : Q → Type} [DecidableEq Q]

/-- The recorded answer to `q`. -/
def get (L : Log Q R) (q : Q) : Option (R q) := L.dlookup q

/-- Runs a coin-free program on the table alone; `none` if it asks something not in the table. -/
def evalLog {α} (L : Log Q R) : Comp Q R α → Option α
  | .pure a => some a
  | .query q k => (L.get q).bind fun r => L.evalLog (k r)
  | .sample _ _ => none

end Log

/-- The lazily sampled random oracle: a fresh query `q` is answered from `D q` and recorded. -/
noncomputable def ro {Q : Type} {R : Q → Type} [DecidableEq Q] (D : ∀ q, PMF (R q)) (q : Q)
    (L : Log Q R) : PMF (R q × Log Q R) :=
  match L.get q with
  | some r => PMF.pure (r, L)
  | none => (D q).map fun r => (r, ⟨q, r⟩ :: L)

/-- Uniform answers. -/
noncomputable abbrev unif {Q : Type} (R : Q → Type) [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    (q : Q) : PMF (R q) := uniformOfFintype (R q)

end Sylvanite
