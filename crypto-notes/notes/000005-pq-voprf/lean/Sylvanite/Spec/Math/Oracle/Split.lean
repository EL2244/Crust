import Sylvanite.Spec.Lemmas.Math.Oracle.Split
/-!
Sums of oracles: two oracles side by side, programs lifted to either summand, and handlers that keep one summand
outside and run the other inside the program.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ τ : Type}
/-- Two oracles side by side. -/
noncomputable def prodH (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ)) :
    ∀ q : Q ⊕ Q', σ × τ → PMF (SumR R R' q × σ × τ)
  | .inl q, s => (h q s.1).map fun o => (o.1, o.2, s.2)
  | .inr q, s => (h' q s.2).map fun o => (o.1, s.1, o.2)

/-- A program over the left summand. -/
def liftL (c : Comp Q R α) : Comp (Q ⊕ Q') (SumR R R') α :=
  c.subst fun q => ask (Q := Q ⊕ Q') (R := SumR R R') (.inl q)
/-- A program over the right summand. -/
def liftR (c : Comp Q' R' α) : Comp (Q ⊕ Q') (SumR R R') α :=
  c.subst fun q => ask (Q := Q ⊕ Q') (R := SumR R R') (.inr q)

/-- Keeps the left oracle outside and runs the right one inside. -/
def keepL (h' : ∀ q, τ → PMF (R' q × τ)) : ∀ q : Q ⊕ Q', τ → Comp Q R (SumR R R' q × τ)
  | .inl q, t => (fun r => (r, t)) <$> ask q
  | .inr q, t => coin (h' q t)
/-- Keeps the right oracle outside and runs the left one inside. -/
def keepR (h : ∀ q, σ → PMF (R q × σ)) : ∀ q : Q ⊕ Q', σ → Comp Q' R' (SumR R R' q × σ)
  | .inl q, s => coin (h q s)
  | .inr q, s => (fun r => (r, s)) <$> ask q
end Sylvanite
