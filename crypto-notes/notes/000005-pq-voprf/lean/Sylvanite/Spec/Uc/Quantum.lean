import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Spec.Final.Quantum
/-! The ideal world for quantum environments. -/
namespace Sylvanite.Final.Uc
open Quantum
variable {Q O : Type} {R : Q → Type}

open Classical in
/-- The function with `blank` at the points of `L`. -/
noncomputable def blanked (blank : O) (L : Point → Prop) (H : ∀ q : Q ⊕ Point, SumR R (fun _ => O) q) :
    ∀ q : Q ⊕ Point, SumR R (fun _ => O) q
  | .inl q => H (.inl q)
  | .inr p => if L p then blank else H (.inr p)

/-- The query that gets `blank` at the points of `L`. -/
noncomputable def maskQuery {M : Reg (Q ⊕ Point)} (blank : O) (L : Point → Prop)
    (q : Query (SumR R fun _ => O) M) : Query (SumR R fun _ => O) M where
  at' := q.at'
  σ H := q.σ (blanked blank L H)
  dom := q.dom
  reads H H' w h := q.reads _ _ w fun x hx => by
    have := h x hx
    rcases x with x | p <;> simp [blanked, this]
  keeps H := q.keeps _

/-- The hash function and the random functions are one quantum random oracle. -/
noncomputable def World.qrom (R : Q → Type) [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    [Fintype O] [Nonempty O] (M : Reg (Q ⊕ Point)) (bytes : O → Bytes) (blank : O) : World Q R O :=
  have : ∀ q : Q ⊕ Point, Fintype (SumR R (fun _ => O) q) := by rintro (q | q) <;> infer_instance
  have : ∀ q : Q ⊕ Point, Nonempty (SumR R (fun _ => O) q) := by rintro (q | q) <;> infer_instance
  { M := Final.qrom (SumR R fun _ => O) M
    gate := fun L e => match e with
      | .act I => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inl (.act I))
      | .query q => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inl (.query (maskQuery blank L q)))
    bytes, blank }

end Sylvanite.Final.Uc
