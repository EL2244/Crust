import Sylvanite.Spec.Lemmas.Traced.Logic
/-!
The judgment of a relational logic for traces, `J R m t m' t'`: if both runs return, then either they declassify
different values at the same point, or their traces are equal and their results are related.
-/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace Sylvanite.Leak

abbrev Rel (α : Type) := α → α → Prop

def Div (t t' : Trace) : Prop :=
  ∃ p v v' s s', v ≠ v' ∧ t = p ++ .pub v :: s ∧ t' = p ++ .pub v' :: s'

def J {α : Type} (R : Rel α) (m : Result α) (t : Trace) (m' : Result α) (t' : Trace) : Prop :=
  ∀ a a', m = ok a → m' = ok a' → Div t t' ∨ (t = t' ∧ R a a')

end Sylvanite.Leak
