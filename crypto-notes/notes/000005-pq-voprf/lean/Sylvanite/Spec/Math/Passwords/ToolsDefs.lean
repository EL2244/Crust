import Sylvanite.Spec.Math.Passwords.Laws
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
/-!
Definitions for the tools: programs all of whose results satisfy a predicate, and finite, nonempty answers of sums of
calls.
-/
open ENNReal
namespace Sylvanite

/-- Every result of the program, whatever the answers, is in `Φ`. -/
inductive Comp.All {Q : Type} {R : Q → Type} {α : Type} (Φ : α → Prop) : Comp Q R α → Prop
  | pure (a) : Φ a → All Φ (.pure a)
  | query (q) (k : R q → Comp Q R α) : (∀ r, All Φ (k r)) → All Φ (.query q k)
  | sample {β : Type} (p : PMF β) (k : β → Comp Q R α) : (∀ b ∈ p.support, All Φ (k b)) → All Φ (.sample p k)

namespace Pw
open Final Final.Model Final.Uc
instance {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [∀ q, Fintype (R q)] [∀ q, Fintype (R' q)] :
    ∀ q : Q ⊕ Q', Fintype (SumR R R' q) := by rintro (q | q) <;> infer_instance
instance {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [∀ q, Nonempty (R q)] [∀ q, Nonempty (R' q)] :
    ∀ q : Q ⊕ Q', Nonempty (SumR R R' q) := by rintro (q | q) <;> infer_instance

end Pw
end Sylvanite
