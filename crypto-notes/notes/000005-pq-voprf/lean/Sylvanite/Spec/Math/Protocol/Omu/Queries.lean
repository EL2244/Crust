import Sylvanite.Spec.Reductions
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! `Comp.Ends`: every path of a program ends in a value with a given property. -/
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α β : Type}
/-- Every path of the program ends in a value with property `P`. -/
inductive Ends (P : α → Prop) : Comp Q R α → Prop
  | pure (a) : P a → Ends P (pure a)
  | query (q k) : (∀ r, Ends P (k r)) → Ends P (query q k)
  | sample {β : Type} (p : PMF β) (k) : (∀ b, Ends P (k b)) → Ends P (sample p k)

end Comp

end Sylvanite
