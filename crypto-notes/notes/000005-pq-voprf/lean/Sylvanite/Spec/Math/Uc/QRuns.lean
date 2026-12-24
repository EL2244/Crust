import Sylvanite.Spec.Uc.QMixEngine
import Sylvanite.Spec.Math.Uc.QRel
import Sylvanite.Spec.Uc.QCosts
import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
/-! The program `reuse` that remembers its last answer: a query in a class that repeats the last one is not made again. -/
namespace Sylvanite.Comp
variable {X : Type} {RX : X → Type}
/-! ### Remembering the last answer -/

open Classical in
/-- A query in `p` that repeats the last such query is not made again. -/
noncomputable def reuse (p : X → Prop) (x : X) (u : Option (Σ x, RX x)) : Comp X RX (RX x × Option (Σ x, RX x)) :=
  if p x then
    match (u.toList.dlookup x) with
    | some r => .pure (r, u)
    | none => (fun r => (r, some ⟨x, r⟩)) <$> ask x
  else (·, u) <$> ask x

end Sylvanite.Comp
