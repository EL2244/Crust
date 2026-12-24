import Sylvanite.Spec.Math.Cost.Sem
import Sylvanite.Spec.Math.Cost.Tree
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
/-!
Programs over ideal tables: `semG`, the ideal tables with a function `G` for the oracles, and `onPub`, programs on
strings over the public table.
-/
open ENNReal
namespace Sylvanite.Cost
open Final _root_.Sylvanite.Comp Privacy
variable {X : Type} {RX : X → Type} {α : Type} (G : ∀ x, RX x)
/-- Ideal tables, and the function `G` for the oracles. -/
noncomputable def semG : ∀ q : TOp ⊕ X, Tabs → PMF (SumR TOp.Ans RX q × Tabs)
  | .inl q, t => sem q t
  | .inr x, t => PMF.pure (G x, t)

/-! ### Segments that only hash -/

/-- A program on strings, over the public table. -/
def onPub (c : Comp Bytes (fun _ => Block) α) : Upper X RX α :=
  c.subst fun b => ask (Q := TOp ⊕ X) (R := SumR TOp.Ans RX) (.inl (.hash b))

end Sylvanite.Cost
