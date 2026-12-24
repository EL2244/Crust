import Sylvanite.Spec.Bytes
import Sylvanite.Spec.Lemmas.Math.Oracle.Bridge
import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
import Sylvanite.Spec.Lemmas.Eqns.Spec.Seeded
/-!
The adversary against the seeded one-more game that answers a byte-string adversary's queries with the simulator of
the bridge `β`.
-/
open ENNReal
namespace Sylvanite.Seeding
open Suite Bridge _root_.Sylvanite.Comp
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq]
  (β : Bridge Bq A Z.Q Z.R)

section
variable {X : Type} {RX : X → Type} (toX : ∀ q : Z.Q, Comp X RX (Z.R q))
/-- The adversary answers its string queries with the simulator of the bridge. -/
noncomputable def raiseStr : ∀ q : Bq ⊕ X, β.Tab → Comp X RX (SumR (RB Bq A) RX q × β.Tab)
  | .inl b, t => (β.raise (.inl b) t).subst toX
  | .inr q, t => (·, t) <$> ask q

end

def toOmu : ∀ q : Z.Q, Comp (S.OQ ⊕ Z.XQ) (SumR S.OR Z.XR) (Z.R q)
  | .inl q => ask (Q := S.OQ ⊕ Z.XQ) (R := SumR S.OR Z.XR) (.inl (.hash q))
  | .inr q => ask (Q := S.OQ ⊕ Z.XQ) (R := SumR S.OR Z.XR) (.inr q)

noncomputable def raiseOmu (Adv : ByteOmuAdv Z Bq A) : Z.OmuAdv := fun pk π =>
  Prod.fst <$> (Adv pk π).sim (raiseStr β toOmu) ([], [])

end Sylvanite.Seeding
