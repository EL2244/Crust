import Sylvanite.Spec.Bytes
import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
/-!
The hash weights `wH` and `wHC` for the seeded games, the client environment `Env` with `askX`, the string weight
`str`, and the query bound `ByteOmuAdv.Bounded` on adversaries over strings.
-/
open ENNReal
namespace Sylvanite.Seeding
open Suite Bridge
open Sylvanite.Comp hiding pure
variable {S : Suite} {Z : Seeding S} {α : Type}

/-- Hash queries of either kind. -/
def wH : S.OQ ⊕ Z.XQ → ℕ := Sum.elim OQ.wH fun _ => 1

abbrev Env (Z : Seeding S) := Comp (S.CQ ⊕ Z.XQ) (SumR S.CR Z.XR)

def askX (x : Z.XQ) : Z.Env (Z.XR x) := ask (Q := S.CQ ⊕ Z.XQ) (R := SumR S.CR Z.XR) (.inr x)

/-- Hash queries of either kind. -/
def wHC : S.CQ ⊕ Z.XQ → ℕ := Sum.elim CQ.wH fun _ => 1

variable {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)

/-- A weight that also counts every string query `a` times. -/
abbrev str {X : Type} (a : ℕ) (w : X → ℕ) : Bq ⊕ X → ℕ := Sum.elim (fun _ => a) w

def ByteOmuAdv.Bounded (Adv : ByteOmuAdv Z Bq A) (qH qE qV : ℕ) : Prop :=
  ∀ pk π, (Adv pk π).Cost (str 1 wH) qH ∧ (Adv pk π).Cost (str 0 (Sum.elim OQ.wE fun _ => 0)) qE ∧
    (Adv pk π).Cost (str 0 (Sum.elim OQ.wV fun _ => 0)) qV

end Sylvanite.Seeding
