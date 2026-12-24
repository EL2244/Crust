import Sylvanite.Spec.BytesGames
import Sylvanite.Spec.Math.Protocol.Bytes.Kid
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-!
The adversary against the typed one-more game that simulates the two-level key id for an adversary against the seeded
game.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S}
/-- Hash queries through the one-more game's interface. -/
def viaO (q : S.Q) : Comp S.OQ S.OR (S.R q) := ask (Q := S.OQ) (R := S.OR) (.hash q)

noncomputable def omuSim : ∀ q : S.OQ ⊕ Z.XQ, Z.Tab → Comp S.OQ S.OR (SumR S.OR Z.XR q × Z.Tab)
  | .inl (.hash q), t => (raiseB q t).subst viaO
  | .inl q, t => (·, t) <$> ask q
  | .inr x, t => (raiseX x t).subst viaO

variable (Z) in
/-- The adversary against the typed game: it simulates the extra hashes. -/
noncomputable def typedOmu (A : Z.OmuAdv) : S.OmuAdv := fun pk π => do
  let t ← (reg pk π (([], []) : Z.Tab)).subst viaO
  Prod.fst <$> (A pk π).sim omuSim t

end Seeding
end Sylvanite
