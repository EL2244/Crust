import Sylvanite.Proof.Math.Cost.Goals
import Sylvanite.Proof.Math.Cost.Samp
/-!
The reduction on strings after publication, with any continuation, over the table operations.
-/
namespace Sylvanite
open Function (partialInv)

namespace Cost
open Suite Seeding Bridge Params
variable {S : Suite} {Z : Seeding S} (W : S.Codec) (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)

/-- `after`, with `D` in the place of `serve`. -/
noncomputable def afterK {X RX} (D : S.Pub → Upper X RX Bool) (M : S.P.MatA) (mat : S.P.PubMat) :
    Upper X RX Bool := do
  let ws ← draws Y.sizes
  let some (pk, π, E) ← onPub (strs β (Y.publish M mat ws)) | pure false
  E.reverse.forM (setQ β)
  let kid ← onPub (strs β (hash (.kid pk π)))
  D ⟨pk, π, kid, M⟩

end Cost
end Sylvanite
