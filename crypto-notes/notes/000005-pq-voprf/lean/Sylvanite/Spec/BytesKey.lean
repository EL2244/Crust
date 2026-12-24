import Sylvanite.Spec.Bytes
/-! The two-level key id of SPEC 9.2, recomputed from a key body and the digest of its proof. -/
open ENNReal
namespace Sylvanite.Seeding
open Suite Bridge
variable {S : Suite} (Z : Seeding S)

/-- The id recomputed from a key body and the digest of its proof, as in SPEC 9.2 (b). -/
def kidFrom (pk : PubKey S.H) (d : Z.Sd) : Z.M S.H.Kid := do
  let d₁ ← extra (.kid1 pk)
  extra (.kid0 d₁ d)

end Sylvanite.Seeding
