import Fips.Expand
import Routines.Math.Ntt
/-! ExpandA and SampleInBall as used here: places that a bounded stream does not fill stay 0. -/
namespace MlDsa.Fips
open Problems (Mat)

/-- The matrix whose entry (r, s) has the transform rows[4 r + s]. -/
def matrix (rows : List (List Nat)) : Mat := fun r s => Pm.unhat fun k => (rows.getD (4 * r + s) []).getD k 0
def challenge (ct : Bytes) : Orc (Sig.NP Int) := (sampleInBall ct).map fun c => .ofCoeffs c.1
end MlDsa.Fips
