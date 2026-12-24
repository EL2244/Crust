import Fips.Expand
import Oracle.Ntt
/-! ExpandA and SampleInBall as the parties use them: places that a bounded stream does not fill stay 0. -/
namespace Threshold.Fips
open E2E (Mat)

/-- The matrix whose entry (r, s) has the transform rows[4 r + s]. -/
def matrix (rows : List (List Nat)) : Mat := fun r s => untransform fun k => (rows.getD (4 * r + s) []).getD k 0
theorem matrix_eq (rows : List (List Nat)) (r s : Nat) :
    matrix rows r s = Pm.unhat fun k => (rows.getD (4 * r + s) []).getD k 0 := Orc.untransform_eq _
def matA (ρ : Bytes) : Orc Mat := (expandA ρ).map matrix
def challenge (ct : Bytes) : Orc (Sig.NP Int) := (sampleInBall ct).map fun c => .ofCoeffs c.1
end Threshold.Fips
