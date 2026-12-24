import Glaze.Finer.JointTest.Proof.Share.RestsCode
-- A copy of `JointTest.Proof.Share.RestsC` for cells of 11 bits and more signers.
/-! # The remainder in numbers: kinds 11, 13 of the list -/
namespace JointTest.Share.Rest

theorem kind11 : Checked 0 kinds[11] := by decide +kernel
theorem kind13 : Checked 71 kinds[13] := by decide +kernel

end JointTest.Share.Rest
