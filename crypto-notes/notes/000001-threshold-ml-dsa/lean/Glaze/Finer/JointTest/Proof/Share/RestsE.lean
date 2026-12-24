import Glaze.Finer.JointTest.Proof.Share.RestsCode
-- A copy of `JointTest.Proof.Share.RestsE` for cells of 11 bits and more signers.
/-! # The remainder in numbers: kinds 15, 16 of the list -/
namespace JointTest.Share.Rest

theorem kind15 : Checked 64 kinds[15] := by decide +kernel
theorem kind16 : Checked 55 kinds[16] := by decide +kernel

end JointTest.Share.Rest
