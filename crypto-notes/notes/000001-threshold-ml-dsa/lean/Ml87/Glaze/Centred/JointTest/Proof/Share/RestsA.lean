import Ml87.Glaze.Centred.JointTest.Proof.Share.RestsCode
-- A copy of `Glaze.Centred.JointTest.Proof.Share.RestsA` at the constants of ML-DSA-87.
/-! # The remainder in numbers: kinds 0, 1, 2, 3, 4, 5, 6 of the list -/
namespace JointTest.Share.Rest

theorem kind0 : Checked 0 kinds[0] := by decide +kernel
theorem kind1 : Checked 0 kinds[1] := by decide +kernel
theorem kind2 : Checked 3 kinds[2] := by decide +kernel
theorem kind3 : Checked 0 kinds[3] := by decide +kernel
theorem kind4 : Checked 20 kinds[4] := by decide +kernel
theorem kind5 : Checked 17 kinds[5] := by decide +kernel
theorem kind6 : Checked 0 kinds[6] := by decide +kernel

end JointTest.Share.Rest
