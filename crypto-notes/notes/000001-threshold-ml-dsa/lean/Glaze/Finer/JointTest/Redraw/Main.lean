import Glaze.Finer.JointTest.Proof.Redraw
import Glaze.Finer.JointTest.Proof.NoncePrice
-- A copy of `JointTest.Redraw.Main` for cells of 11 bits and more signers.
/-! # From integer programs to exact draws: the theorems -/
namespace JointTest

theorem redraws : Redraws := Proof.redraws
theorem noncePrice : NoncePrice := Proof.noncePrice

end JointTest
