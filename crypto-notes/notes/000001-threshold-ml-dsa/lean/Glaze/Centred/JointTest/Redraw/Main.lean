import Glaze.Centred.JointTest.Proof.Redraw
import Glaze.Centred.JointTest.Proof.NoncePrice
-- A copy of `JointTest.Redraw.Main` for lists of rows, files and three widths.
/-! # From integer programs to exact draws: the theorems -/
namespace JointTest

theorem redraws : Redraws := Proof.redraws
theorem noncePrice : NoncePrice := Proof.noncePrice

end JointTest
