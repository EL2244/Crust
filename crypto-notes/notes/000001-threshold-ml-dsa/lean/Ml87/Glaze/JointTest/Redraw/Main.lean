import Ml87.Glaze.JointTest.Proof.Redraw
import Ml87.Glaze.JointTest.Proof.NoncePrice
-- A copy of `JointTest.Redraw.Main`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # From integer programs to exact draws: the theorems -/
namespace JointTest

theorem redraws : Redraws := Proof.redraws
theorem noncePrice : NoncePrice := Proof.noncePrice

end JointTest
