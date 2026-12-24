import Refine.GraupelKeygen.Witness.Able
import Refine.GraupelKeygen.Witness.Code
import Refine.GraupelKeygen.Proof.LateRound
/-! # The premises can be met -/
namespace Refine.GraupelKeygen
theorem able : Able := Witness.Able.able_of fun _ => rounds
theorem reaches : Reaches := Witness.reaches_of fun _ => rounds
end Refine.GraupelKeygen
