import RoomLocal.Statement
import RoomLocal.Proof.Smooth
import RoomLocal.Proof.Tests
import RoomLocal.Proof.Inputs
import RoomLocal.Proof.Masks
import RoomLocal.Proof.Lift
import RoomLocal.Proof.LiftSize
/-! # Local tests on finer cells: the claims of `Statement/Signer` and `Statement/Lift` -/
namespace RoomLocal

theorem goodMatrices : GoodMatrices := Proof.goodMatrices
theorem shortShift : ShortShift := Proof.shortShift
theorem ruleOnIntegers : RuleOnIntegers := Proof.ruleOnIntegers
theorem padNear : PadNear := Proof.padNear
theorem inputs : Inputs := Proof.inputs
theorem masks : Masks := Proof.masks
theorem sums : Sums := Proof.sums
theorem maskValue : MaskValue := Proof.maskValue
theorem lift : Lift := Proof.lift
theorem liftSize : LiftSize := Proof.liftSize

end RoomLocal
