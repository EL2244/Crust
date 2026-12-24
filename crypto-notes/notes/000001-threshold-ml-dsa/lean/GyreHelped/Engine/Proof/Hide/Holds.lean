import GyreHelped.Engine.Proof.Hide.Kept
import GyreHelped.Engine.Proof.Hide.CheckHalf
/-! # Hides and HidesKept hold

With the check's half (`Hide.checkHalf`) and the naturality of the check's plan (`Check.natural`). -/
noncomputable section
namespace GyreHelped.Engine.Hide

/-- **Hides** holds. -/
theorem hides_holds : Hides := hides Check.natural checkHalf

/-- **HidesKept** holds. -/
theorem hidesKept_holds : HidesKept := hidesKept Check.natural checkHalf

end GyreHelped.Engine.Hide
