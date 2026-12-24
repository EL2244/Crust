import Ogive.ReadsOn.Proof
import Ogive.Main
namespace Ogive.ReadsOn.Main
theorem step : ReadsOn.Step := ReadsOn.step
theorem lead : Lead := lead_of Ogive.Main.threeUnforgeable
theorem marks : Marks := fun _ _ _ => and_iff_right rfl
end Ogive.ReadsOn.Main
