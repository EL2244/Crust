import Refine.FrazilRobust.Proof.Rules.Simple
import Refine.FrazilRobust.Proof.Rules.Once
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem repeats_holds [Ext] : Repeats := Fits.repeats
theorem withdrawn_holds [Ext] : Withdrawn := Fits.withdrawn
theorem begins_holds [Ext] : Begins := Fits.begins'
theorem approves_holds [Ext] : Approves := Fits.approves
theorem oneUse_holds [Ext] : OneUse := Fits.oneUse
theorem staysHeld_holds [Ext] : StaysHeld := Fits.staysHeld
theorem shownOnly_holds [Ext] : Shown' := Fits.shownOnly
theorem maskedStays_holds : MaskedStays := Fits.maskedStays
end Refine.FrazilRobust.Proof
