import Refine.FrazilLarge.Witness.Release
import Refine.FrazilLarge.Witness.Later
import Refine.FrazilLarge.Witness.Log
import Refine.FrazilLarge.Witness.Tests
namespace Refine.FrazilLarge

theorem keysMet_holds : KeysMet := Witness.keys
theorem holderMet_holds : HolderMet := Witness.holder
theorem deskMet_holds : DeskMet := Witness.desk
theorem releaseMet_holds : ReleaseMet := Witness.release
theorem kitsMet_holds : KitsMet := Witness.kits
theorem finishMet_holds : FinishMet := Witness.finish
theorem logMet_holds : LogMet := Witness.lived
theorem testsMet_holds : TestsMet := Witness.tests

end Refine.FrazilLarge
