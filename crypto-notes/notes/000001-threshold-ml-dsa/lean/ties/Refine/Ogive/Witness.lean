import Refine.Ogive.Main
import Refine.Ogive.Witness.Call
import Refine.Ogive.Witness.Release
import Refine.Ogive.Witness.Runs
import Refine.Ogive.Witness.Signed
/-! # Runs of the translated calls -/
namespace Refine.Ogive.Witness

theorem runs : Runs .three 3 ∧ Runs .pairs 4 ∧ Runs .slots 4 := Whole.runs_of Main.recovers Main.makes Main.keeps Main.coordinates
theorem answers : Called := Call.called Main.recovers Main.makes Main.keeps
theorem releases : Released := Release.released Main.recovers Main.makes Main.keeps
theorem signs : Signed := Call.signed Main.recovers Main.makes Main.keeps Main.coordinates

end Refine.Ogive.Witness
