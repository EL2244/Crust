import NistP.Small.Main
import NistP.Small.Dump.Data
/-! # Planted faults in the layouts of combs -/
namespace NistP.Small.Dumps
open SmallBase

def relaid (D : Dump) (f : Shape → Shape) : Dump := { D with combs := D.combs.modify 1 fun c => { c with shape := f c.shape } }

/-- From the top without a shift or spare places, with another shift, two sums with columns that are too large or rows that do not come to four: refused. -/
#control shape_faults : (decide (Topped P384 ⟨8, 49, 8, 1, 7⟩) && !decide (Topped P384 ⟨8, 48, 8, 1, 0⟩) && !decide (Topped P384 ⟨8, 49, 8, 1, 6⟩) && !decide (Topped P521 ⟨6, 87, 15, 1, 0⟩) &&
  decide (Topped P521 ⟨6, 87, 15, 2, 0⟩) && !decide (Topped P384 ⟨2, 192, 16, 2, 0⟩) && !decide (Topped P384 ⟨4, 96, 6, 2, 0⟩)) = true
/-- The programs and writers are refused for another join or shift. -/
#control join_faults : (ifma384.tapeOk 0 && !(relaid ifma384 ({ · with join := 2 })).tapeOk 0 && !(relaid ifma384 ({ · with shift := 6 })).writerOk 1 && !(relaid portable384 ({ · with join := 1 })).tapeOk 2 &&
  !(relaid mulx521 ({ · with join := 0 })).writerOk 1 && !{ mulx521 with top := false }.tapeOk 4 && !{ mulx521 with top := false }.tapeOk 5) = true

end NistP.Small.Dumps
