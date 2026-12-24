import OutsideTables.Proof.Wire.Pads.Top
import OutsideTables.Proof.Wire.Rows.Top
import OutsideTables.Proof.Wire.Parts.Top
import OutsideTables.Proof.Wire.Screens.Top
import OutsideTables.Proof.Wire.Ties
import OutsideTables.Proof.Wire.Gates.Top
import OutsideTables.Proof.Wire.Calls
import OutsideTables.Proof.Wire.Ends.Whole

/-! # The steps on messages, joined -/
namespace OutsideTables.Wire

theorem realizes : Realizes :=
  realizes_of stepPads stepRows Parts.stepParts stepScreens stepTies stepGates (Ends.ends_of Ends.partReal Ends.partRelay Ends.partCounts)

end OutsideTables.Wire
