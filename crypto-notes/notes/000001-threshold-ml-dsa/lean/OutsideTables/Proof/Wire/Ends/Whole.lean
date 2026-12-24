import OutsideTables.Proof.Wire.Ends.Normal
import OutsideTables.Proof.Wire.Ends.Macs
import OutsideTables.Proof.Wire.Ends.Real
import OutsideTables.Proof.Wire.Ends.Keeps
import OutsideTables.Proof.Wire.Ends.Relay

/-! # The two ends -/
namespace OutsideTables.Wire.Ends

theorem partReal : PartReal := partReal_of normal stepMacs (stepReal partKeeps)
theorem partRelay : PartRelay := partRelay_of normal (stepRelay partKeeps)

end OutsideTables.Wire.Ends
