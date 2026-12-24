import OutsideTables.Main
import OutsideTables.Known.Proof.Whole
import OutsideTables.Known.Proof.Engine

/-! # Frazil for outside signers, with all streams in the messages: the theorems -/
namespace OutsideTables.Known.Main

theorem shifts : Wire.Known.Shifts := Wire.Known.shifts
theorem unforgeable : Wire.Known.Unforgeable := Wire.Known.unforgeable OutsideTables.Main.onMessages
theorem shiftsOnEngine : Run.Known.ShiftsOnEngine := Run.Known.shiftsOnEngine

end OutsideTables.Known.Main
