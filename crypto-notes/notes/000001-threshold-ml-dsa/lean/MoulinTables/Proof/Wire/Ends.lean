import MoulinTables.Proof.Wire.Ends.Counts
import MoulinTables.Proof.Wire.Ends.Keeps
import MoulinTables.Proof.Wire.Ends.Real
import MoulinTables.Proof.Wire.Ends.Relay

/-! # The two ends of the step to messages -/
namespace MoulinTables.Wire

theorem stepEnds : StepEnds := Ends.ends_of (Ends.partReal Ends.partKeeps) (Ends.partRelay Ends.partKeeps) Ends.partCounts

end MoulinTables.Wire
