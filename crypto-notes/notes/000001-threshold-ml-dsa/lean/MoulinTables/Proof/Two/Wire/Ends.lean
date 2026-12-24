import MoulinTables.Proof.Two.Wire.Ends.Keeps
import MoulinTables.Proof.Two.Wire.Ends.Real
import MoulinTables.Proof.Two.Wire.Ends.Relay
import MoulinTables.Proof.Two.Wire.Ends.Counts

/-! # The two ends of the step to messages, in two rounds -/
namespace MoulinTables.Two.Wire

theorem stepEnds : StepEnds := Ends.ends_of (Ends.partReal Ends.partKeeps) (Ends.partRelay Ends.partKeeps) Ends.partCounts

end MoulinTables.Two.Wire
