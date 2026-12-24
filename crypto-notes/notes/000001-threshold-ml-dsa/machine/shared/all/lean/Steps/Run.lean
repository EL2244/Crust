import Processor.Stmt
/-! Runs of a call under an oracle function. -/
namespace Threshold.Processor
open Lang

/-- The run from s under O ends and has these events. -/
abbrev Call.Runs (c : Call) (O : Oracle) : State → Events → Prop := c.Ends (c.move O)

end Threshold.Processor
