import MoulinProg.StaticDef
/-! The type check for secrets, procedure by procedure. -/
namespace Threshold.JPf
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode
theorem typed0 : (part 4 plainL 0).all (okAt usedAt) = true := by decide +kernel
theorem typed1 : (part 4 plainL 1).all (okAt usedAt) = true := by decide +kernel
theorem typed2 : (part 4 plainL 2).all (okAt usedAt) = true := by decide +kernel
theorem typed3 : (part 4 plainL 3).all (okAt usedAt) = true := by decide +kernel
end Threshold.JPf
