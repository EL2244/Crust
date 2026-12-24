import MoulinProg.StaticDef
/-! The procedures of the printed program, each checked on its own text, second half. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf
theorem fine2 : (part 4 linkL 2).all (·.fine) = true := by decide +kernel
theorem fine3 : (part 4 linkL 3).all (·.fine) = true := by decide +kernel
end Threshold.MoulinProg
