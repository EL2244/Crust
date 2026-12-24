import MoulinProg.StaticDef
/-! The procedures of the printed program, each checked on its own text. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf
theorem fine0 : (part 4 linkL 0).all (·.fine) = true := by decide +kernel
theorem fine1 : (part 4 linkL 1).all (·.fine) = true := by decide +kernel
end Threshold.MoulinProg
