import OnProgram.Entry
import Lang.ShipKit
/-! The procedures of the printed program, each checked on its own text. -/
namespace MlDsa.OnProgram
open MlDsa.Lang MlDsa.Lang.Kit

theorem fine0 : (share (procs shipped) 0).all (·.fine) = true := by decide +kernel
theorem fine1 : (share (procs shipped) 1).all (·.fine) = true := by decide +kernel
theorem fine2 : (share (procs shipped) 2).all (·.fine) = true := by decide +kernel
end MlDsa.OnProgram
