import Sylvanite.Witness.TokDesk.Moves
import Sylvanite.Witness.TokDesk.Checks
/-! The attacks on visits win. -/
namespace Sylvanite.Tok.Desk.Weak
open Aeneas Aeneas.Std
set_option maxRecDepth 100000

theorem demanding_run : shapeCheck demanding demandingRun = true := by decide +kernel
theorem keyGated_run : shapeCheck keyGated keyGatedRun = true := by decide +kernel
theorem countGated_run : shapeCheck countGated countGatedRun = true := by decide +kernel
theorem tagged_run : shapeCheck tagged taggedRun = true := by decide +kernel
theorem repeating_run : shapeCheck repeating repeatingRun = true := by decide +kernel
theorem oneShelf_run : shapeCheck oneShelf oneShelfRun = true := by decide +kernel
theorem keeping_run : shapeCheck keeping keepingRun = true := by decide +kernel
theorem hasty_run : shapeCheck hasty hastyRun = true := by decide +kernel
theorem locked_run : shapeCheck locked lockedRun = true := by decide +kernel
theorem sticky_run : shapeCheck sticky stickyRun = true := by decide +kernel
theorem timeless_run : shapeCheck timeless timelessRun = true := by decide +kernel

end Sylvanite.Tok.Desk.Weak
