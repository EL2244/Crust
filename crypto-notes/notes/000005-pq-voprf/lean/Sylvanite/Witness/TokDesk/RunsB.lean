import Sylvanite.Witness.TokDesk.Moves
import Sylvanite.Witness.TokDesk.Checks
/-! The attacks on refills, keys and secrets win. -/
namespace Sylvanite.Tok.Desk.Weak
open Aeneas Aeneas.Std
set_option maxRecDepth 100000

theorem opening_run : shapeCheck opening openingRun = true := by decide +kernel
theorem thrifty_run : shapeCheck thrifty thriftyRun = true := by decide +kernel
theorem punctual_run : shapeCheck punctual punctualRun = true := by decide +kernel
theorem loyal_run : shapeCheck loyal loyalRun = true := by decide +kernel
theorem dateless_run : shapeCheck dateless datelessRun = true := by decide +kernel
theorem unleased_run : shapeCheck unleased unleasedRun = true := by decide +kernel
theorem eager_run : shapeCheck eager eagerRun = true := by decide +kernel
theorem clocked_run : shapeCheck clocked clockedRun = true := by decide +kernel
theorem cramped_run : shapeCheck cramped crampedRun = true := by decide +kernel
theorem telling_run : shapeCheck telling tellingRun = true := by decide +kernel
theorem twice_run : linkCheck twice 47 twiceRun = true := by decide +kernel
theorem bare_run : linkCheck bare' 15 bareRun = true := by decide +kernel
def last (o : Out) (t : List View) : Bool := t.getLast? = some (some o, none)
theorem fetching_run : holds (last .file) (direct fetching (bare fetchingRun)) = true := by decide +kernel
theorem unbarred_run : holds (last (.header [])) (direct unbarred (bare unbarredRun)) = true := by decide +kernel

end Sylvanite.Tok.Desk.Weak
