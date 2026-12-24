import Transfer.X86.Ends
import Transfer.X86.CutSmall
/-! # The bytes at the entries -/
namespace SailX86.Small
open Isa.Link NistP.Small.X86
set_option maxRecDepth 1000000

def landings (c : Choice) : Prop := machine.labels.all (fun l => !l.1.startsWith "fastprun_" || landsOk cut object object.pieces.length c l.2) = true
noncomputable opaque anyLink : Worst landings
theorem open_entries : landings anyLink.1 := by unfold landings; decide +kernel

end SailX86.Small
