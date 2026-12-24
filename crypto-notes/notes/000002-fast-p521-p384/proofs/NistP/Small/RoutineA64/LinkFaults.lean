import NistP.Small.RoutineA64.Applep384.Found
import NistP.Routines.A64.Times384.CodeData
import NistP.Routines.A64.Base384.CodeData
/-! # The link of a routine: faults that have to be refused -/
namespace NistP.Small.A64.Routed
open Isa Isa.Core Isa.X86 Isa.A64 Routines.A64.Times384 Applep384

def links (p : Program) (r : X86.Routine) : Bool := linked prog p code.core.sig 0 (placed prog base0) (use r p)
def entry : Nat := (sig times base0).entry

#control right : links base0 times = true
#control other_instruction : links { base0 with code := base0.code.set (entry + 500) (base0.code.getD (entry + 501) default) } times = false
open Routines.A64 in
#control other_table : [0, 1].map (fun k => linked Base384.prog { base0 with data := base0.data.map fun d => { d with words := d.words.set 40 (d.words.getD 40 0 + k) } } Base384.code.core.sig 0 (placed Base384.prog base0) (use base' base0)) = [true, false]
#control other_routine : links base0 { times with name := base'.name } = false
#control less_stack : links base0 { times with used := times.used - 16 } = false
#control more_kept : links base0 { times with kept := xLoc 9 :: times.kept } = false
#control no_point : links base0 { times with point := false } = false

end NistP.Small.A64.Routed
