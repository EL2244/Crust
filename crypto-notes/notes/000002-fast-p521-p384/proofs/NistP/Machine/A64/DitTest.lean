import NistP.Machine.A64.Dit
import Isa.A64.Parse
/-! # The order under DIT takes the two wrappers and refuses texts with a fault -/
namespace Isa.A64
open Isa.Core X86

def ordered (text : List String) : Bool :=
  (text.mapM fun t => (parseRaw t.toList).toOption.map fun r => ({ mn := r.mn } : Instr)).any fun is => is.foldlM ditStep .before == some .after

def around (on body off : List String) : List String :=
  ["stp x29, x30, [sp, #-32]!", "mov x29, sp", "mrs x9, dit", "str x9, [sp, #16]"] ++ on ++ body ++ off ++ ["ldp x29, x30, [sp], #32", "ret"]

#guard [["msr dit, #1", "sb"], ["msr dit, #1", "dsb nsh", "isb"]].all fun on => ordered (around on ["ldr x1, [x1]"] ["msr dit, x9", "movz x9, #0"])
#guard ![["sb"], ["msr dit, #1"], ["msr dit, #0", "sb"], ["msr dit, #1", "dsb nsh"], ["msr dit, #1", "isb"], ["sb", "msr dit, #1"], ["msr dit, #1", "nop", "sb"],
  ["ldr x1, [x1]", "msr dit, #1", "sb"]].any fun on => ordered (around on ["ldr x1, [x1]"] ["msr dit, x9"])
#guard ![[], ["msr dit, x9", "ldr x1, [x1]"], ["msr dit, #0", "msr dit, x9"]].any fun off => ordered (around ["msr dit, #1", "sb"] [] off)

end Isa.A64
