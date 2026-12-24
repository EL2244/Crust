import Isa.Include
import NistP.Small.Check.A64Only
import NistP.Kernel.All
/-! # The program (in place of program_tables: tables.py) -/
namespace NistP.Small.A64
open Isa.Core Isa.X86
set_option maxRecDepth 100000

a64_program machine "../../machine.S"

/-- Not an instruction of SVE (part of the statements). -/
def plain (i : Instr) : Bool := match i.mn with
  | .a (.ptrue ..) | .a (.pfalse _) | .a (.plogic ..) | .a (.zload ..) | .a (.zldr ..) | .a (.zstr ..) | .a (.pldr ..) | .a (.pstr ..) | .a (.z3 ..) | .a (.zp ..) | .a (.zshift ..)
  | .a (.zlogicImm ..) | .a (.zsel ..) | .a (.zdupEl ..) | .a (.zdupImm ..) | .a (.zdupGen ..) | .a (.zmov ..) | .a (.zadr ..) | .a (.ztbl ..) | .a (.zext ..) | .a (.rdvl ..) | .a (.cntd ..)
  | .a (.zarithImm ..) | .a (.zdupQ ..) | .a (.zfmaEl ..) | .a (.zcadd ..) | .a (.zcmpImm ..) | .a (.zsplice ..) | .a (.ptrn ..) => false
  | _ => true

end NistP.Small.A64
