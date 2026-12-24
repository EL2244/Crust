import Isa.Include
/-! # The units of the .s files for arm64 as Go linked them (dump.py) -/
namespace NistP.GoSmall.Asm
open Isa.Core Isa.X86

a64_program neon "neon.S"

def sve (i : Instr) : Bool :=
  i.mn matches .a (.ptrue ..) | .a (.pfalse _) | .a (.plogic ..) | .a (.zload ..) | .a (.zldr ..) | .a (.zstr ..) | .a (.pldr ..) | .a (.pstr ..) | .a (.z3 ..) | .a (.zp ..) | .a (.zshift ..) |
    .a (.zlogicImm ..) | .a (.zsel ..) | .a (.zdupEl ..) | .a (.zdupImm ..) | .a (.zdupGen ..) | .a (.zmov ..) | .a (.zadr ..) | .a (.ztbl ..) | .a (.zext ..) | .a (.rdvl ..) | .a (.cntd ..) |
    .a (.zarithImm ..) | .a (.zdupQ ..) | .a (.zfmaEl ..) | .a (.zcadd ..) | .a (.zcmpImm ..) | .a (.zsplice ..) | .a (.ptrn ..)
def plainly (i : Instr) : Instr := if sve i then { mn := .a .udf } else i
/-- The same bytes on a core without SVE, where its instructions fault. -/
def armv8 : Program := { neon with code := neon.code.map plainly }
/-- For the word sve of trios. -/
def armFor (sve : Nat) : Program := if sve = 0 then armv8 else neon

end NistP.GoSmall.Asm
