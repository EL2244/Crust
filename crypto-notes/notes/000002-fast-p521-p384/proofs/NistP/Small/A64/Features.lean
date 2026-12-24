import NistP.Small.A64.Only.Text
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # The text asks for no extension of the architecture but SVE -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- The forms that every core of Armv8.0 with Advanced SIMD runs, floating point apart, and traps; also DIT and sb, which `offered_machine` ties to MODE. -/
def everywhere (i : Instr) : Bool := match i.mn with
  | .a (.v3 o ..) | .a (.v3el o ..) => !(o matches .fadd | .fsub | .fmul | .fmla | .fmls)
  | .a (.vunary o ..) => !(o matches .fneg)
  | .s .ud | .a .nop | .a .udf | .a (.movw ..) | .a (.addsub ..) | .a (.adcsbc ..) | .a (.logic ..) | .a (.bitfield ..) | .a (.extr ..) | .a (.shiftv ..) | .a (.madd ..) | .a (.maddl ..) | .a (.mulh ..)
  | .a (.csel ..) | .a (.ccmp ..) | .a (.unary ..) | .a (.ld ..) | .a (.st ..) | .a (.ldp ..) | .a (.ldpsw ..) | .a (.stp ..) | .a .b | .a .bl | .a .ret | .a (.bcond _) | .a (.cbz ..) | .a (.tbz ..)
  | .a (.adr _) | .a (.prfm _) | .a (.mrs ..) | .a (.msr ..) | .a (.msrImm ..) | .a (.barrier _) | .a (.vldr ..) | .a (.vstr ..) | .a (.vldp ..) | .a (.vstp ..) | .a (.ld1 ..) | .a (.st1 ..)
  | .a (.ld1r ..) | .a (.ld1El ..) | .a (.st1El ..) | .a (.vlong ..) | .a (.vlongEl ..) | .a (.vshift ..) | .a (.movi ..) | .a (.dupEl ..) | .a (.dupGen ..) | .a (.insEl ..) | .a (.insGen ..)
  | .a (.umov ..) | .a (.fmovGen ..) | .a (.fmovW ..) | .a (.vext ..) | .a (.tbl ..) | .a (.vimm ..) => true
  | _ => false

/-- STATUS: all instructions of the text but those of SVE are of these forms. -/
theorem machine_everywhere : ∀ i ∈ machine.code, plain i = true → everywhere i = true := fun i h q =>
  by simpa [q] using List.all_eq_true.1 (show machine.code.all (fun i => !plain i || everywhere i) = true by decide +kernel) i h

end NistP.Small.A64
