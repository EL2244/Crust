import NistP.Small.A64.Only.Text
import NistP.Small.Check.ReturnA64
import NistP.Small.Check.A64
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # The five entries, instruction by instruction -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- Behind bti: a number into x9, an address into x12, a number into x14, and but for the last a jump that is no call -/
def entered (p : Program) : Bool := ["neon384", "words384", "sve384", "sve521", "neon521"].zipIdx.all fun (n, k) => p.labels.lookup ("Lm_run_" ++ n) == some (5 * k) &&
  match ((p.code.drop (5 * k)).take 5).map Instr.mn with
  | [.a .nop, .a (.movw .movz _ 9 ..), .a (.adr 12), .a (.movw .movz _ 14 ..), x] => x == .a (if k < 4 then .b else .nop)
  | _ => false

/-- STATUS: the exported names lie at the five places of `nops` and `signed_once`, and no instruction in front of paciasp reads or writes x30. -/
theorem entries_plain : entered machine = true := by decide +kernel

/-- Each call by the interpreter of code behind it comes just after sp is set to the foot of the frame. -/
def footed (p : Program) (n : Nat) : Bool := ((p.code.take n).zip (p.code.take n).tail).all fun (a, b) => match b.mn, b.ops with
  | .a .bl, [.label (.code j)] => j < n || a.mn == .a (.addsub true false true 32 29 (.imm (.ofNat 64 (frame p))))
  | _, _ => true

/-- STATUS: the routines are called at the foot of the interpreter's frame, from which `room` counts. -/
theorem routines_footed : footed machine (authAt machine) = true := by decide +kernel

end NistP.Small.A64
