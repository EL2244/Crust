import NistP.Small.A64.Only.Text
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # No access below the stack pointer by an offset from it (AArch64 has no red zone) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- A load of a general register at sp plus a register -/
def indexed (i : Instr) : Bool := match i.mn with | .a (.ld _ _ _ _ (.idx n ..)) => n == 32 | _ => false

/-- A load or store at sp with a negative offset, where sp does not move first, or at sp plus a register -/
def belowSp (i : Instr) : Bool := match i.mn with
  | .a (.ld _ _ _ _ a) | .a (.st _ _ a) | .a (.ldp _ _ _ a) | .a (.ldpsw _ _ a) | .a (.stp _ _ _ a) | .a (.vldr _ _ a) | .a (.vstr _ _ a) | .a (.vldp _ _ _ a) | .a (.vstp _ _ _ a)
  | .a (.ld1 _ _ a) | .a (.st1 _ _ a) | .a (.ld1r _ _ a) | .a (.ld1El _ _ _ a) | .a (.st1El _ _ _ a) | .a (.zload _ _ _ _ a) | .a (.zldr _ _ a) | .a (.zstr _ _ a) | .a (.pldr _ _ a)
  | .a (.ldn _ _ a) | .a (.stn _ _ a) | .a (.pstr _ _ a) => (match a with | .off n d => n == 32 && d < 0 | .idx n .. => n == 32 | _ => false)
  | _ => false

/-- STATUS: no instruction of the machines reaches below sp by an offset from sp, and one alone adds a register to sp: a load, by which LOAD finds the address of its input. -/
theorem machine_above : (∀ i ∈ machine.code, belowSp i = true → indexed i = true) ∧ machine.code.countP indexed = 1 :=
  ⟨fun i h q => by simpa [q] using List.all_eq_true.1 (show machine.code.all (fun i => !belowSp i || indexed i) = true by decide +kernel) i h, by decide +kernel⟩

end NistP.Small.A64
