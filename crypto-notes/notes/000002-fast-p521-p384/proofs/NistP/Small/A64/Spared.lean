import NistP.Small.A64.Only.Text
import NistP.Machine.Strict.Order
import NistP.Kernel.All
/-! # The platform register -/
namespace NistP.Small.A64
open Isa Isa.Core
set_option maxRecDepth 100000
set_option Elab.async false

/-- The locations that an effect reads or writes -/
def named (μ : Micro) : List Loc :=
  let next := match μ.next with | .fall => [] | .jump t => [t] | .branch c t => [c, t]
  μ.sets.map (·.1) ++ μ.undef ++ (μ.sets.map (·.2) ++ μ.require ++ next ++ μ.acc.toList.flatMap fun x => x.addr :: x.store).flatMap E.gprs

/-- The instruction is no jump through a register but a return, and it leaves x18 alone or stops the model. -/
def spares (i : Instr) : Bool := !(i.mn matches .a (.br ..) | .micro _) && (sem i).all fun μ => !(named μ).contains (Isa.A64.xLoc 18)

/-- STATUS: no instruction reads or writes x18, which Apple's systems and Windows reserve, and none is br or blr. -/
theorem machine_spares : ∀ i ∈ machine.code, spares i = true := List.all_eq_true.1 (by kernel_decide)

/-- STATUS: a write of x18, a read and an indirect call are refused. -/
theorem spares_fails : [A64.Ins.movw .movz true 18 0 0, .st 8 18 (.off 0 0), .br true 1].all (fun x => !spares { mn := .a x, ops := [] }) = true := by decide +kernel

end NistP.Small.A64
