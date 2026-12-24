import NistP.Small.A64.Probed
/-! # No step down the stack without its store -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000

/-- In the part that `probed` reads each step is followed by its store, and the loop that loads ahead, up to its return, leaves sp alone. -/
def inSteps (p : Program) : Bool :=
  let at' (n : String) := (p.labels.lookup ("Lm_" ++ n)).getD 0
  let (a, z) := (at' "routine_loaded", at' "routine_ahead")
  (((p.code.take z).zip (p.code.drop 1)).drop a).all (fun e => e.1.mn != lower || e.2.mn == touch) &&
    ((p.code.drop z).takeWhile (·.mn != .a .ret)).all fun i => !movesStack i && i.mn != .a .bl

/-- STATUS: so the stores of `routines_probed` are 4,080 bytes apart from the first on. -/
theorem routines_stepped : inSteps machine = true := by decide +kernel

/-- STATUS: a further step behind the loads, or among them, is refused. -/
theorem stepped_fails : let z := (machine.labels.lookup "Lm_routine_ahead").getD 0
    [(machine.code.findIdx (·.mn == lower)) - 1, z + 1].all (fun k => !inSteps { machine with code := machine.code.set k { mn := lower, ops := [] } }) = true := by decide +kernel

end NistP.Small.A64
