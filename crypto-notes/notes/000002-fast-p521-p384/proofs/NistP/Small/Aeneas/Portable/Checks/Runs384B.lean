import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Runs 1, 5, 7 of P-384, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms384_1 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable384 1)
theorem run384_1 : runOk Lit.portable384 1 atoms384_1 = true := by kernel_decide
def_value atoms384_5 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable384 5)
theorem run384_5 : runOk Lit.portable384 5 atoms384_5 = true := by kernel_decide
def_value atoms384_7 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable384 7)
theorem run384_7 : runOk Lit.portable384 7 atoms384_7 = true := by kernel_decide

end NistP.Small.Aeneas.Port
