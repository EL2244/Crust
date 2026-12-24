import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Runs 1, 5, 7 of P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521_1 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable521 1)
theorem run521_1 : runOk Lit.portable521 1 atoms521_1 = true := by kernel_decide
def_value atoms521_5 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable521 5)
theorem run521_5 : runOk Lit.portable521 5 atoms521_5 = true := by kernel_decide
def_value atoms521_7 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable521 7)
theorem run521_7 : runOk Lit.portable521 7 atoms521_7 = true := by kernel_decide

end NistP.Small.Aeneas.Port
