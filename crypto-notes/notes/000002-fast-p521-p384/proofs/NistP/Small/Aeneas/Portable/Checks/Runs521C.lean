import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Runs 6, 10 of P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521_6 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable521 6)
theorem run521_6 : runOk Lit.portable521 6 atoms521_6 = true := by kernel_decide
def_value atoms521_10 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable521 10)
theorem run521_10 : runOk Lit.portable521 10 atoms521_10 = true := by kernel_decide

end NistP.Small.Aeneas.Port
